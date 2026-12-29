module

public import RiehlVerity.InfinityCosmos.DiagramLimits
public import RiehlVerity.InfinityCosmos.HomotopyTwoCategoryProducts
public import LeanFormalizations.Quasicategories.DiscreteDiagrams
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# Products and coproducts in the homotopy category

[Elements, Lemma 2.3.3](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=65), printed p. 51.
For a set J the actual cotensor is a product. Right and left adjoints
of its diagonal give limiting and colimiting fans in each hFun(X,A).
The legs come from the counit and unit by evaluation, including the
transport along the equality between the evaluated diagonal and the
identity. This includes the terminal probe and the empty indexing set.
The decomposition into families uses discreteness of the weight.

The formulas for [taking mates](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Adjunction/Mate.lean#L91-L118)
use Mathlib by Yuma Mizuno and Joël Riou (copyright (c) 2025 Yuma Mizuno).
The [fan constructors](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Products.lean#L88-L108)
are by Kim Morrison and Bhavik Mehta (copyright (c) 2018 Kim Morrison),
[hom transport](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/HomCongr.lean#L39-L51)
by Yury Kudryashov (copyright (c) 2019 Yury Kudryashov), and
[transfer across equivalences](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Adjunction/Limits.lean#L252-L270)
by Reid Barton and Johan Commelin (copyright (c) 2019 Reid Barton).
All rights reserved. Mathlib is licensed under Apache-2.0
(see `LICENSES/Mathlib-Apache-2.0.txt`).
Original contributions are licensed under MIT OR Apache-2.0.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits SimplicialCategory
open scoped Bicategory Simplicial

universe v u

namespace LeanFormalizations.InfinityCosmos.DiscreteDiagramProducts

open HomotopyTwoCategory DiagramLimits

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
    (K : InfinityCosmos C) (J : Type v) (A X : C)

/-- The constant simplicial set with value J. -/
abbrev weight : SSet.{v} := (SimplicialObject.const (Type v)).obj J

def vertex (j : J) : MonoidalCategory.tensorUnit (C := SSet.{v}) ⟶ weight J := SSet.const j

local notation "T" => K.cotensor (weight J) A

/-- Evaluation at j is restriction of the actual cotensor. -/
def proj (j : J) : (T).obj ⟶ A :=
  (T).restrict (SimplicialCotensor.unit A) (vertex J j)

theorem diagonal_proj (j : J) : (T).diagonal ≫ proj K J A j = 𝟙 A := by
  unfold proj SimplicialCotensor.diagonal
  erw [← SimplicialCotensor.restrict_comp,
    SemiCartesianMonoidalCategory.isTerminalTensorUnit.hom_ext
      (vertex J j ≫ SemiCartesianMonoidalCategory.toUnit _) (𝟙 _), SimplicialCotensor.restrict_id]
  rfl


def coords : (X ⟶ (T).obj) ≃ (J → (X ⟶ A)) :=
  ((T).homEquiv X).trans ((Quasicategories.constHomEquiv J (sHom X A)).trans
    (Equiv.piCongrRight fun _ ↦ ((SSet.unitHomEquiv _).symm.trans
      ((SimplicialCotensor.unit A).homEquiv X).symm)))

theorem coords_apply (f : X ⟶ (T).obj) (j : J) :
    coords K J A X f j = f ≫ proj K J A j := by
  apply (((SimplicialCotensor.unit A).homEquiv X).symm_apply_eq).mpr
  apply (SSet.unitHomEquiv _).injective
  rw [Equiv.apply_symm_apply]
  change (SSet.unitHomEquiv _) (vertex J j ≫ (T).homEquiv X f) = _
  apply congrArg (SSet.unitHomEquiv _)
  refine Eq.trans ?_ ((SimplicialCotensor.unit A).homEquiv_apply
    (f ≫ (T).restrict (SimplicialCotensor.unit A) (vertex J j))).symm
  rw [SimplicialCotensor.homEquiv_apply, eHomWhiskerRight_comp,
    SimplicialCotensor.eval_restrict_assoc]

abbrev fan : Fan (fun _ : J ↦ A) := Fan.mk (T).obj (proj K J A)

def isLimit : Limits.IsLimit (fan K J A) :=
  Fan.IsLimit.mk _ (fun c ↦ (coords K J A c.pt).symm c.proj)
    (by
      intro c j
      change _ ≫ proj K J A j = _
      rw [← coords_apply, Equiv.apply_symm_apply])
    (by
      intro c m hm
      apply (coords K J A c.pt).injective
      rw [Equiv.apply_symm_apply]
      funext j
      exact (coords_apply K J A c.pt m j).trans (hm j))


open Bicategory

section Evaluation

variable {B : Type*} [Bicategory B] {U V W : B} {δ : V ⟶ W} {p : W ⟶ V}

/-- Evaluating the constant diagram, with associator and unitor visible. -/
def evaluate (e : δ ≫ p = 𝟙 V) (x : U ⟶ V) : (x ≫ δ) ≫ p ≅ x :=
  (α_ x δ p) ≪≫ whiskerLeftIso x (eqToIso e) ≪≫ (ρ_ x)

theorem evaluate_natural (e : δ ≫ p = 𝟙 V) {x y : U ⟶ V} (m : x ⟶ y) :
    (m ▷ δ) ▷ p ≫ (evaluate e y).hom = (evaluate e x).hom ≫ m := by
  simp only [evaluate, Iso.trans_hom, whiskerLeftIso_hom, Category.assoc]
  rw [associator_naturality_left_assoc, ← whisker_exchange_assoc, rightUnitor_naturality]

theorem evaluate_inv_natural (e : δ ≫ p = 𝟙 V) {x y : U ⟶ V} (m : x ⟶ y) :
    (evaluate e x).inv ≫ (m ▷ δ) ▷ p = m ≫ (evaluate e y).inv := by
  rw [← cancel_mono (evaluate e y).hom, Category.assoc, evaluate_natural,
    Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]

end Evaluation

local notation "D" => constant K (weight J) A
local notation "P" => fun j ↦ ofHom (proj K J A j)
local notation "R" => productProjectionFunctor (fan K J A) X

/-- Each family is the family of projections of some diagram. -/
theorem objects : Function.Bijective (R).obj :=
  productProjectionFunctor_obj_bijective _ _ (isLimit K J A)

/-- Cells of diagrams are exactly families of cells. -/
def cells (x y : of X ⟶ diagrams K (weight J) A) :
    (x ⟶ y) ≃ ((j : J) → (x ≫ (P) j ⟶ y ≫ (P) j)) :=
  Equiv.ofBijective (fun α j ↦ α ▷ (P) j)
    (productProjectionFunctor_map_bijective K _ X (isLimit K J A) x y)

theorem constant_proj (j : J) : D ≫ (P) j = 𝟙 (of A) := diagonal_proj K J A j

def evalIso (x : of X ⟶ of A) (j : J) : (x ≫ D) ≫ (P) j ≅ x :=
  evaluate (δ := D) (p := (P) j) (constant_proj K J A j) x



section Universal

variable {B : Type*} [Category* B] {I : Type*} {b : I → B} {t : B}

/-- An explicit universal arrow into the family. -/
def limitOfComponents (e : ∀ x, (x ⟶ t) ≃ ((i : I) → (x ⟶ b i)))
    (h : ∀ {x} (m : x ⟶ t) i, e x m i = m ≫ e t (𝟙 t) i) :
    Limits.IsLimit (Fan.mk t (e t (𝟙 t))) :=
  Fan.IsLimit.mk _ (fun c ↦ (e c.pt).symm c.proj)
    (by
      intro c j
      exact (h _ j).symm.trans (congrFun ((e c.pt).apply_symm_apply c.proj) j))
    (by
      intro c m hm
      exact (e c.pt).eq_symm_apply.mpr (funext fun j ↦ (h m j).trans (hm j)))

def colimitOfComponents (e : ∀ x, (t ⟶ x) ≃ ((i : I) → (b i ⟶ x)))
    (h : ∀ {x} (m : t ⟶ x) i, e x m i = e t (𝟙 t) i ≫ m) :
    Limits.IsColimit (Cofan.mk t (e t (𝟙 t))) :=
  Cofan.IsColimit.mk _ (fun c ↦ (e c.pt).symm c.inj)
    (by
      intro c j
      exact (h _ j).symm.trans (congrFun ((e c.pt).apply_symm_apply c.inj) j))
    (by
      intro c m hm
      exact (e c.pt).eq_symm_apply.mpr (funext fun j ↦ (h m j).trans (hm j)))

end Universal

section Products

variable {r : diagrams K (weight J) A ⟶ of A}
    (a : Bicategory.Adjunction (constant K (weight J) A) r)
    (d : of X ⟶ diagrams K (weight J) A)

/-- The adjunction sends an arrow into the product to its components. -/
def productEquiv (x : of X ⟶ of A) :
    (x ⟶ d ≫ r) ≃ ((j : J) → (x ⟶ d ≫ (P) j)) :=
  a.homEquiv₂.symm.trans ((cells K J A X (x ≫ D) d).trans
    (Equiv.piCongrRight fun j ↦ Iso.homCongr (evalIso K J A X x j) (Iso.refl _)))

theorem productEquiv_apply {x : of X ⟶ of A} (m : x ⟶ d ≫ r) (j : J) :
    productEquiv K J A X a d x m j = (evalIso K J A X x j).inv ≫
      (m ▷ D ≫ (α_ d r D).hom ≫ d ◁ a.counit ≫ (ρ_ d).hom) ▷ (P) j := by
  change (evalIso K J A X x j).inv ≫
    (m ▷ D ≫ (α_ d r D).hom ≫ d ◁ a.counit ≫ (ρ_ d).hom) ▷ (P) j ≫ 𝟙 _ = _
  rw [Category.comp_id]

theorem product_fac {x : of X ⟶ of A} (m : x ⟶ d ≫ r) (j : J) :
    productEquiv K J A X a d x m j =
      m ≫ productEquiv K J A X a d (d ≫ r) (𝟙 _) j := by
  rw [productEquiv_apply, productEquiv_apply, id_whiskerRight, Category.id_comp,
    comp_whiskerRight, ← Category.assoc, evalIso, evalIso, evaluate_inv_natural, Category.assoc]

def productLimit : Limits.IsLimit (Fan.mk (d ≫ r)
    (productEquiv K J A X a d (d ≫ r) (𝟙 _))) :=
  limitOfComponents (productEquiv K J A X a d) (product_fac K J A X a d)

end Products

section Coproducts

variable {l : diagrams K (weight J) A ⟶ of A}
    (a : Bicategory.Adjunction l (constant K (weight J) A))
    (d : of X ⟶ diagrams K (weight J) A)

/-- The adjunction sends an arrow out of the coproduct to its components. -/
def coproductEquiv (x : of X ⟶ of A) :
    (d ≫ l ⟶ x) ≃ ((j : J) → (d ≫ (P) j ⟶ x)) :=
  a.homEquiv₂.trans ((cells K J A X d (x ≫ D)).trans
    (Equiv.piCongrRight fun j ↦ Iso.homCongr (Iso.refl _) (evalIso K J A X x j)))

theorem coproductEquiv_apply {x : of X ⟶ of A} (m : d ≫ l ⟶ x) (j : J) :
    coproductEquiv K J A X a d x m j =
      ((ρ_ d).inv ≫ d ◁ a.unit ≫ (α_ d l D).inv ≫ m ▷ D) ▷ (P) j ≫
        (evalIso K J A X x j).hom := by
  change 𝟙 _ ≫ ((ρ_ d).inv ≫ d ◁ a.unit ≫ (α_ d l D).inv ≫ m ▷ D) ▷ (P) j ≫
    (evalIso K J A X x j).hom = _
  rw [Category.id_comp]

theorem coproduct_fac {x : of X ⟶ of A} (m : d ≫ l ⟶ x) (j : J) :
    coproductEquiv K J A X a d x m j =
      coproductEquiv K J A X a d (d ≫ l) (𝟙 _) j ≫ m := by
  rw [coproductEquiv_apply, coproductEquiv_apply, id_whiskerRight, Category.comp_id (α_ d l D).inv,
    ← Category.assoc _ _ (m ▷ D), ← Category.assoc _ _ (m ▷ D),
    comp_whiskerRight, Category.assoc, evalIso, evalIso, evaluate_natural]
  simp only [Category.assoc]

def coproductColimit : Limits.IsColimit (Cofan.mk (d ≫ l)
    (coproductEquiv K J A X a d (d ≫ l) (𝟙 _))) :=
  colimitOfComponents (coproductEquiv K J A X a d) (coproduct_fac K J A X a d)

end Coproducts



/-- All J-indexed families, not only those initially presented by diagrams. -/
theorem products (h : DiagramLimits.HasLimitsOfShape K (weight J) A) :
    HasProductsOfShape J (of X ⟶ of A) := by
  obtain ⟨r, ⟨a⟩⟩ := h
  constructor
  intro F
  obtain ⟨d, hd⟩ := (objects K J A X).surjective (F.obj ∘ Discrete.mk)
  suffices HasProduct (F.obj ∘ Discrete.mk) from
    hasLimit_of_iso Discrete.natIsoFunctor.symm
  rw [← hd]
  exact ⟨⟨_, productLimit K J A X a d⟩⟩

theorem coproducts (h : DiagramLimits.HasColimitsOfShape K (weight J) A) :
    HasCoproductsOfShape J (of X ⟶ of A) := by
  obtain ⟨l, ⟨a⟩⟩ := h
  constructor
  intro F
  obtain ⟨d, hd⟩ := (objects K J A X).surjective (F.obj ∘ Discrete.mk)
  suffices HasCoproduct (F.obj ∘ Discrete.mk) from
    hasColimit_of_iso Discrete.natIsoFunctor
  rw [← hd]
  exact ⟨⟨_, coproductColimit K J A X a d⟩⟩

/-- A specified product gives a limiting cone in the actual homotopy category. -/
def mapProduct {r : diagrams K (weight J) A ⟶ of A} (a : Bicategory.Adjunction D r)
    (d : of X ⟶ diagrams K (weight J) A) :
    Limits.IsLimit ((homFunctor X A).mapCone (Fan.mk (d ≫ r)
      (productEquiv K J A X a d (d ≫ r) (𝟙 _)))) :=
  isLimitOfPreserves _ (productLimit K J A X a d)

def mapCoproduct {l : diagrams K (weight J) A ⟶ of A} (a : Bicategory.Adjunction l D)
    (d : of X ⟶ diagrams K (weight J) A) :
    Limits.IsColimit ((homFunctor X A).mapCocone (Cofan.mk (d ≫ l)
      (coproductEquiv K J A X a d (d ≫ l) (𝟙 _)))) :=
  isColimitOfPreserves _ (coproductColimit K J A X a d)

theorem homProducts (h : DiagramLimits.HasLimitsOfShape K (weight J) A) :
    HasProductsOfShape J (sHom X A).HomotopyCategory := by
  let := products K J A X h
  exact CategoryTheory.Adjunction.hasLimitsOfShape_of_equivalence (homFunctor X A).inv

theorem homCoproducts (h : DiagramLimits.HasColimitsOfShape K (weight J) A) :
    HasCoproductsOfShape J (sHom X A).HomotopyCategory := by
  let := coproducts K J A X h
  exact CategoryTheory.Adjunction.hasColimitsOfShape_of_equivalence (homFunctor X A).inv

/-- Elements 2.3.3 at the terminal probe, including the empty shape. -/
theorem descent :
    let : Enriched.HasConicalTerminal SSet.{v} C := K.terminal
    (DiagramLimits.HasLimitsOfShape K (weight J) A →
      HasProductsOfShape J (sHom (⊤_ C) A).HomotopyCategory) ∧
    (DiagramLimits.HasColimitsOfShape K (weight J) A →
      HasCoproductsOfShape J (sHom (⊤_ C) A).HomotopyCategory) := by
  let : Enriched.HasConicalTerminal SSet.{v} C := K.terminal
  exact ⟨homProducts K J A (⊤_ C), homCoproducts K J A (⊤_ C)⟩

end

end LeanFormalizations.InfinityCosmos.DiscreteDiagramProducts
