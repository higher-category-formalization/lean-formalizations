module

public import RiehlVerity.InfinityCosmos.AbsoluteLiftingRestriction
public import RiehlVerity.InfinityCosmos.CommaClassification
public import RiehlVerity.InfinityCosmos.CommaRepresentation
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic

/-!
# The comma map associated to a left lifting cell

Emily Riehl and Dominic Verity, [*Elements of ∞-Category Theory* (2022),
Definition 2.3.5, p. 51](https://math.jhu.edu/~eriehl/elements.pdf#page=65),
[Definition 3.5.1, p. 82](https://math.jhu.edu/~eriehl/elements.pdf#page=96),
and [the dual of equation (3.5.4) in Theorem 3.5.3, p. 83](https://math.jhu.edu/~eriehl/elements.pdf#page=97).
A left lifting cell induces a map from the left representation of its lift to the
target comma object over the ordered product. On maps with specified projections,
composition with this map implements the left lifting factorization.

We use Mathlib's
[left lifts and their restrictions](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Extension.lean#L174-L234)
by Yuma Mizuno (copyright (c) 2023 Yuma Mizuno),
[whiskering, associators and unitors](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Basic.lean#L61-L112)
by Yuma Mizuno (copyright (c) 2021 Yuma Mizuno),
[strictness laws](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Strict/Basic.lean#L37-L78)
by Yuma Mizuno (copyright (c) 2022 Yuma Mizuno), and
[coherence tactics](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Tactic/CategoryTheory/Bicategory/Basic.lean#L42-L57)
by Yuma Mizuno (copyright (c) 2024 Yuma Mizuno).
We also use
[arrow objects and their injectivity at fixed endpoints](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Comma/Arrow.lean#L50-L102)
and [transport of arrow objects](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Comma/Arrow.lean#L145-L160)
by Markus Himmel (copyright (c) 2020 Markus Himmel),
[isomorphisms from endpoint equalities](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/EqToHom.lean#L205-L215)
by Reid Barton and Kim Morrison (copyright (c) 2018 Reid Barton),
[binary product projections and extensionality](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/BinaryProducts/BinaryProducts.lean#L50-L104)
by Kim Morrison and Bhavik Mehta (copyright (c) 2019 Kim Morrison),
[quotient representatives](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Data/Quot.lean#L359-L380)
by Johannes Hölzl (copyright (c) 2017 Johannes Hölzl), and the
[inverse law for an equivalence](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Logic/Equiv/Defs.lean#L247)
by Leonardo de Moura and Mario Carneiro (copyright (c) 2015 Microsoft Corporation).

All rights reserved. Mathlib is licensed under Apache-2.0
(see `LICENSES/Mathlib-Apache-2.0.txt`). Original contributions are licensed under
MIT OR Apache-2.0.
-/

public section

open CategoryTheory Bicategory Limits SimplicialCategory
open scoped Bicategory

universe v u

namespace LeanFormalizations.InfinityCosmos

open HomotopyTwoCategory AbsoluteLifting

private theorem whiskerLeft_leftFactor {L : Type*} [Bicategory L]
    {A B C X Y : L} {f : B ⟶ A} {g : C ⟶ A} {ℓ : C ⟶ B}
    (η : g ⟶ ℓ ≫ f) (a : Y ⟶ X) (c : X ⟶ C) (b : X ⟶ B)
    (β : c ≫ ℓ ⟶ b ≫ 𝟙 B) :
    a ◁ leftFactor (LeftLift.mk ℓ η) c b (β ≫ (ρ_ b).hom) =
      (α_ a c g).inv ≫ leftFactor (LeftLift.mk ℓ η) (a ≫ c) (a ≫ b)
        (((α_ a c ℓ).hom ≫ (a ◁ β) ≫ (α_ a b (𝟙 B)).inv) ≫ (ρ_ (a ≫ b)).hom) ≫
        (α_ a b f).hom := by
  simp only [leftFactor, LeftLift.whisker_unit]
  bicategory

private theorem arrow_mk_whiskerLeft_leftFactor {L : Type*} [Bicategory L] [Bicategory.Strict L]
    {A B C X Y : L} {f : B ⟶ A} {g : C ⟶ A} {ℓ : C ⟶ B}
    (η : g ⟶ ℓ ≫ f) (a : Y ⟶ X) (c : X ⟶ C) (b : X ⟶ B)
    (β : c ≫ ℓ ⟶ b ≫ 𝟙 B) :
    Arrow.mk (a ◁ leftFactor (LeftLift.mk ℓ η) c b (β ≫ (ρ_ b).hom)) =
      Arrow.mk (leftFactor (LeftLift.mk ℓ η) (a ≫ c) (a ≫ b)
        (((α_ a c ℓ).hom ≫ (a ◁ β) ≫ (α_ a b (𝟙 B)).inv) ≫ (ρ_ (a ≫ b)).hom)) := by
  simp only [whiskerLeft_leftFactor, Bicategory.Strict.associator_eqToIso, eqToIso.hom,
    eqToIso.inv, Arrow.arrow_mk_eqToHom_comp, Arrow.arrow_mk_comp_eqToHom]

private theorem arrow_mk_leftFactor_congr {L : Type*} [Bicategory L]
    {A B C X : L} {f : B ⟶ A} {g : C ⟶ A} {ℓ : C ⟶ B}
    (η : g ⟶ ℓ ≫ f) {c c' : X ⟶ C} {b b' : X ⟶ B}
    {β : c ≫ ℓ ⟶ b ≫ 𝟙 B} {β' : c' ≫ ℓ ⟶ b' ≫ 𝟙 B}
    (hc : c = c') (hb : b = b') (hβ : Arrow.mk β = Arrow.mk β') :
    Arrow.mk (leftFactor (LeftLift.mk ℓ η) c b (β ≫ (ρ_ b).hom)) =
      Arrow.mk (leftFactor (LeftLift.mk ℓ η) c' b' (β' ≫ (ρ_ b').hom)) := by
  subst c' b'
  rw [(Arrow.mk_inj _ _).1 hβ]

variable {D : Type u} [Category.{v} D] [SimplicialCategory D] {A B C X : D}
variable (K : InfinityCosmos D) (f : B ⟶ A) (g : C ⟶ A) (ℓ : C ⟶ B)
variable (η : ofHom g ⟶ ofHom ℓ ≫ ofHom f)

local notation "p₀" => ofHom (commaP0 K ℓ (𝟙 B))
local notation "p₁" => ofHom (commaP1 K ℓ (𝟙 B))
local notation "φ" => leftRepresentationCell K ℓ

private theorem arrow_mk_commaPastedCell {c : of X ⟶ of C} {b : of X ⟶ of B}
    (a : CommaMap K g f c b) :
    Arrow.mk (commaPastedCell K g f c b a) = Arrow.mk (a.hom ◁ commaCell K g f) := by
  rw [commaPastedCell, Arrow.arrow_mk_eqToHom_comp]
  exact Arrow.arrow_mk_comp_eqToHom (a.hom ◁ commaCell K g f) _

/-- The given left lifting cell pasted with the triangular cell of the left representation. -/
@[expose] noncomputable def leftLiftingCommaCell : p₀ ≫ ofHom g ⟶ p₁ ≫ ofHom f :=
  leftFactor (LeftLift.mk (ofHom ℓ) η) p₀ p₁ φ

/-- The left dual of the pasting of equation (3.5.4), with its inverse associator displayed. -/
theorem leftLiftingCommaCell_eq :
    leftLiftingCommaCell K f g ℓ η =
      (p₀ ◁ η) ≫ (α_ p₀ (ofHom ℓ) (ofHom f)).inv ≫ (φ ▷ ofHom f) := by
  exact Category.assoc _ _ _

/-- A chosen map of comma objects realizing the left lifting pasting, with both strict projections. -/
noncomputable def leftLiftingCommaMap : CommaMap K g f p₀ p₁ :=
  ((commaClassification K g f p₀ p₁).symm (leftLiftingCommaCell K f g ℓ η)).out

/-- Pulling the target comma cone back along the chosen map gives the pasted cell,
with the endpoints transported along the two projection equalities. -/
@[simp] theorem leftLiftingCommaMap_pastedCell :
    commaPastedCell K g f p₀ p₁ (leftLiftingCommaMap K f g ℓ η) =
      leftLiftingCommaCell K f g ℓ η := by
  rw [← commaClassification_mk, leftLiftingCommaMap, Quotient.out_eq, Equiv.apply_symm_apply]

/-- Before endpoint transport, the two pastings give the same arrow object. -/
theorem leftLiftingCommaMap_whisker :
    Arrow.mk ((leftLiftingCommaMap K f g ℓ η).hom ◁ commaCell K g f) =
      Arrow.mk (leftLiftingCommaCell K f g ℓ η) :=
  (arrow_mk_commaPastedCell K f g _).symm.trans
    (congrArg Arrow.mk (leftLiftingCommaMap_pastedCell K f g ℓ η))

/-- The chosen map is a morphism in the enriched slice over the ordered product `B × C`. -/
@[expose] noncomputable def leftLiftingCommaSliceHom :
    let : HasBinaryProducts D := SimplicialBinaryProduct.hasBinaryProducts K
    leftRepresentation K ℓ ⟶ commaSlice K g f := by
  let : HasBinaryProducts D := SimplicialBinaryProduct.hasBinaryProducts K
  let y := leftLiftingCommaMap K f g ℓ η
  let m : comma K ℓ (𝟙 B) ⟶ comma K g f := y.hom
  refine Slice.homMk m ?_
  change m ≫ commaProjection K g f = commaProjection K ℓ (𝟙 B)
  rw [commaProjection_eq_prod_lift K g f, commaProjection_eq_prod_lift K ℓ (𝟙 B)]
  apply prod.hom_ext (X := B) (Y := C)
  · rw [Category.assoc, prod.lift_fst, prod.lift_fst]
    exact y.fac₁
  · rw [Category.assoc, prod.lift_snd, prod.lift_snd]
    exact y.fac₀

/-- The slice morphism has the chosen comma map as its underlying map. -/
@[simp] theorem leftLiftingCommaSliceHom_left :
    (leftLiftingCommaSliceHom K f g ℓ η).left = (leftLiftingCommaMap K f g ℓ η).hom :=
  rfl

variable {c : of X ⟶ of C} {b : of X ⟶ of B}
variable (a : CommaMap K ℓ (𝟙 B) c b)
variable (y : CommaMap K g f (ofHom (commaP0 K ℓ (𝟙 B))) (ofHom (commaP1 K ℓ (𝟙 B))))

/-- Compose a test map into the left representation with a map over the same projections. -/
@[expose] noncomputable def leftLiftingCommaMapComp : CommaMap K g f c b where
  hom := a.hom ≫ y.hom
  fac₀ := by rw [Bicategory.Strict.assoc, y.fac₀, a.fac₀]
  fac₁ := by rw [Bicategory.Strict.assoc, y.fac₁, a.fac₁]

/-- Pasting the composite with any realization of the left lifting pasting computes left
factorization on the classified test cell after removing the identity leg by the right unitor. -/
theorem leftLiftingCommaMapComp_pastedCell_of_realization
    (hy : commaPastedCell K g f p₀ p₁ y = leftLiftingCommaCell K f g ℓ η) :
    commaPastedCell K g f c b (leftLiftingCommaMapComp K f g ℓ a y) =
      leftFactor (LeftLift.mk (ofHom ℓ) η) c b (commaPastedCell K ℓ (𝟙 B) c b a ≫ (ρ_ b).hom) := by
  apply (Arrow.mk_inj _ _).1
  rw [arrow_mk_commaPastedCell]
  change Arrow.mk ((a.hom ≫ y.hom) ◁ commaCell K g f) = _
  have hy' : Arrow.mk (y.hom ◁ commaCell K g f) = Arrow.mk (leftLiftingCommaCell K f g ℓ η) :=
    (arrow_mk_commaPastedCell K f g y).symm.trans (congrArg Arrow.mk hy)
  rw [Bicategory.comp_whiskerLeft]
  simp only [Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
    Arrow.arrow_mk_eqToHom_comp, Arrow.arrow_mk_comp_eqToHom]
  let whisker (δ : Arrow (of (comma K ℓ (𝟙 B)) ⟶ of A)) := Arrow.mk (a.hom ◁ δ.hom)
  refine (congrArg whisker hy').trans ?_
  change Arrow.mk (a.hom ◁ leftFactor (LeftLift.mk (ofHom ℓ) η) p₀ p₁
    (commaCell K ℓ (𝟙 B) ≫ (ρ_ p₁).hom)) = _
  refine (arrow_mk_whiskerLeft_leftFactor η a.hom p₀ p₁ (commaCell K ℓ (𝟙 B))).trans ?_
  apply arrow_mk_leftFactor_congr η a.fac₀ a.fac₁
  simp only [Bicategory.Strict.associator_eqToIso, eqToIso.hom, eqToIso.inv,
    Arrow.arrow_mk_eqToHom_comp, Arrow.arrow_mk_comp_eqToHom]
  exact (arrow_mk_commaPastedCell K (𝟙 B) ℓ a).symm

/-- Composition with the chosen comma map implements left factorization. -/
theorem leftLiftingCommaMapComp_pastedCell :
    commaPastedCell K g f c b (leftLiftingCommaMapComp K f g ℓ a (leftLiftingCommaMap K f g ℓ η)) =
      leftFactor (LeftLift.mk (ofHom ℓ) η) c b (commaPastedCell K ℓ (𝟙 B) c b a ≫ (ρ_ b).hom) :=
  leftLiftingCommaMapComp_pastedCell_of_realization K f g ℓ η a _
    (leftLiftingCommaMap_pastedCell K f g ℓ η)

end LeanFormalizations.InfinityCosmos
