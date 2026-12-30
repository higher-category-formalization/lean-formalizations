module

public import RiehlVerity.InfinityCosmos.ExternalFullyFaithfulReflection
public import RiehlVerity.InfinityCosmos.CosmologicalAbsoluteLeftLifting
public import RiehlVerity.InfinityCosmos.AbsoluteLiftingComposition
import RiehlVerity.InfinityCosmos.InitialUniversalDiagrams
import all RiehlVerity.InfinityCosmos.ExternalFullyFaithfulReflection

/-!
# Associativity of tensors and cotensors of elements

[Elements, Exercise 4.3.iii](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=131), printed p. 117.
The two successive transposes identify iterated diagram objects with
diagrams on a product. This identification respects the constant diagram.
Apply the second power to the first absolute lifting, restrict it along
the parameter diagonal and paste the second lifting. Both orders therefore
give the universal property for the same product. Uniqueness compares
them with any specified solution, including in families.

Mathlib [enriched precomposition](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Enriched/Ordinary/Basic.lean#L67)
by Joël Riou (copyright 2024),
[Yoneda](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Yoneda.lean#L891)
by Kim Morrison (copyright 2017),
[structured arrow projections](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Comma/StructuredArrow/Basic.lean)
by Adam Topaz and Kim Morrison (copyright 2021 Kim Morrison),
[Kan lifts](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Kan/IsKan.lean)
by Yuma Mizuno (copyright 2023). Apache-2.0, see `LICENSES/Mathlib-Apache-2.0.txt`.
-/

@[expose] public section

open CategoryTheory SimplicialCategory Enriched Bicategory
open scoped MonoidalCategory

universe v u

namespace LeanFormalizations.InfinityCosmos.AssociativePowers

open HomotopyTwoCategory AbsoluteLifting DiagramLimits SimplicialCotensor

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] (K : InfinityCosmos C)
    {I J P : SSet.{v}} {A X Y : C}

section Flatten

open CartesianMonoidalCategory

variable (T : SimplicialCotensor I A) (U : SimplicialCotensor J T.obj)

private def flat (X : C) : (X ⟶ U.obj) ≃ (I ⊗ J ⟶ sHom X A) :=
  (U.homEquiv X).trans (transpose T X J)

private theorem flat_comp (h : X ⟶ Y) (f : Y ⟶ U.obj) :
    flat T U X (h ≫ f) = flat T U Y f ≫ eHomWhiskerRight SSet h A := by
  ext n z
  rcases z with ⟨i,j⟩
  simp only [flat, Equiv.trans_apply, homEquiv_apply, eHomWhiskerRight_comp]
  refine (transpose_app T (U.eval ≫ eHomWhiskerRight SSet f T.obj ≫
    eHomWhiskerRight SSet h T.obj) n i j).trans ?_
  change _ = (sHomComp X Y A).app n ((eHomEquiv SSet h).app n PUnit.unit,
    (transpose T Y J (U.eval ≫ eHomWhiskerRight SSet f T.obj)).app n (i, j))
  rw [transpose_app]
  exact assoc_app ((eHomEquiv SSet h).app n PUnit.unit)
    ((U.eval ≫ eHomWhiskerRight SSet f T.obj).app n j) (T.eval.app n i)

private theorem flat_constant :
    flat T U A (T.diagonal ≫ U.diagonal) = toUnit _ ≫ eId SSet A := by
  rw [flat_comp]
  suffices h : flat T U T.obj U.diagonal = CartesianMonoidalCategory.fst I J ≫ T.eval by
    rw [h, Category.assoc, eval_diagonal, ← Category.assoc, toUnit_unique
      (CartesianMonoidalCategory.fst I J ≫ toUnit I) (toUnit (I ⊗ J))]
  change transpose T T.obj J (U.homEquiv _ _) = _
  rw [homEquiv_apply, eval_diagonal]
  ext n z
  rcases z with ⟨i, j⟩
  refine (transpose_app T (toUnit J ≫ eId SSet T.obj) n i j).trans ?_
  exact congrArg (fun p ↦ p.app n (T.eval.app n i)) (e_id_comp SSet T.obj A)
/-- Flatten two powers along any identification of the weight with the product.
The specified diagonal is preserved, also for the symmetry of the two weights. -/
theorem flatten (V : SimplicialCotensor P A) (σ : P ≅ I ⊗ J) :
    ∃ i : U.obj ≅ V.obj, (T.diagonal ≫ U.diagonal) ≫ i.hom = V.diagonal := by
  let m := (V.homEquiv U.obj).symm (σ.hom ≫ flat T U U.obj (𝟙 _))
  have hm (X : C) (f : X ⟶ U.obj) :
      V.homEquiv X (f ≫ m) = σ.hom ≫ flat T U X f := by
    rw [homEquiv_apply, eHomWhiskerRight_comp, ← Category.assoc, ← homEquiv_apply]
    dsimp only [m]
    rw [Equiv.apply_symm_apply, Category.assoc, ← flat_comp, Category.comp_id]
  have : IsIso m := by
    apply isIso_of_yoneda_map_bijective
    intro X
    let e := (flat T U X).trans ((σ.symm.homCongr (Iso.refl _)).trans (V.homEquiv X).symm)
    suffices (fun f : X ⟶ U.obj ↦ f ≫ m) = e by rw [this]; exact e.bijective
    funext f
    apply (V.homEquiv X).injective
    rw [hm]
    simp [e]
  refine ⟨asIso m, ?_⟩
  apply (V.homEquiv A).injective
  change V.homEquiv A (_ ≫ m) = _
  rw [hm, flat_constant, homEquiv_apply, eval_diagonal, ← Category.assoc,
    toUnit_unique (σ.hom ≫ toUnit _) (toUnit P)]

end Flatten
section Pasting

variable {B D : C}

private def L (f : B ⟶ A) (g : X ⟶ A) (l : X ⟶ B) : Prop :=
  ∃ η : ofHom g ⟶ ofHom l ≫ ofHom f, Nonempty (LeftLift.IsAbsKan (LeftLift.mk (ofHom l) η))

private def R (f : B ⟶ A) (g : X ⟶ A) (r : X ⟶ B) : Prop :=
  ∃ ρ : ofHom r ≫ ofHom f ⟶ ofHom g, Nonempty (RightLift.IsAbsKan (RightLift.mk (ofHom r) ρ))

variable {f : B ⟶ A} {g : X ⟶ A} {b : X ⟶ B} {k : D ⟶ B} {d : X ⟶ D}

private theorem L.paste (p : L f g b) (q : L k b d) : L (k ≫ f) g d := by
  obtain ⟨η, ⟨h⟩⟩ := p
  obtain ⟨θ, h'⟩ := q
  exact ⟨_, (isAbsKan_iff_pasteLeft h (LeftLift.mk (ofHom d) θ)).mp h'⟩

private theorem R.paste (p : R f g b) (q : R k b d) : R (k ≫ f) g d := by
  obtain ⟨ρ, ⟨h⟩⟩ := p
  obtain ⟨τ, h'⟩ := q
  exact ⟨_, (isAbsKan_iff_pasteRight h (RightLift.mk (ofHom d) τ)).mp h'⟩

private theorem L.extend (p : L f g b) (i : A ≅ D) : L (f ≫ i.hom) (g ≫ i.hom) b := by
  let adj := InitialUniversalDiagrams.isoAdj i.symm
  have h : L i.hom (g ≫ i.hom) ((g ≫ i.hom) ≫ i.inv) :=
    ⟨_, ⟨leftOfAdjunction adj (ofHom (g ≫ i.hom))⟩⟩
  rw [Category.assoc, i.hom_inv_id, Category.comp_id] at h
  exact h.paste p

private theorem R.extend (p : R f g b) (i : A ≅ D) : R (f ≫ i.hom) (g ≫ i.hom) b := by
  let adj := InitialUniversalDiagrams.isoAdj i
  have h : R i.hom (g ≫ i.hom) ((g ≫ i.hom) ≫ i.inv) :=
    ⟨_, ⟨rightOfAdjunction adj (ofHom (g ≫ i.hom))⟩⟩
  rw [Category.assoc, i.hom_inv_id, Category.comp_id] at h
  exact h.paste p

private theorem L.unique {b' : X ⟶ B} (p : L f g b) (q : L f g b') :
    Nonempty (ofHom b ≅ ofHom b') := by
  obtain ⟨_, ⟨h⟩⟩ := p
  obtain ⟨_, ⟨j⟩⟩ := q
  exact ⟨(StructuredArrow.proj _ _).mapIso (LeftLift.IsKan.uniqueUpToIso h.isKan j.isKan)⟩

private theorem R.unique {b' : X ⟶ B} (p : R f g b) (q : R f g b') :
    Nonempty (ofHom b ≅ ofHom b') := by
  obtain ⟨_, ⟨h⟩⟩ := p
  obtain ⟨_, ⟨j⟩⟩ := q
  exact ⟨(CostructuredArrow.proj _ _).mapIso (RightLift.IsKan.uniqueUpToIso h.isKan j.isKan)⟩
variable (W : SSet.{v})

local notation "F" => cotensorCosmological K W
local notation "G" => underlyingFunctor (CosmologicalFunctor.enriched F)

private theorem diag (x : X ⟶ A) :
    (K.cotensor W X).diagonal ≫ (G).map x = x ≫ (K.cotensor W A).diagonal := by
  change _ ≫ (underlyingFunctor (enriched (K.cotensor W))).map x = _
  rw [enriched_map]
  exact diagonal_naturality _ _ _

private theorem L.power (p : L f g b) :
    L ((G).map f) (g ≫ (K.cotensor W A).diagonal) (b ≫ (K.cotensor W B).diagonal) := by
  erw [← diag K W g, ← diag K W b]
  obtain ⟨η, h⟩ := p
  obtain ⟨h'⟩ := (F).mapLeftLifting_isAbsKan f g b η h
  exact ⟨_, ⟨restrictLeft h' (ofHom (K.cotensor W X).diagonal)⟩⟩

private theorem R.power (p : R f g b) :
    R ((G).map f) (g ≫ (K.cotensor W A).diagonal) (b ≫ (K.cotensor W B).diagonal) := by
  erw [← diag K W g, ← diag K W b]
  obtain ⟨ρ, h⟩ := p
  obtain ⟨h'⟩ := (F).mapRightLifting_isAbsKan f g b ρ h
  exact ⟨_, ⟨restrictRight h' (ofHom (K.cotensor W X).diagonal)⟩⟩

end Pasting
section Product

variable (σ : P ≅ I ⊗ J) {a b c : X ⟶ A}

local notation "δ" W:max => SimplicialCotensor.diagonal (K.cotensor W A)
local notation "G" => underlyingFunctor (CosmologicalFunctor.enriched (cotensorCosmological K J))

include σ

private theorem L.product (h : L (δ I) (a ≫ δ I) b) (k : L (δ J) (b ≫ δ J) c) :
    L (δ P) (a ≫ δ P) c := by
  obtain ⟨i, hi⟩ := flatten (K.cotensor I A) (K.cotensor J _) (K.cotensor P A) σ
  have w : L (δ J ≫ (G).map (δ I))
      ((a ≫ δ I) ≫ (K.cotensor J _).diagonal) c := (h.power K J).paste k
  erw [diag K J (δ I)] at w
  have v := w.extend i
  erw [hi, Category.assoc a, Category.assoc a, hi] at v
  exact v

private theorem R.product (h : R (δ I) (a ≫ δ I) b) (k : R (δ J) (b ≫ δ J) c) :
    R (δ P) (a ≫ δ P) c := by
  obtain ⟨i, hi⟩ := flatten (K.cotensor I A) (K.cotensor J _) (K.cotensor P A) σ
  have w : R (δ J ≫ (G).map (δ I))
      ((a ≫ δ I) ≫ (K.cotensor J _).diagonal) c := (h.power K J).paste k
  erw [diag K J (δ I)] at w
  have v := w.extend i
  erw [hi, Category.assoc a, Category.assoc a, hi] at v
  exact v
omit σ

local notation "Tensor" W:max x:max y:max =>
  (∃ η : ofHom (x ≫ δ W) ⟶ ofHom y ≫ ofHom (δ W),
    DiagramLimits.IsColimit K W A (ofHom (x ≫ δ W)) (ofHom y) η)
local notation "Cotensor" W:max x:max y:max =>
  (∃ ρ : ofHom y ≫ ofHom (δ W) ⟶ ofHom (x ≫ δ W),
    DiagramLimits.IsLimit K W A (ofHom (x ≫ δ W)) (ofHom y) ρ)

include σ in
/-- Two successive tensors already compute the colimit at the product. -/
theorem tensorProduct (h : Tensor I a b) (k : Tensor J b c) : Tensor P a c :=
  L.product K σ h k

include σ in
/-- Two successive cotensors already compute the limit at the product. -/
theorem cotensorProduct (h : Cotensor I a b) (k : Cotensor J b c) : Cotensor P a c :=
  R.product K σ h k

variable {d e z : X ⟶ A}

/-- The two orders of tensoring are compared to the very same chosen tensor.
Here b and d are the inner tensors by I and J respectively. -/
theorem tensors (h : Tensor I a b) (k : Tensor J b c)
    (h' : Tensor J a d) (k' : Tensor I d e) (p : Tensor (I ⊗ J) a z) :
    Nonempty (ofHom e ≅ ofHom z) ∧ Nonempty (ofHom z ≅ ofHom c) :=
  ⟨L.unique (L.product K (β_ I J) h' k') p, L.unique p (L.product K (Iso.refl _) h k)⟩

/-- The two orders of cotensoring, with no tensors assumed. -/
theorem cotensors (h : Cotensor I a b) (k : Cotensor J b c)
    (h' : Cotensor J a d) (k' : Cotensor I d e) (p : Cotensor (I ⊗ J) a z) :
    Nonempty (ofHom e ≅ ofHom z) ∧ Nonempty (ofHom z ≅ ofHom c) :=
  ⟨R.unique (R.product K (β_ I J) h' k') p, R.unique p (R.product K (Iso.refl _) h k)⟩

end Product

end

end LeanFormalizations.InfinityCosmos.AssociativePowers
