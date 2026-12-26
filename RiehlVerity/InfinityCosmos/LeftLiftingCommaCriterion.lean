module

public import RiehlVerity.InfinityCosmos.LeftLiftingCommaEquivalence

import RiehlVerity.InfinityCosmos.CommaFiberedTransport
import RiehlVerity.InfinityCosmos.ArrowPastingFactorization

/-!
# The comma criterion for absolute left liftings

Emily Riehl and Dominic Verity, [*Elements of ∞-Category Theory* (2022),
Definition 2.3.5, p. 51](https://math.jhu.edu/~eriehl/elements.pdf#page=65),
[left representation, Definition 3.5.1, p. 82](https://math.jhu.edu/~eriehl/elements.pdf#page=96),
[duality before Theorem 3.5.3 and equation (3.5.4), p. 83](https://math.jhu.edu/~eriehl/elements.pdf#page=97),
and [the converse, p. 84](https://math.jhu.edu/~eriehl/elements.pdf#page=98) and
[p. 85](https://math.jhu.edu/~eriehl/elements.pdf#page=99).
The specified equivalence over the ordered product transports the weak comma property to the
pasted cone (Proposition 3.4.11). The left representation classifies maps up to isomorphism
preserving both projections (Proposition 3.4.7). Pasting with the transported cone then
implements the absolute left factorization.

We use Mathlib's
[left lifts](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Extension.lean#L174-L234)
and [absolute left Kan lifts](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Kan/IsKan.lean#L144-L229)
by Yuma Mizuno (copyright (c) 2023 Yuma Mizuno),
[whiskering laws](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Basic.lean#L77-L116)
by Yuma Mizuno (copyright (c) 2021 Yuma Mizuno),
[strictness laws](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Strict/Basic.lean#L37-L78)
by Yuma Mizuno (copyright (c) 2022 Yuma Mizuno), and
[bicategorical equivalences](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Adjunction/Basic.lean#L241-L257)
by Yuma Mizuno and Fernando Chu (copyright (c) 2023 Yuma Mizuno).
We also use
[arrow objects and their injectivity at fixed endpoints](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Comma/Arrow.lean#L50-L102)
and [transport of arrow objects](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Comma/Arrow.lean#L145-L160)
by Markus Himmel (copyright (c) 2020 Markus Himmel),
[equality morphisms](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/EqToHom.lean#L43-L62)
and [their isomorphisms](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/EqToHom.lean#L209-L239),
[objectwise equality for equal functors](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/EqToHom.lean#L275-L279)
by Reid Barton and Kim Morrison (copyright (c) 2018 Reid Barton),
[isomorphism identities](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Iso.lean#L86-L119),
[cancellation by isomorphisms](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Iso.lean#L195-L200)
and [conversion of an invertible morphism to an isomorphism](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Iso.lean#L276-L279)
by Tim Baumann, Stephen Morgan, Kim Morrison and Floris van Doorn
(copyright (c) 2017 Kim Morrison),
[binary product lifts](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/BinaryProducts/BinaryProducts.lean#L82-L104)
by Kim Morrison and Bhavik Mehta (copyright (c) 2019 Kim Morrison),
[quotient representatives](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Data/Quot.lean#L359-L380)
by Johannes Hölzl (copyright (c) 2017 Johannes Hölzl),
[bijections](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Logic/Function/Defs.lean#L153-L163)
by Leonardo de Moura, Jeremy Avigad and Haitao Zhang (copyright (c) 2014 Microsoft Corporation), and
[the inverse law for an equivalence](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/Logic/Equiv/Defs.lean#L247)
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

private theorem square_of_arrow_mk_eq {H : Type*} [Category H] {U V U' V' : H}
    {α : U ⟶ V} {β : U' ⟶ V'} (h : Arrow.mk α = Arrow.mk β)
    (h₀ : U = U') (h₁ : V = V') : α ≫ eqToHom h₁ = eqToHom h₀ ≫ β := by
  subst U' V'
  simpa only [Arrow.mk_inj, eqToHom_refl, Category.comp_id, Category.id_comp] using h

variable {D : Type u} [Category.{v} D] [SimplicialCategory D] {A B C X : D}
variable (K : InfinityCosmos D) (f : B ⟶ A) (g : C ⟶ A) (ℓ : C ⟶ B)
variable (η : ofHom g ⟶ ofHom ℓ ≫ ofHom f)

local notation "S" => comma K ℓ (𝟙 B)
local notation "p₀" => ofHom (commaP0 K ℓ (𝟙 B))
local notation "p₁" => ofHom (commaP1 K ℓ (𝟙 B))
local notation "δ" => leftLiftingCommaCell K f g ℓ η
local notation "t" => LeftLift.mk (ofHom ℓ) η

private theorem arrow_mk_commaPastedCell {c : of X ⟶ of C} {b : of X ⟶ of B}
    (a : CommaMap K g f c b) :
    Arrow.mk (commaPastedCell K g f c b a) = Arrow.mk (a.hom ◁ commaCell K g f) := by
  rw [commaPastedCell, Arrow.arrow_mk_eqToHom_comp]
  exact Arrow.arrow_mk_comp_eqToHom (a.hom ◁ commaCell K g f) _

private theorem isWeakCommaCone_of_sliceEquivalence :
    let : HasBinaryProducts D := SimplicialBinaryProduct.hasBinaryProducts K
    ∀ (p : S ⟶ B ⨯ C) (hp : K.isofibrations p)
      (_h : p = prod.lift (commaP1 K ℓ (𝟙 B)) (commaP0 K ℓ (𝟙 B)))
      (e : Bicategory.Equivalence (of (Slice.mk p hp)) (of (commaSlice K g f))),
      Arrow.mk δ = Arrow.mk (ofHom e.hom.left ◁ commaCell K g f) →
        IsWeakCommaCone (f := g) (g := f) δ := by
  let : HasBinaryProducts D := SimplicialBinaryProduct.hasBinaryProducts K
  dsimp only
  intro p hp h e he
  subst p
  exact commaFiberedTransport_isWeakCommaCone K hp e δ he

private theorem fiberedIso_of_arrow_mk_pasting_eq {c : of X ⟶ of C} {b : of X ⟶ of B}
    {a a' : CommaMap K ℓ (𝟙 B) c b} (hδ : IsWeakCommaCone (f := g) (g := f) δ)
    (h : Arrow.mk (a.hom ◁ δ) = Arrow.mk (a'.hom ◁ δ)) :
    CommaFiberedIso K ℓ (𝟙 B) c b a a' := by
  have leg {U V : D} (p : of S ⟶ of U) (k : of U ⟶ of V)
      (hp : a.hom ≫ p = a'.hom ≫ p) (hk : a.hom ≫ p ≫ k = a'.hom ≫ p ≫ k) :
      (α_ a.hom p k).inv ≫ (eqToHom hp ▷ k) ≫ (α_ a'.hom p k).hom = eqToHom hk := by
    simp only [Bicategory.Strict.associator_eqToIso, eqToIso.inv, eqToIso.hom,
      Bicategory.eqToHom_whiskerRight, eqToHom_trans]
  -- Equal pastings give the square for the transported identities on both projections.
  obtain ⟨τ, hτ₀, hτ₁⟩ := hδ.twoCellInduction
    (eqToHom (a.fac₀.trans a'.fac₀.symm)) (eqToHom (a.fac₁.trans a'.fac₁.symm)) (by
      erw [leg p₀ (ofHom g) _ (congrArg Arrow.left h),
        leg p₁ (ofHom f) _ (congrArg Arrow.right h)]
      exact square_of_arrow_mk_eq h (congrArg Arrow.left h) (congrArg Arrow.right h))
  have : IsIso τ := hδ.twoCellConservativity τ
    (by rw [hτ₀]; infer_instance) (by rw [hτ₁]; infer_instance)
  exact ⟨asIso τ, hτ₀, hτ₁⟩

private theorem exists_commaPastedCell_comp_rightUnitor (c : of X ⟶ of C) (b : of X ⟶ of B)
    (γ : c ≫ ofHom ℓ ⟶ b) :
    ∃ a : CommaMap K ℓ (𝟙 B) c b, commaPastedCell K ℓ (𝟙 B) c b a ≫ (ρ_ b).hom = γ := by
  let β : c ≫ ofHom ℓ ⟶ b ≫ ofHom (𝟙 B) := γ ≫ (ρ_ b).inv
  let q := (commaClassification K ℓ (𝟙 B) c b).symm β
  refine ⟨q.out, ?_⟩
  rw [← commaClassification_mk, Quotient.out_eq]
  refine (congrArg (fun m ↦ m ≫ (ρ_ b).hom)
    ((commaClassification K ℓ (𝟙 B) c b).apply_symm_apply β)).trans ?_
  exact (Iso.comp_inv_eq (ρ_ b).symm).2 rfl

variable (y : CommaMap K g f (ofHom (commaP0 K ℓ (𝟙 B))) (ofHom (commaP1 K ℓ (𝟙 B))))
variable (hy : commaPastedCell K g f (ofHom (commaP0 K ℓ (𝟙 B)))
  (ofHom (commaP1 K ℓ (𝟙 B))) y = leftLiftingCommaCell K f g ℓ η)

include hy in
private theorem arrow_mk_paste_eq_leftFactor {c : of X ⟶ of C} {b : of X ⟶ of B}
    (a : CommaMap K ℓ (𝟙 B) c b) :
    Arrow.mk (a.hom ◁ δ) =
      Arrow.mk (leftFactor t c b (commaPastedCell K ℓ (𝟙 B) c b a ≫ (ρ_ b).hom)) := by
  have h : Arrow.mk δ = Arrow.mk (y.hom ◁ commaCell K g f) :=
    (congrArg Arrow.mk hy).symm.trans (arrow_mk_commaPastedCell K f g y)
  calc
    _ = Arrow.mk ((a.hom ≫ y.hom) ◁ commaCell K g f) :=
      Functor.congr_obj (arrowPasting_factorization (of X) y.hom (commaCell K g f) h) a.hom
    _ = Arrow.mk (commaPastedCell K g f c b (leftLiftingCommaMapComp K f g ℓ a y)) :=
      (arrow_mk_commaPastedCell K f g (leftLiftingCommaMapComp K f g ℓ a y)).symm
    _ = _ := congrArg Arrow.mk (leftLiftingCommaMapComp_pastedCell_of_realization K f g ℓ η a y hy)

include hy in
/-- If a realization of the left dual of (3.5.4) is the forward arrow of a slice
equivalence, left factorization bijects the 2-cells at every pair of test legs. -/
theorem leftFactor_bijective_of_leftLiftingCommaSliceEquivalence_of_realization
    (he : ∃ e : Bicategory.Equivalence (of (leftRepresentation K ℓ)) (of (commaSlice K g f)),
      e.hom = ofHom (leftLiftingCommaSliceHomOfRealization K f g ℓ y))
    (c : of X ⟶ of C) (b : of X ⟶ of B) : Function.Bijective (leftFactor t c b) := by
  obtain ⟨e, he⟩ := he
  have hδ : IsWeakCommaCone (f := g) (g := f) δ := by
    apply isWeakCommaCone_of_sliceEquivalence K f g ℓ η
      (commaProjection K ℓ (𝟙 B)) (isofibration_commaProjection K ℓ (𝟙 B))
      (commaProjection_eq_prod_lift K ℓ (𝟙 B)) e
    rw [he]
    exact (congrArg Arrow.mk hy).symm.trans (arrow_mk_commaPastedCell K f g y)
  have paste (a : CommaMap K ℓ (𝟙 B) c b) := arrow_mk_paste_eq_leftFactor K f g ℓ η y hy a
  constructor
  · intro γ γ' hγ
    obtain ⟨a, ha⟩ := exists_commaPastedCell_comp_rightUnitor K ℓ c b γ
    obtain ⟨a', ha'⟩ := exists_commaPastedCell_comp_rightUnitor K ℓ c b γ'
    have h : Arrow.mk (a.hom ◁ δ) = Arrow.mk (a'.hom ◁ δ) := by
      rw [paste, paste, ha, ha', hγ]
    have hfib := fiberedIso_of_arrow_mk_pasting_eq K f g ℓ η hδ h
    have hcell := (commaFiberedIso_iff_commaPastedCell_eq K ℓ (𝟙 B) c b).mp hfib
    rw [← ha, ← ha', hcell]
  · intro χ
    obtain ⟨a, ha₀, ha₁, ha⟩ := hδ.oneCellInduction c b χ
    let m : CommaMap K ℓ (𝟙 B) c b := ⟨a, ha₀, ha₁⟩
    exact ⟨commaPastedCell K ℓ (𝟙 B) c b m ≫ (ρ_ b).hom,
      (Arrow.mk_inj _ _).mp ((paste m).symm.trans ha)⟩

/-- The chosen comma comparison gives the left factorization bijection when it is
the forward arrow of a slice equivalence. -/
theorem leftFactor_bijective_of_leftLiftingCommaSliceEquivalence
    (he : ∃ e : Bicategory.Equivalence (of (leftRepresentation K ℓ)) (of (commaSlice K g f)),
      e.hom = ofHom (leftLiftingCommaSliceHom K f g ℓ η))
    (c : of X ⟶ of C) (b : of X ⟶ of B) : Function.Bijective (leftFactor t c b) :=
  leftFactor_bijective_of_leftLiftingCommaSliceEquivalence_of_realization K f g ℓ η
    (leftLiftingCommaMap K f g ℓ η) (leftLiftingCommaMap_pastedCell K f g ℓ η) he c b

include hy in
/-- The left dual of Theorem 3.5.3 for any realization of the comparison. Absolute left
lifting is equivalent to having that realization as the forward arrow of an equivalence
over the ordered product `B × C`. -/
theorem leftLifting_isAbsKan_iff_commaSliceEquivalence_of_realization :
    Nonempty (LeftLift.IsAbsKan t) ↔
      ∃ e : Bicategory.Equivalence (of (leftRepresentation K ℓ)) (of (commaSlice K g f)),
        e.hom = ofHom (leftLiftingCommaSliceHomOfRealization K f g ℓ y) := by
  refine ⟨fun h ↦ leftLiftingCommaSliceEquivalence_of_realization K f g ℓ η h y hy, ?_⟩
  intro he
  apply (isAbsKan_iff_bijective_leftFactor t).2
  intro X c b
  exact leftFactor_bijective_of_leftLiftingCommaSliceEquivalence_of_realization K f g ℓ η y hy he c b

/-- The left dual of Theorem 3.5.3 for the chosen comparison. -/
theorem leftLifting_isAbsKan_iff_commaSliceEquivalence :
    Nonempty (LeftLift.IsAbsKan t) ↔
      ∃ e : Bicategory.Equivalence (of (leftRepresentation K ℓ)) (of (commaSlice K g f)),
        e.hom = ofHom (leftLiftingCommaSliceHom K f g ℓ η) :=
  leftLifting_isAbsKan_iff_commaSliceEquivalence_of_realization K f g ℓ η
    (leftLiftingCommaMap K f g ℓ η) (leftLiftingCommaMap_pastedCell K f g ℓ η)

end LeanFormalizations.InfinityCosmos
