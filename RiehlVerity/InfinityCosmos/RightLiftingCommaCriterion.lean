module

public import RiehlVerity.InfinityCosmos.RightLiftingCommaEquivalence

import RiehlVerity.InfinityCosmos.CommaFiberedTransport
import RiehlVerity.InfinityCosmos.ArrowPastingFactorization

/-!
# The comma criterion for absolute right liftings

Emily Riehl and Dominic Verity, [*Elements of ∞-Category Theory* (2022),
Theorem 3.5.3, pp. 83–85](https://math.jhu.edu/~eriehl/elements.pdf#page=97), especially the
[converse on pp. 84–85](https://math.jhu.edu/~eriehl/elements.pdf#page=98).
The specified equivalence over the ordered product transports the weak comma property to
the pasted cone (Proposition 3.4.11). The original and pasted cones classify the same
maps up to isomorphism preserving both projections (Proposition 3.4.7). The comparison
of their actions is the actual right factorization with the given lifting cell.

We use Mathlib's
[right lifts](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Extension.lean#L342-L399)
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
[their isomorphisms](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/EqToHom.lean#L209-L239)
and [objectwise equality for equal functors](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/EqToHom.lean#L275-L279)
by Reid Barton and Kim Morrison (copyright (c) 2018 Reid Barton),
[isomorphism identities](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Iso.lean#L86-L119)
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
variable (K : InfinityCosmos D) (f : B ⟶ A) (g : C ⟶ A) (r : C ⟶ B)
variable (ρ : ofHom r ≫ ofHom f ⟶ ofHom g)

local notation "S" => comma K (𝟙 B) r
local notation "p₀" => ofHom (commaP0 K (𝟙 B) r)
local notation "p₁" => ofHom (commaP1 K (𝟙 B) r)
local notation "δ" => rightLiftingCommaCell K f g r ρ
local notation "t" => RightLift.mk (ofHom r) ρ

private theorem arrow_mk_commaPastedCell {b : of X ⟶ of B} {c : of X ⟶ of C}
    (a : CommaMap K f g b c) :
    Arrow.mk (commaPastedCell K f g b c a) = Arrow.mk (a.hom ◁ commaCell K f g) := by
  rw [commaPastedCell, Arrow.arrow_mk_eqToHom_comp]
  exact Arrow.arrow_mk_comp_eqToHom (a.hom ◁ commaCell K f g) _

private theorem isWeakCommaCone_of_sliceEquivalence :
    let : HasBinaryProducts D := SimplicialBinaryProduct.hasBinaryProducts K
    ∀ (p : S ⟶ C ⨯ B) (hp : K.isofibrations p)
      (_h : p = prod.lift (commaP1 K (𝟙 B) r) (commaP0 K (𝟙 B) r))
      (e : Bicategory.Equivalence (of (Slice.mk p hp)) (of (commaSlice K f g))),
      Arrow.mk δ = Arrow.mk (ofHom e.hom.left ◁ commaCell K f g) →
        IsWeakCommaCone (f := f) (g := g) δ := by
  let : HasBinaryProducts D := SimplicialBinaryProduct.hasBinaryProducts K
  dsimp only
  intro p hp h e he
  subst p
  exact commaFiberedTransport_isWeakCommaCone K hp e δ he

private theorem fiberedIso_of_arrow_mk_pasting_eq {b : of X ⟶ of B} {c : of X ⟶ of C}
    {a a' : CommaMap K (𝟙 B) r b c} (hδ : IsWeakCommaCone (f := f) (g := g) δ)
    (h : Arrow.mk (a.hom ◁ δ) = Arrow.mk (a'.hom ◁ δ)) :
    CommaFiberedIso K (𝟙 B) r b c a a' := by
  have leg {U V : D} (p : of S ⟶ of U) (k : of U ⟶ of V)
      (hp : a.hom ≫ p = a'.hom ≫ p) (hk : a.hom ≫ p ≫ k = a'.hom ≫ p ≫ k) :
      (α_ a.hom p k).inv ≫ (eqToHom hp ▷ k) ≫ (α_ a'.hom p k).hom = eqToHom hk := by
    simp only [Bicategory.Strict.associator_eqToIso, eqToIso.inv, eqToIso.hom,
      Bicategory.eqToHom_whiskerRight, eqToHom_trans]
  -- Equal pastings give the square for the transported identities on the two legs.
  obtain ⟨τ, hτ₀, hτ₁⟩ := hδ.twoCellInduction
    (eqToHom (a.fac₀.trans a'.fac₀.symm)) (eqToHom (a.fac₁.trans a'.fac₁.symm)) (by
      erw [leg p₀ (ofHom f) _ (congrArg Arrow.left h),
        leg p₁ (ofHom g) _ (congrArg Arrow.right h)]
      exact square_of_arrow_mk_eq h (congrArg Arrow.left h) (congrArg Arrow.right h))
  have : IsIso τ := hδ.twoCellConservativity τ
    (by rw [hτ₀]; infer_instance) (by rw [hτ₁]; infer_instance)
  exact ⟨asIso τ, hτ₀, hτ₁⟩

variable (y : CommaMap K f g (ofHom (commaP0 K (𝟙 B) r)) (ofHom (commaP1 K (𝟙 B) r)))
variable (hy : commaPastedCell K f g (ofHom (commaP0 K (𝟙 B) r))
  (ofHom (commaP1 K (𝟙 B) r)) y = rightLiftingCommaCell K f g r ρ)

include hy in
private theorem arrow_mk_paste_eq_rightFactor {b : of X ⟶ of B} {c : of X ⟶ of C}
    (a : CommaMap K (𝟙 B) r b c) :
    Arrow.mk (a.hom ◁ δ) =
      Arrow.mk (rightFactor t c b ((ρ_ b).inv ≫ commaPastedCell K (𝟙 B) r b c a)) := by
  have h : Arrow.mk δ = Arrow.mk (y.hom ◁ commaCell K f g) :=
    (congrArg Arrow.mk hy).symm.trans (arrow_mk_commaPastedCell K f g y)
  calc
    _ = Arrow.mk ((a.hom ≫ y.hom) ◁ commaCell K f g) :=
      Functor.congr_obj (arrowPasting_factorization (of X) y.hom (commaCell K f g) h) a.hom
    _ = Arrow.mk (commaPastedCell K f g b c (rightLiftingCommaMapComp K f g r a y)) :=
      (arrow_mk_commaPastedCell K f g (rightLiftingCommaMapComp K f g r a y)).symm
    _ = _ := by
      have hComp := rightLiftingCommaMapComp_pastedCell_of_realization K f g r ρ a y hy
      exact congrArg Arrow.mk hComp

include hy in
/-- If a realization of (3.5.4) is the forward arrow of a slice equivalence, pasting with
the given lifting cell bijects the 2-cells at every pair of test legs. -/
theorem rightFactor_bijective_of_rightLiftingCommaSliceEquivalence_of_realization
    (he : ∃ e : Bicategory.Equivalence (of (rightRepresentation K r)) (of (commaSlice K f g)),
      e.hom = ofHom (rightLiftingCommaSliceHomOfRealization K f g r y))
    (b : of X ⟶ of B) (c : of X ⟶ of C) : Function.Bijective (rightFactor t c b) := by
  obtain ⟨e, he⟩ := he
  have hδ : IsWeakCommaCone (f := f) (g := g) δ := by
    apply isWeakCommaCone_of_sliceEquivalence K f g r ρ
      (commaProjection K (𝟙 B) r) (isofibration_commaProjection K (𝟙 B) r)
      (commaProjection_eq_prod_lift K (𝟙 B) r) e
    rw [he]
    exact (congrArg Arrow.mk hy).symm.trans (arrow_mk_commaPastedCell K f g y)
  have realize (γ : b ⟶ c ≫ ofHom r) :
      ∃ a : CommaMap K (𝟙 B) r b c, (ρ_ b).inv ≫ commaPastedCell K (𝟙 B) r b c a = γ := by
    let β : b ≫ ofHom (𝟙 B) ⟶ c ≫ ofHom r := (ρ_ b).hom ≫ γ
    let a := ((commaClassification K (𝟙 B) r b c).symm β).out
    have ha : commaPastedCell K (𝟙 B) r b c a = β := by
      dsimp only [a]
      rw [← commaClassification_mk, Quotient.out_eq, Equiv.apply_symm_apply]
    refine ⟨a, ?_⟩
    rw [ha]
    change (ρ_ b).inv ≫ (ρ_ b).hom ≫ γ = γ
    exact Iso.inv_hom_id_assoc _ _
  have paste (a : CommaMap K (𝟙 B) r b c) := arrow_mk_paste_eq_rightFactor K f g r ρ y hy a
  constructor
  · intro γ γ' hγ
    obtain ⟨a, ha⟩ := realize γ
    obtain ⟨a', ha'⟩ := realize γ'
    have h : Arrow.mk (a.hom ◁ δ) = Arrow.mk (a'.hom ◁ δ) := by
      rw [paste, paste, ha, ha', hγ]
    have hfib := fiberedIso_of_arrow_mk_pasting_eq K f g r ρ hδ h
    have hcell := (commaFiberedIso_iff_commaPastedCell_eq K (𝟙 B) r b c).mp hfib
    rw [← ha, ← ha', hcell]
  · intro χ
    obtain ⟨a, ha₀, ha₁, ha⟩ := hδ.oneCellInduction b c χ
    let m : CommaMap K (𝟙 B) r b c := ⟨a, ha₀, ha₁⟩
    exact ⟨(ρ_ b).inv ≫ commaPastedCell K (𝟙 B) r b c m,
      (Arrow.mk_inj _ _).mp ((paste m).symm.trans ha)⟩

/-- The chosen comma comparison gives the right factorization bijection when it is the
forward arrow of a slice equivalence. -/
theorem rightFactor_bijective_of_rightLiftingCommaSliceEquivalence
    (he : ∃ e : Bicategory.Equivalence (of (rightRepresentation K r)) (of (commaSlice K f g)),
      e.hom = ofHom (rightLiftingCommaSliceHom K f g r ρ))
    (b : of X ⟶ of B) (c : of X ⟶ of C) : Function.Bijective (rightFactor t c b) :=
  rightFactor_bijective_of_rightLiftingCommaSliceEquivalence_of_realization K f g r ρ
    (rightLiftingCommaMap K f g r ρ) (rightLiftingCommaMap_pastedCell K f g r ρ) he b c

include hy in
/-- Theorem 3.5.3 for any realization of (3.5.4). Absolute right lifting is equivalent to
having that realization as the forward arrow of an equivalence over the ordered product. -/
theorem rightLifting_isAbsKan_iff_commaSliceEquivalence_of_realization :
    Nonempty (RightLift.IsAbsKan t) ↔
      ∃ e : Bicategory.Equivalence (of (rightRepresentation K r)) (of (commaSlice K f g)),
        e.hom = ofHom (rightLiftingCommaSliceHomOfRealization K f g r y) := by
  refine ⟨fun h ↦ rightLiftingCommaSliceEquivalence_of_realization K f g r ρ h y hy, ?_⟩
  intro he
  apply (isAbsKan_iff_bijective_rightFactor t).2
  intro X c b
  exact rightFactor_bijective_of_rightLiftingCommaSliceEquivalence_of_realization K f g r ρ y hy he b c

/-- Theorem 3.5.3 for the chosen comparison (3.5.4). -/
theorem rightLifting_isAbsKan_iff_commaSliceEquivalence :
    Nonempty (RightLift.IsAbsKan t) ↔
      ∃ e : Bicategory.Equivalence (of (rightRepresentation K r)) (of (commaSlice K f g)),
        e.hom = ofHom (rightLiftingCommaSliceHom K f g r ρ) :=
  rightLifting_isAbsKan_iff_commaSliceEquivalence_of_realization K f g r ρ
    (rightLiftingCommaMap K f g r ρ) (rightLiftingCommaMap_pastedCell K f g r ρ)

end LeanFormalizations.InfinityCosmos
