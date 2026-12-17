module

public import LeanFormalizations.Quasicategories.KappaRightExact
public import LeanFormalizations.Quasicategories.RightConeAnodyne

import LeanFormalizations.Quasicategories.FilteredCategoricalEquivalence

/-!
# The point-overcategory test for κ-right exactness

To prove the converse of [HTT Proposition 5.3.2.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=408),
first choose a cone in the κ-filtered total space of a right fibration. The
point-overcategory hypothesis gives a cone in the corresponding pullback of
the target slice. Lift its slice component from the original diagram, then
project it back to the total space. This proves the same test directly on
strict cones in the model of `IsKappaRightExact`.
-/

@[expose] public section

open CategoryTheory Limits MorphismProperty Opposite
open scoped CategoryTheory.Prod Simplicial

universe u v

namespace LeanFormalizations.Quasicategories

open SSet

/-- The point-overcategory test implies `κ`-right exactness
(HTT Proposition 5.3.2.5, (2) implies (1)). -/
theorem isKappaRightExact_of_pointOvercategoryPullback
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {κ : Cardinal.{v}}
    (hκ : κ.IsRegular) (f : C ⟶ D)
    (hPoint : ∀ y : D _⦋0⦌, IsKappaFiltered
      (pullback f (leftJoinExtensionsProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ D))) κ) :
    IsKappaRightExact f κ where
  sourceQuasicategory := inferInstance
  targetQuasicategory := inferInstance
  isRegular := hκ
  baseChange p hp hE := by
    let : InnerFibration (pullback.fst f p) :=
      ⟨rightFibrations_le_innerFibrations _ (rightFibrations.pullback_fst f p hp)⟩
    refine ⟨quasicategory_of_innerFibration (pullback.fst f p), hκ, ?_⟩
    intro K hK a
    let P := (Δ[0] : SSet.{u})
    let i := simplicialJoinInl K P
    obtain ⟨e, he⟩ := hE.extend hK (a ≫ pullback.snd f p)
    let x : P ⟶ _ := simplicialJoinInr K P ≫ e
    let y := yonedaEquiv (x ≫ p)
    have hy : (SSet.const y : P ⟶ D) = x ≫ p := by
      rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
    have hSlice : IsKappaFiltered (pullback f (leftJoinExtensionsProjection (x ≫ p))) κ :=
      hy ▸ hPoint y
    let aSlice : K ⟶ leftJoinExtensions x :=
      (simplicialJoinUnderRightAdjunction P).homEquiv K (Under.mk x) (Under.homMk e rfl)
    have haSlice : aSlice ≫ leftJoinExtensionsProjection x = a ≫ pullback.snd f p := by
      exact (simplicialJoinUnderRight_homEquiv_projection (p := Under.mk x)
        (Under.homMk e rfl)).trans he
    let q := leftJoinExtensionsProjection (x ≫ p)
    let m := leftJoinExtensionsPostcomp x p
    have hm : m ≫ q = leftJoinExtensionsProjection x ≫ p :=
      leftJoinExtensionsPostcomp_projection x p
    let b : K ⟶ pullback f q := pullback.lift (a ≫ pullback.fst f p) (aSlice ≫ m) (by
      calc
        (a ≫ pullback.fst f p) ≫ f = (a ≫ pullback.snd f p) ≫ p := by
          rw [Category.assoc, Category.assoc, pullback.condition]
        _ = (aSlice ≫ leftJoinExtensionsProjection x) ≫ p := by rw [haSlice]
        _ = (aSlice ≫ m) ≫ q := by rw [Category.assoc, Category.assoc, hm])
    obtain ⟨d, hd⟩ := hSlice.extend hK b
    have sq : CommSq aSlice i m (d ≫ pullback.snd f q) := ⟨by
      rw [← Category.assoc, show i ≫ d = b from hd, pullback.lift_snd]⟩
    let : Mono i := mono_rightConeInclusion K
    obtain ⟨lift⟩ :=
      ((rlp_monomorphisms_leftJoinExtensionsPostcomp_point_of_rightFibrations hp x) i
        (show (monomorphisms SSet.{u}) i from inferInstance)).sq_hasLift sq |>.exists_lift
    let g : simplicialJoin K P ⟶ pullback f p :=
      pullback.lift (d ≫ pullback.fst f q) (lift.l ≫ leftJoinExtensionsProjection x) (by
        calc
          (d ≫ pullback.fst f q) ≫ f = (d ≫ pullback.snd f q) ≫ q := by
            simp only [Category.assoc, pullback.condition (f := f) (g := q)]
          _ = (lift.l ≫ m) ≫ q := by rw [lift.fac_right]
          _ = (lift.l ≫ leftJoinExtensionsProjection x) ≫ p := by
            simp only [Category.assoc, hm])
    refine ⟨g, pullback.hom_ext ?_ ?_⟩
    · rw [Category.assoc, show g ≫ pullback.fst f p = d ≫ pullback.fst f q from
        pullback.lift_fst _ _ _, ← Category.assoc, show i ≫ d = b from hd, pullback.lift_fst]
    · rw [Category.assoc, show g ≫ pullback.snd f p = lift.l ≫ leftJoinExtensionsProjection x from
        pullback.lift_snd _ _ _, ← Category.assoc, lift.fac_left, haSlice]

/-- The two equivalent tests of HTT Proposition 5.3.2.5. -/
theorem isKappaRightExact_iff_pointOvercategoryPullback
    {C D : SSet.{u}} [C.Quasicategory] [D.Quasicategory] {κ : Cardinal.{v}}
    (hκ : κ.IsRegular) (f : C ⟶ D) :
    IsKappaRightExact f κ ↔ ∀ y : D _⦋0⦌, IsKappaFiltered
      (pullback f (leftJoinExtensionsProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ D))) κ :=
  ⟨IsKappaRightExact.pointOvercategoryPullback, isKappaRightExact_of_pointOvercategoryPullback hκ f⟩

end LeanFormalizations.Quasicategories
