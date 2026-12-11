module

public import LeanFormalizations.Quasicategories.RelativeOvercategoryPushouts
public import LeanFormalizations.Quasicategories.OvercategoryRelativeRightFibration

import LeanFormalizations.Quasicategories.RelativeSliceOpposite
import LeanFormalizations.Quasicategories.OvercategoryRelativeAnodyne
import LeanFormalizations.Quasicategories.RightFibrationBaseChangeReflection

/-!
# Lifting along relative overcategory restrictions over a fixed parameter

The normalized restriction between relative overcategories with a fixed
parameter is a base change of the relative overcategory comparison.
Its map into the comparison target is itself a base change of the
parameter map. This identifies both squares used when transporting
trivial Kan lifting along a vertex-surjective parameter.

[HTT Proposition 2.4.1.7 proof](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec4-cartfib.tex#L114-L132)
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open scoped Simplicial

namespace LeanFormalizations.Quasicategories

universe u

variable {K L X Y U : SSet.{u}}

/-- Restriction between the actual relative overcategories formed with the
same parameter. The second projection keeps that parameter fixed. -/
noncomputable abbrev relativeOvercategoryRestrictionWithParameter
    (k : K ⟶ L) (s : L ⟶ X) (q : X ⟶ Y)
    (t : U ⟶ leftJoinExtensions (s ≫ q)) :=
  pullbackMapOverCommonParameter (s := t) (leftJoinExtensionsRestrictTo k rfl)
    (leftJoinExtensionsRestrictTo k (Category.assoc k s q).symm)
    (leftJoinExtensionsRestrictTo_postcomp k rfl q) rfl

private theorem normalizedRestriction_assocIso
    (k : K ⟶ L) (s : L ⟶ X) (q : X ⟶ Y) :
    leftJoinExtensionsRestrictTo k (Category.assoc k s q).symm ≫
        (leftJoinExtensionsAssocIso k s q).hom =
      leftJoinExtensionsRestrict k (s ≫ q) := by
  simp [leftJoinExtensionsRestrictTo, leftJoinExtensionsAssocIso_hom_eqToHom]

private theorem normalizedParameterPullback (k : K ⟶ L) (s : L ⟶ X) (q : X ⟶ Y)
    (t : U ⟶ leftJoinExtensions (s ≫ q)) :
    let α := leftJoinExtensionsPostcomp (k ≫ s) q
    let a := leftJoinExtensionsRestrictTo k (Category.assoc k s q).symm
    IsPullback (pullback.fst α (t ≫ a)) (pullback.snd α (t ≫ a))
      (α ≫ (leftJoinExtensionsAssocIso k s q).hom) (t ≫ leftJoinExtensionsRestrict k (s ≫ q)) := by
  dsimp only
  refine (IsPullback.of_hasPullback _ _).of_iso
    (Iso.refl _) (Iso.refl _) (Iso.refl _) (leftJoinExtensionsAssocIso k s q)
    (by simp) (by simp) (by simp) ?_
  simp only [Iso.refl_hom, Category.id_comp, Category.assoc, normalizedRestriction_assocIso]

/-- The normalized parameter pullback maps to the actual relative comparison
target by forwarding its parameter into the base overcategory. -/
noncomputable def relativeOvercategoryParameterMap
    (k : K ⟶ L) (s : L ⟶ X) (q : X ⟶ Y)
    (t : U ⟶ leftJoinExtensions (s ≫ q)) :=
  let h := normalizedParameterPullback k s q t
  pullback.lift _ (_ ≫ t) (h.w.trans (Category.assoc _ _ _).symm)

@[reassoc]
theorem relativeOvercategoryParameterMap_fst
    (k : K ⟶ L) (s : L ⟶ X) (q : X ⟶ Y) (t : U ⟶ leftJoinExtensions (s ≫ q)) :
    relativeOvercategoryParameterMap k s q t ≫ pullback.fst _ _ =
      pullback.fst (leftJoinExtensionsPostcomp (k ≫ s) q)
        (t ≫ leftJoinExtensionsRestrictTo k (Category.assoc k s q).symm) :=
  pullback.lift_fst _ _ _

@[reassoc]
theorem relativeOvercategoryParameterMap_snd
    (k : K ⟶ L) (s : L ⟶ X) (q : X ⟶ Y) (t : U ⟶ leftJoinExtensions (s ≫ q)) :
    relativeOvercategoryParameterMap k s q t ≫ pullback.snd _ _ =
      pullback.snd (leftJoinExtensionsPostcomp (k ≫ s) q)
        (t ≫ leftJoinExtensionsRestrictTo k (Category.assoc k s q).symm) ≫ t :=
  pullback.lift_snd _ _ _

/-- The map to the relative comparison target is a base change of the
given map from the fixed parameter. -/
theorem isPullback_relativeOvercategoryParameterMap
    (k : K ⟶ L) (s : L ⟶ X) (q : X ⟶ Y) (t : U ⟶ leftJoinExtensions (s ≫ q)) :
    IsPullback (relativeOvercategoryParameterMap k s q t)
      (pullback.snd _ _) (pullback.snd _ _) t :=
  isPullback_relativeComparison_parameter _ _ t (normalizedParameterPullback k s q t)

set_option backward.isDefEq.respectTransparency false in
/-- The same restriction map used in the fixed-parameter gluing square is
a base change of the actual relative overcategory comparison. -/
theorem isPullback_relativeOvercategoryRestrictionWithParameter
    (k : K ⟶ L) (s : L ⟶ X) (q : X ⟶ Y) (t : U ⟶ leftJoinExtensions (s ≫ q)) :
    IsPullback (pullback.fst _ t) (relativeOvercategoryRestrictionWithParameter k s q t)
      (leftJoinExtensionsRelativeComparison k s q) (relativeOvercategoryParameterMap k s q t) := by
  let β := leftJoinExtensionsPostcomp s q
  let hA := normalizedParameterPullback k s q t
  let hB := IsPullback.of_hasPullback β t
  let j := hA.lift (pullback.fst β t ≫ leftJoinExtensionsRestrict k s) (pullback.snd β t)
    (by
      rw [Category.assoc, leftJoinExtensionsRestrict_postcomp k s q]
      exact (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ leftJoinExtensionsRestrict k (s ≫ q)) hB.w).trans (Category.assoc _ _ _)))
  have hj : j = relativeOvercategoryRestrictionWithParameter k s q t := by
    apply pullback.hom_ext
    · rw [hA.lift_fst, pullbackMapOverCommonParameter_fst]
      simp [leftJoinExtensionsRestrictTo, β]
    · rw [hA.lift_snd, pullbackMapOverCommonParameter_snd]
  rw [← hj]
  exact isPullback_relativeComparison_baseChange _ β _ _ t
    (leftJoinExtensionsRestrict_postcomp k s q) hA hB

/-- The first projection of a simplicial pullback is surjective on vertices
when the opposite leg is surjective on vertices. -/
private theorem surjective_vertices_of_isPullback {A B P Z : SSet.{u}}
    {a : P ⟶ A} {b : P ⟶ B} {f : A ⟶ Z} {g : B ⟶ Z}
    (pb : IsPullback a b f g) (hg : Function.Surjective (g.app (op ⦋0⦌))) :
    Function.Surjective (a.app (op ⦋0⦌)) := by
  intro x
  obtain ⟨y, hy⟩ := hg (f.app (op ⦋0⦌) x)
  let xv : (Δ[0] : SSet.{u}) ⟶ A := SSet.yonedaEquiv.symm x
  let yv : (Δ[0] : SSet.{u}) ⟶ B := SSet.yonedaEquiv.symm y
  have w : xv ≫ f = yv ≫ g := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
    simpa only [xv, yv, Equiv.apply_symm_apply] using hy.symm
  refine ⟨SSet.yonedaEquiv (pb.lift xv yv w), ?_⟩
  rw [← SSet.yonedaEquiv_comp, pb.lift_fst]
  exact Equiv.apply_symm_apply _ _

/-- Restriction along a monomorphism over a fixed parameter is a right
fibration when the ambient map is an inner fibration. -/
theorem rightFibrations_relativeOvercategoryRestrictionWithParameter
    (k : K ⟶ L) [Mono k] (s : L ⟶ X) (q : X ⟶ Y) [SSet.InnerFibration q]
    (t : U ⟶ leftJoinExtensions (s ≫ q)) :
    rightFibrations (relativeOvercategoryRestrictionWithParameter k s q t) :=
  rightFibrations.of_isPullback (isPullback_relativeOvercategoryRestrictionWithParameter k s q t)
    (rightFibrations_leftJoinExtensionsRelativeComparison k s q)

/-- A left-anodyne diagram restriction over a fixed parameter has
all-monomorphism lifting over an inner fibration. -/
theorem rlp_monomorphisms_relativeOvercategoryRestrictionWithParameter_of_leftAnodyne
    (k : K ⟶ L) (hk : leftAnodyneExtensions k) (s : L ⟶ X) (q : X ⟶ Y)
    [SSet.InnerFibration q] (t : U ⟶ leftJoinExtensions (s ≫ q)) :
    (monomorphisms SSet.{u}).rlp (relativeOvercategoryRestrictionWithParameter k s q t) :=
  (monomorphisms SSet.{u}).rlp.of_isPullback
    (isPullback_relativeOvercategoryRestrictionWithParameter k s q t)
    (rlp_monomorphisms_leftJoinExtensionsRelativeComparison_of_leftAnodyne k hk s q)

/-- For monomorphic diagram restriction over an inner fibration, a
vertex-surjective parameter preserves and reflects all-monomorphism lifting. -/
theorem rlp_monomorphisms_relativeOvercategoryRestrictionWithParameter_iff
    (k : K ⟶ L) [Mono k] (s : L ⟶ X) (q : X ⟶ Y) [SSet.InnerFibration q]
    (t : U ⟶ leftJoinExtensions (s ≫ q)) (ht : Function.Surjective (t.app (op ⦋0⦌))) :
    (monomorphisms SSet.{u}).rlp (relativeOvercategoryRestrictionWithParameter k s q t) ↔
      (monomorphisms SSet.{u}).rlp (leftJoinExtensionsRelativeComparison k s q) := by
  have pb := isPullback_relativeOvercategoryRestrictionWithParameter k s q t
  have hMap := surjective_vertices_of_isPullback (isPullback_relativeOvercategoryParameterMap k s q t) ht
  exact ⟨rlp_monomorphisms_of_rightFibrations_of_surjective_vertex_base_change pb
    (rightFibrations_leftJoinExtensionsRelativeComparison k s q) hMap,
    (monomorphisms SSet.{u}).rlp.of_isPullback pb⟩

end LeanFormalizations.Quasicategories
