module

public import LeanFormalizations.Quasicategories.ExInfinity
public import LeanFormalizations.Quasicategories.KanQuillenCriterion
import LeanFormalizations.Quasicategories.SubdivisionAnodyne
import LeanFormalizations.Quasicategories.SubdivisionHorn

/-! Finite extension iterates preserve both Kan and trivial fibrations
(Cisinski 3.1.22). The actual sequence, its colimit and its anodyne unit
are the existing ExInfinity and KanQuillenCriterion constructions. -/

public section

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra SSet
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.Quasicategories

/-- Each finite extension iterate preserves Kan fibrations. -/
theorem exIterate_preserves_fibration (n : ℕ) {X Y : SSet.{u}} (p : X ⟶ Y)
    [Fibration p] : Fibration ((exIterate n).map p) := by
  induction n with
  | zero => exact inferInstanceAs (Fibration p)
  | succ n ih =>
    let : Fibration ((exIterate n).map p) := ih
    exact fibration_ex_map ((exIterate n).map p)

/-- Each finite extension iterate preserves trivial Kan fibrations. -/
theorem exIterate_preserves_trivial_fibration (n : ℕ) {X Y : SSet.{u}} (p : X ⟶ Y)
    (hp : (monomorphisms SSet.{u}).rlp p) :
    (monomorphisms SSet.{u}).rlp ((exIterate n).map p) := by
  induction n with
  | zero => exact hp
  | succ n ih =>
    change (monomorphisms SSet.{u}).rlp (SSet.ex.map ((exIterate n).map p))
    rw [SSet.rlp_monomorphisms]
    intro A B j hj
    obtain ⟨m⟩ := hj
    apply (SSet.sdExAdjunction.hasLiftingProperty_iff _ ((exIterate n).map p)).mp
    have hm : Mono (SSet.sd.map (SSet.boundary.{u} m).ι) :=
      mono_of_mono_fac (sdBoundaryIso_hom_ι.{u} m).symm
    exact ih _ ((MorphismProperty.monomorphisms.iff _).mpr hm)

end LeanFormalizations.Quasicategories
