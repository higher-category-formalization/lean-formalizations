module

public import LeanFormalizations.Quasicategories.SubdivisionAnodyne
public import LeanFormalizations.Quasicategories.SubdivisionHorn
public import LeanFormalizations.Quasicategories.BoundaryFactorization

/-!
# Subdivision preserves monomorphisms

Cisinski, *Higher Categories and Homotopical Algebra*, Proposition 3.1.18.
The boundary factorization and the actual subdivision of each boundary
identify the left lifting property preserved by subdivision.
The anodyne clause is already supplied by `anodyneExtensions_sd_map`.
-/

public section

open CategoryTheory MorphismProperty
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.Quasicategories

/-- Subdivision preserves every monomorphism of simplicial sets. -/
theorem mono_sd_map {X Y : SSet.{u}} (f : X ⟶ Y) [Mono f] :
    Mono (SSet.sd.map f) := by
  apply (MorphismProperty.monomorphisms.iff (SSet.sd.map f)).mp
  rw [← SSet.boundary_rlp_llp_eq_monomorphisms]
  intro A B p hp
  have hp' : (monomorphisms SSet.{u}).rlp p := by
    rwa [SSet.rlp_monomorphisms]
  apply (SSet.sdExAdjunction.hasLiftingProperty_iff f p).mpr
  have h : (monomorphisms SSet.{u}).rlp (SSet.ex.map p) := by
    rw [SSet.rlp_monomorphisms]
    intro A' B' j hj
    obtain ⟨n⟩ := hj
    apply (SSet.sdExAdjunction.hasLiftingProperty_iff _ p).mp
    have hm : Mono (SSet.sd.map (SSet.boundary.{u} n).ι) :=
      mono_of_mono_fac (sdBoundaryIso_hom_ι.{u} n).symm
    exact hp' _ ((MorphismProperty.monomorphisms.iff _).mpr hm)
  exact h f (MorphismProperty.monomorphisms.infer_property f)

end LeanFormalizations.Quasicategories
