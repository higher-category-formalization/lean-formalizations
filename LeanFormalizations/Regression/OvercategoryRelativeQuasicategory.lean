module

import LeanFormalizations
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

open CategoryTheory Limits
open scoped Simplicial

namespace LeanFormalizations.Quasicategories

private theorem intervalQuasicategory : (Δ[1] : SSet.{0}).Quasicategory := by
  let e := SSet.stdSimplex.isoNerve.{0} 1
  constructor
  intro d j f h0 hd
  obtain ⟨g, hg⟩ := SSet.Quasicategory.hornFilling h0 hd (f ≫ e.hom)
  exact ⟨g ≫ e.inv, by rw [← Category.assoc, ← hg]; simp⟩

private abbrev lastVertex : (Δ[0] : SSet.{0}) ⟶ Δ[1] :=
  SSet.stdSimplex.δ (0 : Fin 2)

private abbrev intervalIdentity : (Δ[1] : SSet.{0}) ⟶ Δ[1] := 𝟙 _

-- Restrict the walking arrow to its last vertex, over the identity of the
-- (non-Kan) interval. Check the literal pullback and both comparison legs.
example :
    SSet.Quasicategory (leftJoinExtensions intervalIdentity) ∧
      SSet.Quasicategory (pullback
        (leftJoinExtensionsPostcomp (lastVertex ≫ intervalIdentity) intervalIdentity ≫
          (leftJoinExtensionsAssocIso lastVertex intervalIdentity intervalIdentity).hom)
        (leftJoinExtensionsRestrict lastVertex (intervalIdentity ≫ intervalIdentity))) ∧
      rightFibrations (leftJoinExtensionsRelativeComparison lastVertex intervalIdentity intervalIdentity) ∧
      leftJoinExtensionsRelativeComparison lastVertex intervalIdentity intervalIdentity ≫ pullback.fst _ _ =
        leftJoinExtensionsRestrict lastVertex intervalIdentity ∧
      leftJoinExtensionsRelativeComparison lastVertex intervalIdentity intervalIdentity ≫ pullback.snd _ _ =
        leftJoinExtensionsPostcomp intervalIdentity intervalIdentity := by
  let : (Δ[1] : SSet.{0}).Quasicategory := intervalQuasicategory
  let : SSet.InnerFibration intervalIdentity := ⟨SSet.innerFibrations.id_mem _⟩
  exact ⟨quasicategory_leftJoinExtensions _, quasicategory_leftJoinExtensionsRelativeTarget _ _ _,
    rightFibrations_leftJoinExtensionsRelativeComparison _ _ _,
    leftJoinExtensionsRelativeComparison_fst _ _ _,
    leftJoinExtensionsRelativeComparison_snd _ _ _⟩

end LeanFormalizations.Quasicategories
