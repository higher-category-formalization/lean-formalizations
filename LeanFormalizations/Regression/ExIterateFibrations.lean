import LeanFormalizations.Quasicategories.ExIterateFibrations
import LeanFormalizations.Quasicategories.CoherentCylinder

open CategoryTheory Limits Opposite MorphismProperty HomotopicalAlgebra SSet
open MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.Quasicategories

noncomputable section

private abbrev I : SSet.{0} := Δ[1]
private def projection : I ⊗ coherentIso.{0} ⟶ I := fst _ _

example : Fibration ((exIterate 2).map projection) ∧
    (monomorphisms SSet.{0}).rlp ((exIterate 2).map projection) := by
  have hp := coherentIso.rlp_cylinder_fst I
  let : Fibration projection := (SSet.modelCategoryQuillen.fibration_iff _).2
    (antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _ hp)
  exact ⟨exIterate_preserves_fibration 2 projection,
    exIterate_preserves_trivial_fibration 2 projection hp⟩

example : (exSequence.map (homOfLE (Nat.le_succ 2))).app I =
    exUnit.app ((exIterate 2).obj I) :=
  exSequence_map_succ_app 2 I

example : SSet.anodyneExtensions (exInfinityUnit.app I) :=
  anodyneExtensions_exInfinityUnit I

-- The same projection is tested in the named model on the actual second stage.
example :
    letI : ModelCategory SSet.{0} := KanQuillen.model
    Fibration ((exSequence.obj 2).map projection) ∧
      trivialFibrations SSet.{0} ((exSequence.obj 2).map projection) := by
  let _ : ModelCategory SSet.{0} := KanQuillen.model
  have hp : trivialFibrations SSet.{0} projection := by
    rw [← cofibrations_rlp, KanQuillen.model_spec.1]
    exact coherentIso.rlp_cylinder_fst I
  obtain ⟨_, _, hKan, hTrivial, _⟩ := exSequence_spec.{0}
  exact ⟨hKan 2 projection ⟨hp.1⟩, hTrivial 2 projection hp⟩

-- The comparison with last-vertex mates respects the projection, at a moving stage.
example :
    (exSequence.obj 2).map projection ≫
        SSet.sdExAdjunction.homEquiv _ _ (sdLastVertex.app ((exSequence.obj 2).obj I)) =
      SSet.sdExAdjunction.homEquiv _ _
          (sdLastVertex.app ((exSequence.obj 2).obj (I ⊗ coherentIso.{0}))) ≫
        (exSequence.obj 3).map projection := by
  obtain ⟨_, _, _, _, hstep, _⟩ := exSequence_spec.{0}
  rw [← hstep 2 I, ← hstep 2 (I ⊗ coherentIso.{0})]
  exact (exSequence.map (homOfLE (Nat.le_succ 2))).naturality projection

-- Read back the stages, the actual pointwise cocone, and its canonical comparison.
example (X : SSet.{u}) :
    letI : ModelCategory SSet.{u} := KanQuillen.model
    exSequence.obj 0 = 𝟭 (SSet.{u}) ∧
      (exSequence.obj 3).obj X = SSet.ex.obj ((exSequence.obj 2).obj X) ∧
      exInfinity.{u} = colimit exSequence.{u} ∧
      Nonempty (IsColimit (exInfinityCocone X)) ∧
      (exInfinityCocone X).ι.app 2 = (exInfinityι 2).app X ∧
      (exInfinityCocone X).ι.app 0 = exInfinityUnit.app X ∧
      trivialCofibrations SSet.{u} (exInfinityUnit.app X) := by
  let _ : ModelCategory SSet.{u} := KanQuillen.model
  obtain ⟨hzero, hsucc, _, _, _, hcolimit, hpointwise, hunit⟩ := exSequence_spec.{u}
  refine ⟨hzero, congrArg (fun F : SSet.{u} ⥤ SSet.{u} ↦ F.obj X) (hsucc 2), hcolimit,
    (hpointwise X).1, (hpointwise X).2 2, (hunit X).1, ?_⟩
  rw [← (hunit X).1]
  exact (hunit X).2

#print axioms exIterate_preserves_fibration
#print axioms exIterate_preserves_trivial_fibration
#print axioms exSequence_spec

end

end LeanFormalizations.Quasicategories
