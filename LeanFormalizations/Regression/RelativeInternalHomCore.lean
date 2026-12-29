module

import LeanFormalizations.Quasicategories.RelativeInternalHomCore
import LeanFormalizations.Quasicategories.FunctionSpaceRestrictionIsomorphisms
import all LeanFormalizations.Regression.FunctionSpaceEquivalenceCoreWalkingArrow

open CategoryTheory Limits MonoidalClosed Opposite SSet
open scoped Simplicial

namespace LeanFormalizations.Quasicategories

private abbrev Point : SSet.{0} := Δ[0]
private abbrev terminalVertex : Point ⟶ I := stdSimplex.δ (0 : Fin 2)

local notation "post" => CategoryTheory.Functor.map (ihom Point) (𝟙 Q)
local notation "res" => NatTrans.app (pre terminalVertex) Q
local notation "P" => pullback post res

private noncomputable def inclusionIntoPullback : (ihom I).obj Q ⟶ P :=
  pullback.lift res (𝟙 _) (by simp)

private noncomputable def liftedEdge : P _⦋1⦌ :=
  inclusionIntoPullback.app (op ⦋1⦌) diagramEdge

private theorem fst_liftedEdge :
    (pullback.fst post res).app (op ⦋1⦌) liftedEdge = (res).app (op ⦋1⦌) diagramEdge := by
  change (inclusionIntoPullback ≫ pullback.fst post res).app (op ⦋1⦌) diagramEdge = _
  rw [inclusionIntoPullback, pullback.lift_fst]

private theorem snd_liftedEdge :
    (pullback.snd post res).app (op ⦋1⦌) liftedEdge = diagramEdge := by
  change (inclusionIntoPullback ≫ pullback.snd post res).app (op ⦋1⦌) diagramEdge = _
  rw [inclusionIntoPullback, pullback.lift_snd]
  rfl

-- The moving diagram restricts to the identity at the terminal vertex.
-- It still has the noninvertible forward edge at the other vertex.
example :
    (pullback.fst post res).app (op ⦋1⦌) liftedEdge ∈
        (equivalenceCore ((ihom Point).obj Q)).obj (op ⦋1⦌) ∧
      liftedEdge ∉ (equivalenceCore P).obj (op ⦋1⦌) := by
  constructor
  · rw [fst_liftedEdge, equivalenceCore_ihom_eq_iInf_evaluation_preimage]
    simp only [Subfunctor.iInf_obj, Set.mem_iInter, Subcomplex.preimage_obj, Set.mem_preimage]
    intro a
    change (res ≫ PointwiseIsomorphisms.evaluation Point Q a).app (op ⦋1⦌) diagramEdge ∈
      (equivalenceCore Q).obj (op ⦋1⦌)
    rw [PointwiseIsomorphisms.evaluation_precomposition]
    have ha : terminalVertex.app (op ⦋0⦌) a = vertex 1 := by
      rw [terminalVertex, stdSimplex.δ_zero_eq_const]
      rfl
    rw [ha]
    exact walkingArrowChecksBothVertices.1
  · rw [equivalenceCore_relativeIhom_eq_inf_preimage terminalVertex (𝟙 Q)]
    intro h
    change _ ∧ (pullback.snd post res).app (op ⦋1⦌) liftedEdge ∈
      (equivalenceCore ((ihom I).obj Q)).obj (op ⦋1⦌) at h
    exact walkingArrowChecksBothVertices.2 (snd_liftedEdge ▸ h.2)

example :
    (Edge.id ((P).δ 0 liftedEdge)).edge ∈ (equivalenceCore P).obj (op ⦋1⦌) :=
  edge_mem_equivalenceCore_iff.mpr ⟨(Edge.InvStruct.invStructId _).ofEq rfl⟩

private noncomputable def comparison :=
  (isPullback_equivalenceCoreMap_relativeIhom terminalVertex (𝟙 Q)).isoPullback

example :
    comparison.hom ≫ pullback.fst (equivalenceCoreMap post) (equivalenceCoreMap res) =
      equivalenceCoreMap (pullback.fst post res) :=
  (isPullback_equivalenceCoreMap_relativeIhom terminalVertex (𝟙 Q)).isoPullback_hom_fst

example :
    comparison.hom ≫ pullback.snd (equivalenceCoreMap post) (equivalenceCoreMap res) =
      equivalenceCoreMap (pullback.snd post res) :=
  (isPullback_equivalenceCoreMap_relativeIhom terminalVertex (𝟙 Q)).isoPullback_hom_snd

end LeanFormalizations.Quasicategories
