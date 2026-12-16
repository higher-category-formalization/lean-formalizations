module

import LeanFormalizations.Quasicategories.TerminalSimplexEvaluation
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence

open CategoryTheory Limits MorphismProperty
open scoped Simplicial

namespace LeanFormalizations.Quasicategories.TerminalSimplexEvaluationTests

open SSet

private abbrev P := (Δ[0] : SSet.{0})
private abbrev B := (Δ[2] : SSet.{0})

example : rightAnodyneExtensions (𝟙 P) := by
  have h := rightAnodyneExtensions_stdSimplex_lastVertex.{0} 0
  rwa [stdSimplex.isTerminalObj₀.hom_ext
    (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last 0)) : P ⟶ P) (𝟙 P)] at h

example : rightAnodyneExtensions (stdSimplex.δ (0 : Fin 2) : P ⟶ Δ[1]) := by
  have h : (SSet.const (stdSimplex.obj₀Equiv.symm (Fin.last 1)) : P ⟶ Δ[1]) =
      stdSimplex.δ 0 := by
    apply SSet.yonedaEquiv.injective
    apply stdSimplex.ext
    intro k
    fin_cases k
    rfl
  rw [← h]
  exact rightAnodyneExtensions_stdSimplex_lastVertex 1

private noncomputable abbrev v : P ⟶ B := SSet.const (stdSimplex.obj₀Equiv.symm 2)
private noncomputable abbrev p : B ⨯ P ⟶ B := prod.fst

private theorem projection_iso : IsIso p :=
  (BinaryFan.isLimit_iff_isIso_fst stdSimplex.isTerminalObj₀ (BinaryFan.mk p prod.snd)).mp
    ⟨prodIsProd B P⟩

-- Use the actual last vertex pullbacks on both sides of the square.
example :
    sectionSpacePostcompose p (𝟙 B) p (Category.comp_id p) (𝟙 B) ≫
        pointSectionEvaluation (𝟙 B) (𝟙 B) v =
      pointSectionEvaluation p (𝟙 B) v ≫
        (vertexFiberMap p (𝟙 B) p (Category.comp_id p) (v ≫ 𝟙 B) :
          pullback p (v ≫ 𝟙 B) ⟶ pullback (𝟙 B) (v ≫ 𝟙 B)) :=
  sectionSpacePostcompose_pointSectionEvaluation _ _ _ _ _ _

example : (monomorphisms SSet.{0}).rlp (pointSectionEvaluation p (𝟙 B) v) := by
  have := projection_iso
  exact rlp_monomorphisms_pointSectionEvaluation_lastVertex (rightFibrations.of_isIso p) (𝟙 B)

example : HasSimplicialHomotopyInverse
    (sectionSpacePostcompose p (𝟙 B) p (Category.comp_id p) (𝟙 B)) := by
  have := projection_iso
  apply hasSimplicialHomotopyInverse_sectionSpacePostcompose_of_lastVertex
    (rightFibrations.of_isIso p) (rightFibrations.of_isIso (𝟙 B)) p (Category.comp_id p) (𝟙 B)
  let a := vertexFiberMap p (𝟙 B) p (Category.comp_id p) (v ≫ 𝟙 B)
  have h : a ≫ pullback.snd (𝟙 B) (v ≫ 𝟙 B) = pullback.snd p (v ≫ 𝟙 B) :=
    pullback.lift_snd _ _ _
  have : IsIso (a ≫ pullback.snd (𝟙 B) (v ≫ 𝟙 B)) := by rw [h]; infer_instance
  have : IsIso a := IsIso.of_isIso_comp_right a (pullback.snd (𝟙 B) (v ≫ 𝟙 B))
  exact hasSimplicialHomotopyInverse_of_rlp_monomorphisms a (rlp_of_isIso _ _)

#print axioms rightAnodyneExtensions_simplicialJoinInr_point
#print axioms rightAnodyneExtensions_stdSimplex_lastVertex
#print axioms rlp_monomorphisms_pointSectionEvaluation_lastVertex
#print axioms hasSimplicialHomotopyInverse_sectionSpacePostcompose_of_rightAnodyne
#print axioms hasSimplicialHomotopyInverse_sectionSpacePostcompose_of_lastVertex

end LeanFormalizations.Quasicategories.TerminalSimplexEvaluationTests
