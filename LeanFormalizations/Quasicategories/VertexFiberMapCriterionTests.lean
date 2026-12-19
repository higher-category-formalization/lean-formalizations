import LeanFormalizations.Quasicategories.VertexFiberMapCriterion
import LeanFormalizations.Quasicategories.KanAndOneSidedFibrations
import LeanFormalizations.Quasicategories.TrivialFibrationIsoClasses
import LeanFormalizations.Quasicategories.CoherentCylinder
import LeanFormalizations.CompleteSegalSpaces.DiscreteFibrations
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Iso

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra Opposite
open scoped Simplicial SSet.modelCategoryQuillen

namespace LeanFormalizations.Quasicategories.VertexFiberMapCriterionTests

private abbrev X := (SimplicialObject.const (Type 0)).obj Unit
private abbrev S := (SimplicialObject.const (Type 0)).obj Bool
private abbrev t : X ⟶ S := SSet.const false
private abbrev v (b : Bool) : (Δ[0] : SSet.{0}) ⟶ S := SSet.const b
private noncomputable abbrev fiberMap (b : Bool) := vertexFiberMap t (𝟙 S) t (Category.comp_id _) (v b)

private theorem t_right : rightFibrations t := by
  have h := (fibration_iff t).1 (SSet.fibration_of_const t)
  rw [kanFibrations_eq_left_inf_right] at h
  exact h.2

-- The family has exactly one point above false: the second fiber projection
-- is invertible. Both projections used below are the actual pullback maps.
private theorem present : IsIso (fiberMap false) := by
  let k : (Δ[0] : SSet.{0}) ⟶ X := SSet.const ()
  let s := pullback.lift k (𝟙 _) (show k ≫ t = 𝟙 _ ≫ v false by simp [k])
  have : IsIso (pullback.snd t (v false)) := by
    refine ⟨⟨s, ?_, ?_⟩⟩
    · apply pullback.hom_ext
      · ext x a; exact @Subsingleton.elim Unit inferInstance _ _
      · simp [s]
    · simp [s]
  have eqn : fiberMap false ≫ pullback.snd (𝟙 S) (v false) = pullback.snd t (v false) :=
    pullback.lift_snd _ _ _
  have : IsIso (fiberMap false ≫ pullback.snd (𝟙 S) (v false)) := eqn.symm ▸ inferInstance
  exact IsIso.of_isIso_comp_right _ (pullback.snd (𝟙 S) (v false))

-- At true the target fiber has a point over the identity, but any source
-- point would identify false and true. In particular no strict section exists.
private theorem missing : ¬ (monomorphisms SSet.{0}).rlp (fiberMap true) := by
  intro h
  obtain ⟨s, _, _, _, _, _⟩ := SSet.exists_coherentSection_of_rlp_monomorphisms h
  let y := pullback.lift (v true) (𝟙 _) (show v true ≫ 𝟙 S = 𝟙 _ ≫ v true by simp)
  have w := congrArg (fun g ↦ (y ≫ s) ≫ g) (pullback.condition (f := t) (g := v true))
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app w (op ⦋0⦌)) (SSet.stdSimplex.obj₀Equiv.symm 0)
  exact Bool.false_ne_true e

example : IsIso (fiberMap false) ∧ ¬ (monomorphisms SSet.{0}).rlp t := by
  refine ⟨present, fun h ↦ missing ?_⟩
  exact (rlp_monomorphisms_iff_vertexFiberMap t (𝟙 S) t (Category.comp_id _) t_right).1 h (v true)

-- A nonidentity trivial fibration over the walking edge passes every actual
-- fiber comparison. The common base in this example is not Kan.
example :
    let B := (Δ[1] : SSet.{0})
    let f := CartesianMonoidalCategory.fst B SSet.coherentIso
    ∀ u : (Δ[0] : SSet.{0}) ⟶ B,
      HasSimplicialHomotopyInverse (vertexFiberMap f (𝟙 B) f (Category.comp_id _) u) := by
  intro B f
  have h := SSet.coherentIso.rlp_cylinder_fst B
  have hf : rightFibrations f := fun _ _ _ hj ↦ by cases hj; exact h _ inferInstance
  exact (rlp_monomorphisms_iff_vertexFiberMap_homotopyInverse f (𝟙 B) f (Category.comp_id _)
    hf (rightFibrations.of_isIso _)).1 h

-- The RLP-only criterion still applies when the *target projection* is not
-- a right fibration. The terminal endpoint cannot lift against itself.
example :
    let q := SSet.stdSimplex.{0}.δ (0 : Fin 2)
    ¬ rightFibrations q ∧ ∀ u : (Δ[0] : SSet.{0}) ⟶ Δ[1],
      (monomorphisms SSet.{0}).rlp (vertexFiberMap q q (𝟙 _) (Category.id_comp _) u) := by
  intro q
  constructor
  · intro hq
    have hp : HasLiftingProperty q q := rightAnodyneExtensions_terminalEndpoint q hq
    let sq : CommSq (𝟙 _) q q (𝟙 _) := ⟨by simp⟩
    have last (z : (Δ[0] : SSet.{0}) _⦋0⦌) :
        SSet.stdSimplex.obj₀Equiv (q.app (op ⦋0⦌) z) = 1 := by
      rw [show q = SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1) from SSet.stdSimplex.δ_zero_eq_const]
      rfl
    let a : (Δ[1] : SSet.{0}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app sq.fac_right (op ⦋0⦌)) a
    exact (by decide : (1 : Fin 2) ≠ 0) ((last (sq.lift.app (op ⦋0⦌) a)).symm.trans
      (congrArg SSet.stdSimplex.obj₀Equiv e))
  · exact (rlp_monomorphisms_iff_vertexFiberMap q q (𝟙 _) (Category.id_comp _)
      (rightFibrations.of_isIso _)).1 ((monomorphisms SSet.{0}).rlp.of_isIso _)

#print axioms isPullback_vertexFiberMap
#print axioms rlp_monomorphisms_iff_homotopyInverse_of_rightFibrations
#print axioms rlp_monomorphisms_iff_vertexFiberMap
#print axioms rlp_monomorphisms_iff_vertexFiberMap_homotopyInverse

end LeanFormalizations.Quasicategories.VertexFiberMapCriterionTests
