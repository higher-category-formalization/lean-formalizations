module

import LeanFormalizations.Quasicategories.KanFiberComponents
import LeanFormalizations.Quasicategories.TrivialFibrationIsoClasses
import LeanFormalizations.CompleteSegalSpaces.DiscreteFibrations
import all LeanFormalizations.Quasicategories.ComponentSubcomplex

/-!
# Component coverage for the Kan fiber criterion

The test with a missing component uses the discrete map from
`VertexFiberMapCriterionTests`. Here we change the base along that very
map and compare the whole pullback fibration with the original one.
-/

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty Opposite SSet
open scoped Simplicial SSet.modelCategoryQuillen

namespace LeanFormalizations.Quasicategories.KanFiberComponentsTests

open KanFiberComponents

universe u

-- The vertex need not be the initial one. In dimension one, choosing the
-- final vertex already requires using an edge in the opposite direction.
private theorem one_vertex {n : ℕ} {X : SSet.{u}} (p : X ⟶ Δ[n]) [Fibration p]
    (v : (Δ[n] : SSet.{u}) _⦋0⦌) :
    (monomorphisms SSet.{u}).rlp p ↔
      IsWeaklyContractible (pullback p (yonedaEquiv.symm v)) := by
  have h : Function.Surjective (fun _ : Unit ↦ π₀.mk v) := by
    intro c
    obtain ⟨x, rfl⟩ := π₀.mk_surjective c
    exact ⟨(), stdSimplex_vertex_component_eq v x⟩
  exact (trivial_iff_representatives p (fun _ : Unit ↦ v) h).trans
    ⟨fun h ↦ h (), fun h _ ↦ h⟩

private theorem endpoint_change {X : SSet.{u}} (p : X ⟶ Δ[1]) [Fibration p] :
    (monomorphisms SSet.{u}).rlp (pullback.snd p (stdSimplex.δ 0)) ↔
      (monomorphisms SSet.{u}).rlp p := by
  symm
  apply trivial_iff_pullback p (IsPullback.of_hasPullback _ _)
  intro c
  obtain ⟨x, rfl⟩ := π₀.mk_surjective c
  exact ⟨π₀.mk (stdSimplex.obj₀Equiv.symm 0), stdSimplex_vertex_component_eq _ x⟩

private abbrev A := (SimplicialObject.const (Type 0)).obj Unit
private abbrev B := (SimplicialObject.const (Type 0)).obj Bool
private abbrev p : A ⟶ B := SSet.const false

private theorem missing_component :
    Fibration p ∧ (monomorphisms SSet.{0}).rlp (pullback.snd p p) ∧
      ¬ (monomorphisms SSet.{0}).rlp p ∧ ¬ Function.Surjective (mapπ₀ p) := by
  have hp : Fibration p := SSet.fibration_of_const p
  have hm : Mono p := by
    constructor
    intro T f g _
    ext d x
    exact @Subsingleton.elim Unit inferInstance _ _
  have h : (monomorphisms SSet.{0}).rlp (pullback.snd p p) := rlp_of_isIso _ _
  have bad : ¬ (monomorphisms SSet.{0}).rlp p := by
    intro k
    obtain ⟨s, _, hs, _⟩ := SSet.exists_coherentSection_of_rlp_monomorphisms k
    have he := ConcreteCategory.congr_hom (congr_app hs (op ⦋0⦌)) (show B _⦋0⦌ from true)
    exact Bool.false_ne_true he
  exact ⟨hp, h, bad, fun hs ↦ bad
    ((trivial_iff_pullback p (IsPullback.of_hasPullback p p) hs).mpr h)⟩

end LeanFormalizations.Quasicategories.KanFiberComponentsTests
