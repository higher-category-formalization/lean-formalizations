module

public import LeanFormalizations.Quasicategories.CocartesianFibrations

open CategoryTheory Limits MorphismProperty
open scoped Simplicial
open SSet LeanFormalizations.Quasicategories

/-!
# Invertible edges are cocartesian

An inverse edge with both inverse triangles supplies the lifts of first outer
horns with that marked initial edge. Over a terminal simplicial set, the
degenerate edge at a prescribed vertex supplies every required lift.

[HTT Proposition 2.4.1.5 and Corollary 2.4.1.6](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec4-cartfib.tex#L85-L101)
-/

public section

universe u

namespace LeanFormalizations.Quasicategories

/-- An edge with inverse triangles is cocartesian along an inner fibration over
a quasicategory. -/
theorem isCocartesianEdge_of_invStruct {X Y : SSet.{u}} [Y.Quasicategory]
    (p : X ⟶ Y) [InnerFibration p] (e : (Δ[1] : SSet.{u}) ⟶ X)
    (h : Nonempty (Edge.mk' (SSet.yonedaEquiv e)).InvStruct) :
    IsCocartesianEdge p e := by
  apply (isCocartesianEdge_iff_hasLift_firstOuterHorn p e).2
  intro n d c sq he
  exact hasLift_firstOuterHorn_of_invStruct p n sq
    ⟨h.some.ofEq (congrArg SSet.yonedaEquiv he.symm)⟩

/-- A degenerate edge is cocartesian along an inner fibration over a quasicategory. -/
theorem isCocartesianEdge_const {X Y : SSet.{u}} [Y.Quasicategory]
    (p : X ⟶ Y) [InnerFibration p] (x : X _⦋0⦌) :
    IsCocartesianEdge p (SSet.const (X := Δ[1]) x) := by
  apply isCocartesianEdge_of_invStruct
  refine ⟨(Edge.InvStruct.invStructId x).ofEq ?_⟩
  rw [Edge.mk'_edge, ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)),
    stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]
  rfl

/-- Every quasicategory is a cocartesian fibration over a terminal simplicial set. -/
theorem cocartesianFibrations_of_isTerminal {X Y : SSet.{u}} [X.Quasicategory]
    (p : X ⟶ Y) (hY : IsTerminal Y) : cocartesianFibrations p := by
  let : Y.Quasicategory := (quasicategory_iff_of_isTerminal (𝟙 Y) hY).2
    ⟨innerFibrations.of_isIso _⟩
  let : InnerFibration p := (quasicategory_iff_of_isTerminal p hY).1 inferInstance
  refine ⟨mem_innerFibrations p, ?_⟩
  intro x g _
  refine ⟨SSet.const (SSet.yonedaEquiv x), ?_, hY.hom_ext _ _,
    isCocartesianEdge_const p (SSet.yonedaEquiv x)⟩
  rw [SSet.comp_const, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]

end LeanFormalizations.Quasicategories
