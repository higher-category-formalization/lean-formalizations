import LeanFormalizations

open CategoryTheory Limits Opposite SSet
open scoped Simplicial

namespace LeanFormalizations.Quasicategories

open RightFibrationCategory.Contravariant

private abbrev I : SSet.{0} := Δ[1]
private abbrev first : I _⦋0⦌ := stdSimplex.obj₀Equiv.symm (0 : Fin 2)
private abbrev last : I _⦋0⦌ := stdSimplex.obj₀Equiv.symm (1 : Fin 2)

local instance : I.Quasicategory :=
  (isKappaFiltered_stdSimplexOne.{0, 0} Cardinal.isRegular_aleph0).quasicategory

private def forward : I.Edge first last :=
  Edge.mk (stdSimplex.edge 1 0 1 (by decide))
    (stdSimplex.obj₀Equiv.injective rfl) (stdSimplex.obj₀Equiv.injective rfl)

example : categoricalEquivalences (stdSimplex.isTerminalObj₀.from (finalVertices I : SSet.{0})) :=
  (finalVertices_kanComplex_and_eq_bot_or_categoricalEquivalence_point I).2.resolve_left
    (fun h ↦ (finalVertices_eq_bot_iff I).1 h ⟨last, isFinal_stdSimplexOne_one⟩)

-- The nondegenerate edge is excluded because its first vertex is not final.
example : forward.edge ∉ (finalVertices I).obj (op ⦋1⦌) := by
  intro h
  let v : ⦋0⦌ ⟶ ⦋1⦌ := SimplexCategory.δ 1
  let y := I.map v.op forward.edge
  let p : (Δ[0] : SSet.{0}) ⟶ I := SSet.const y
  let : Mono p := stdSimplex.isTerminalObj₀.mono_from p
  have hf := (mem_finalVertices_iff_isFinalInContravariantModels forward.edge).1 h v
  have hy : IsFinal I y := ((finalObjectCriteria_tfae y).out 1 6).1
    ((rightAnodyne_iff_isFinalInContravariantModels p).2 hf)
  change IsFinal I (I.δ 1 forward.edge) at hy
  rw [forward.src_eq] at hy
  exact not_isFinal_stdSimplexOne_zero hy

example :
    let X : SSet.{0} := ∂Δ[0]
    finalVertices X = ⊥ ∧ (finalVertices X : SSet.{0}).KanComplex := by
  refine ⟨(finalVertices_eq_bot_iff _).2 ?_, ?_⟩
  · rintro ⟨⟨x, hx⟩, _⟩
    rw [SSet.boundary_zero] at hx
    exact hx
  · exact (finalVertices_kanComplex_and_eq_bot_or_categoricalEquivalence_point _).1

end LeanFormalizations.Quasicategories
