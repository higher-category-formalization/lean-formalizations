module

public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

/-!
# The standard simplex cylinder collapse

The simplicial cylinder of a standard simplex contracts to its initial
vertex at the lower endpoint and is the identity at the upper endpoint.
This is the base homotopy in
[HTT Lemma 2.1.3.4](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec1-leftfib.tex#L459-L484).
-/

public section

open CategoryTheory Opposite MonoidalCategory
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

open SSet

private def collapseOrdinalProduct (n : ℕ) : (Fin (n + 1) × Fin 2) →o Fin (n + 1) where
  toFun x := if x.2 = 0 then 0 else x.1
  monotone' := by
    intro x y h
    by_cases hy : y.2 = 0
    · have hx : x.2 = 0 := le_antisymm (hy ▸ h.2) (Fin.zero_le _)
      simp [hx, hy]
    · by_cases hx : x.2 = 0
      · simp [hx, hy]
      · simpa [hx, hy] using h.1

/-- The cylinder map of a standard simplex takes the lower side to vertex zero
and restricts to the identity on the upper side. -/
def standardSimplexCylinderCollapse (n : ℕ) : (Δ[n] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[n] where
  app d := ↾fun z ↦ stdSimplex.objMk
    ((collapseOrdinalProduct n).comp ((stdSimplex.asOrderHom z.1).prod (stdSimplex.asOrderHom z.2)))
  naturality d e f := by
    apply ConcreteCategory.hom_ext
    intro z
    apply stdSimplex.ext
    intro i
    rfl

/-- Both endpoint composites of the standard simplex cylinder collapse. -/
theorem standardSimplexCylinderCollapse_endpoints (n : ℕ) :
    (SSet.ι₀ ≫ standardSimplexCylinderCollapse.{u} n = SSet.const (stdSimplex.obj₀Equiv.symm 0)) ∧
    (SSet.ι₁ ≫ standardSimplexCylinderCollapse.{u} n = 𝟙 _) := by
  constructor <;> apply SSet.hom_ext <;> rintro ⟨⟨m⟩⟩ <;>
    apply ConcreteCategory.hom_ext <;> intro z <;> apply stdSimplex.ext <;> intro i
  · change (if (0 : Fin 2) = 0 then 0 else z i) = 0
    simp
  · change (if (1 : Fin 2) = 0 then 0 else z i) = z i
    simp


/-- The edge along the initial vertex is sent to its constant edge. -/
theorem standardSimplexCylinderCollapse_initialEdge (n : ℕ) :
    CartesianMonoidalCategory.lift (SSet.const (stdSimplex.obj₀Equiv.{u}.symm (0 : Fin (n + 1))))
        (𝟙 (Δ[1] : SSet.{u})) ≫ standardSimplexCylinderCollapse n =
      SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
  apply SSet.hom_ext
  rintro ⟨⟨m⟩⟩
  apply ConcreteCategory.hom_ext
  intro z
  apply stdSimplex.ext
  intro i
  change (if z i = 0 then (0 : Fin (n + 1)) else 0) = 0
  split <;> rfl

end LeanFormalizations.Quasicategories
