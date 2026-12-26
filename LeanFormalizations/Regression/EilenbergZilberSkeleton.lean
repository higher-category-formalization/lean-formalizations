import LeanFormalizations

open CategoryTheory Opposite LeanFormalizations SimplexCategory
open scoped Simplicial

namespace LeanFormalizations.Regression.EilenbergZilberSkeleton

-- Both constant edges of the standard 1-simplex belong to Sk₀.
example (E : EilenbergZilber SimplexCategory) (hdegree : ∀ a, E.degree a = a.len)
    (i : Fin 2) : (σ (n := 0) 0 ≫ δ i) ∈
      (E.skeletonLT (yoneda.obj ⦋1⦌) 1).obj (op ⦋1⦌) := by
  exact ⟨⦋0⦌, σ 0, δ i, by rw [hdegree]; decide, rfl⟩

-- The nondegenerate edge of the same simplex does not belong to Sk₀.
example (E : EilenbergZilber SimplexCategory) (hdegree : ∀ a, E.degree a = a.len) :
    𝟙 ⦋1⦌ ∉ (E.skeletonLT (yoneda.obj ⦋1⦌) 1).obj (op ⦋1⦌) := by
  rintro ⟨b, f, g, hb, hfg⟩
  change f ≫ g = 𝟙 ⦋1⦌ at hfg
  let : IsSplitMono f := .mk' ⟨g, hfg⟩
  rw [hdegree] at hb
  exact (Nat.not_lt_of_ge (SimplexCategory.len_le_of_mono f)) hb

end LeanFormalizations.Regression.EilenbergZilberSkeleton
