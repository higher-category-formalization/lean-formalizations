import LeanFormalizations

open CategoryTheory CategoryTheory.Limits Opposite LeanFormalizations SimplexCategory
open scoped Simplicial

namespace LeanFormalizations.Regression.EilenbergZilberCellularAttachments

private abbrev edge := uliftYoneda.{0}.obj ⦋1⦌

private theorem edge_nondegenerate (E : EilenbergZilber SimplexCategory)
    (hdegree : ∀ a, E.degree a = a.len) : E.Nondegenerate edge (ULift.up (𝟙 ⦋1⦌)) := by
  intro a f x ha h
  have eq : f ≫ x.down = 𝟙 ⦋1⦌ := congrArg ULift.down h
  let : IsSplitMono f := .mk' ⟨x.down, eq⟩
  rw [hdegree, hdegree] at ha
  exact (Nat.not_lt_of_ge (SimplexCategory.len_le_of_mono f)) ha

private def edgeCell (E : EilenbergZilber SimplexCategory)
    (hdegree : ∀ a, E.degree a = a.len) : E.RelativeCell (E.skeletonLT edge 1) 1 where
  shape := ⦋1⦌
  generator := ULift.up (𝟙 ⦋1⦌)
  nondegenerate := edge_nondegenerate E hdegree
  degree_eq := hdegree _
  missing := by
    rintro ⟨a, f, y, ha, h⟩
    exact edge_nondegenerate E hdegree f y (by rw [hdegree ⦋1⦌]; exact ha) h

-- Each constant edge lands in the old stage, via the actual boundary of
-- the cell. The identity edge is outside the old stage.
example (E : EilenbergZilber SimplexCategory) (hdegree : ∀ a, E.degree a = a.len)
    (i : Fin 2) :
    ULift.up (σ (n := 0) 0 ≫ δ i) ∈ (E.relativeSkeletonLT (E.skeletonLT edge 1) 1).obj (op ⦋1⦌) ∧
      ULift.up (𝟙 ⦋1⦌) ∉ (E.relativeSkeletonLT (E.skeletonLT edge 1) 1).obj (op ⦋1⦌) := by
  let c := edgeCell E hdegree
  have hb : E.boundary c.shape (σ (n := 0) 0 ≫ δ i) :=
    ⟨⦋0⦌, by change E.degree ⦋0⦌ < E.degree ⦋1⦌; rw [hdegree, hdegree]; decide,
      σ 0, δ i, rfl⟩
  have hm := (E.cell_restrict_mem_relativeSkeletonLT_iff c (σ (n := 0) 0 ≫ δ i)).2 hb
  change ULift.up ((σ (n := 0) 0 ≫ δ i) ≫ 𝟙 ⦋1⦌) ∈ _ at hm
  rw [Category.comp_id] at hm
  exact ⟨hm, fun h => by
    rcases h with h | h
    · exact c.missing h
    · exact c.missing h⟩

-- The two assertions concern the same square with the actual coproduct maps.
example (E : EilenbergZilber SimplexCategory) :
    let X := E.skeletonLT edge 1
    IsPushout (E.relativeCellAttachBoundary X 1) (E.relativeCellBoundaryInclusion X 1)
        (E.relativeSkeletonLTInclusion X 1) (E.relativeCellAttach X 1) ∧
      IsPullback (E.relativeCellAttachBoundary X 1) (E.relativeCellBoundaryInclusion X 1)
        (E.relativeSkeletonLTInclusion X 1) (E.relativeCellAttach X 1) :=
  ⟨E.isPushout_relativeCellAttach _ _, E.isPullback_relativeCellAttach _ _⟩

example (E : EilenbergZilber SimplexCategory) (X : Subfunctor edge) :
    E.relativeSkeletonLT X 0 = X := E.relativeSkeletonLT_zero X

end LeanFormalizations.Regression.EilenbergZilberCellularAttachments
