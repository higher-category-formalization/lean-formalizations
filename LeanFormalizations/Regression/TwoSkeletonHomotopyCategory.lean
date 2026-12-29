module

import LeanFormalizations.Quasicategories.TwoSkeletonHomotopyCategory

open CategoryTheory Opposite SSet
open scoped Simplicial

namespace LeanFormalizations.Quasicategories.TwoSkeletonHomotopyCategoryTests

private abbrev tetrahedron : SSet.{0} := Δ[3]

private def top3 : tetrahedron.nonDegenerate 3 :=
  ⟨(stdSimplex.objEquiv (m := op ⦋3⦌)).symm (𝟙 _),
    stdSimplex.objEquiv_symm_id_mem_nonDegenerate 3⟩

-- The printed Sk₂ keeps actual degree-two faces, not only vertices/edges.
example :
    (stdSimplex.objEquiv (n := ⦋3⦌) (m := op ⦋2⦌)).symm (SimplexCategory.δ (0 : Fin 4)) ∈
      (tetrahedron.skeleton 3).obj (op ⦋2⦌) :=
  tetrahedron.mem_skeleton _ (by decide)

-- It removes the actual nondegenerate top 3-simplex.
example : top3.1 ∉ (tetrahedron.skeleton 3).obj (op ⦋3⦌) := by
  intro h
  exact (Nat.lt_irrefl 3) ((tetrahedron.mem_skeleton_obj_iff_of_nonDegenerate top3 3).mp h)

-- The inclusion is genuinely not an isomorphism of simplicial sets.
example : ¬ IsIso ((tetrahedron.skeleton 3).ι) := by
  intro h
  have htop : tetrahedron.skeleton 3 = ⊤ := (Subfunctor.eq_top_iff_isIso _).mpr h
  have hmem : top3.1 ∈ (tetrahedron.skeleton 3).obj (op ⦋3⦌) := by
    rw [htop]
    exact Set.mem_univ _
  exact (Nat.lt_irrefl 3) ((tetrahedron.mem_skeleton_obj_iff_of_nonDegenerate top3 3).mp hmem)

-- But its actual induced functor on categories is a strict Cat isomorphism.
example : IsIso (SSet.hoFunctor.map ((tetrahedron.skeleton 3).ι)) :=
  hoFunctor_twoSkeletonInclusion_isIso tetrahedron

example :
    (twoSkeletonHomotopyCategoryIso tetrahedron).hom =
      SSet.hoFunctor.map ((tetrahedron.skeleton 3).ι) :=
  twoSkeletonHomotopyCategoryIso_hom tetrahedron

end LeanFormalizations.Quasicategories.TwoSkeletonHomotopyCategoryTests
