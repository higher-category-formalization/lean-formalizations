module

import RiehlVerity.InfinityCosmos.SkeletonCoskeleton
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.AlgebraicTopology.SimplicialSet.Coskeletal

/-!
Consumers of [Elements C.5.2–3](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=486).
Mathlib [boundaries](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/Boundary.lean)
by Johan Commelin, Kim Morrison and Adam Topaz (copyright 2021 Kim Morrison).
[Coskeleta](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/Coskeletal.lean)
by Mario Carneiro, Emily Riehl and Joël Riou (copyright 2024 Emily Riehl).
Apache-2.0, see `LICENSES/Mathlib-Apache-2.0.txt`.
-/

open CategoryTheory Opposite SSet LeanFormalizations.SkeletonCoskeleton
open scoped Simplicial

namespace LeanFormalizations.SkeletonCoskeletonTests

universe u v

variable (n : ℕ)

theorem square_on_truncations (X : SSet.Truncated.{u} n) :
    (coskAdj n).unit.app ((SSet.Truncated.sk n).obj X) ≫
      inv ((SSet.Truncated.cosk n).map ((skAdj n).unit.app X)) =
    inv ((SSet.Truncated.sk n).map ((coskAdj n).counit.app X)) ≫
      (skAdj n).counit.app ((SSet.Truncated.cosk n).obj X) := by
  obtain ⟨a, b⟩ := square (SimplexCategory.Truncated.inclusion n).op (Type u) X
  exact a.symm.trans b

theorem transpose (X Y : SSet.{u}) (f : (SSet.sk n).obj X ⟶ Y) :
    (adjunction n).homEquiv X Y f =
      (coskAdj n).homEquiv _ _ ((skAdj n).homEquiv _ _ f) := by
  rw [adjunction, Adjunction.comp_homEquiv]
  rfl

theorem nerve_unit (C : Type u) [Category.{v} C] :
    IsIso ((coskAdj 2).unit.app (nerve C)) :=
  (coskeletal_iff _ _).mp inferInstance

/-- The (n+1)-simplex cannot be n-skeletal. Otherwise its top simplex
would lie in the boundary since the boundary contains all lower simplices. -/
theorem sharp : ¬ Skeletal n (Δ[n + 1] : SSet.{u}) := by
  intro hx
  let T := SSet.truncation.{u} n
  let j := (boundary.{u} (n + 1)).ι
  have h (d) : IsIso ((T.map j).app d) := by
    apply (isIso_iff_bijective _).2
    constructor
    · exact Subtype.val_injective
    · intro x
      refine ⟨⟨x, ?_⟩, rfl⟩
      obtain ⟨⟨⟨m⟩, hm⟩⟩ := d
      change m ≤ n at hm
      change x ∈ (boundary (n + 1)).obj (op ⦋m⦌)
      rw [boundary_obj_eq_univ m (n + 1) (by omega)]
      trivial
  let _ := NatIso.isIso_of_isIso_app (T.map j)
  have : IsIso ((SSet.sk n).map j) :=
    inferInstanceAs (IsIso ((SSet.Truncated.sk n).map (T.map j)))
  have := (skeletal_iff _ _).mp hx
  let s := inv ((skAdj n).counit.app (Δ[n + 1] : SSet.{u})) ≫
    inv ((SSet.sk n).map j) ≫ (skAdj n).counit.app (∂Δ[n + 1] : SSet.{u})
  have eq : s ≫ j = 𝟙 _ := by
    dsimp only [s]
    have hj := (skAdj n).counit.naturality j
    rw [Functor.id_map] at hj
    rw [Category.assoc, Category.assoc, ← hj]
    change _ ≫ inv ((SSet.sk n).map j) ≫ (SSet.sk n).map j ≫ _ = _
    rw [IsIso.inv_hom_id_assoc, IsIso.inv_hom_id]
  let x := stdSimplex.objMk.{u} (m := op ⦋n + 1⦌) .id
  have ee : s.app (op ⦋n + 1⦌) ≫ j.app _ = 𝟙 _ := congr_app eq _
  have he : (s.app _ x).val = x := by
    have h' := ConcreteCategory.congr_hom ee x
    exact h'
  apply stdSimplex.notMem_boundary.{u} (n + 1)
  change x ∈ (boundary (n + 1)).obj _
  rw [← he]
  exact (s.app _ x).property

end LeanFormalizations.SkeletonCoskeletonTests
