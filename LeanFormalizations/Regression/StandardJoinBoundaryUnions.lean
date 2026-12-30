import LeanFormalizations.Quasicategories.StandardJoinBoundaryUnions

/-!
# Regression tests for the three unions of joined subcomplexes

These tests use the public equalities with literal inclusions. They exercise
both empty boundary factors and check the omitted vertex in each block.
-/

open CategoryTheory AugmentedSimplexCategory
open scoped CategoryTheory.Prod Simplicial

universe u

namespace LeanFormalizations.Quasicategories

example :
    SSet.Subcomplex.range
        (simplicialJoinBifunctor.map ((SSet.boundary 0).ι ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
          (simplicialJoinStdIso 0 0).hom) ⊔
      SSet.Subcomplex.range
        (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ (SSet.boundary 0).ι) ≫
          (simplicialJoinStdIso 0 0).hom) =
      SSet.boundary 1 :=
  simplicialJoinStd_boundary_boundary 0 0

example :
    SSet.Subcomplex.range
        (simplicialJoinBifunctor.map ((SSet.horn 1 0).ι ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
          (simplicialJoinStdIso 1 0).hom) ⊔
      SSet.Subcomplex.range
        (simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ (SSet.boundary 0).ι) ≫
          (simplicialJoinStdIso 1 0).hom) =
      SSet.horn 2 0 := by
  have hk : (inl' ⦋1⦌ ⦋0⦌).toOrderHom (0 : Fin 2) = (0 : Fin 3) := by
    apply Fin.ext
    rw [inl'_eval]
    rfl
  simpa only [hk] using simplicialJoinStd_horn_boundary.{u} (n := 0) (0 : Fin 2)

example :
    SSet.Subcomplex.range
        (simplicialJoinBifunctor.map ((SSet.boundary 0).ι ×ₘ 𝟙 (Δ[1] : SSet.{u})) ≫
          (simplicialJoinStdIso 0 1).hom) ⊔
      SSet.Subcomplex.range
        (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ (SSet.horn 1 1).ι) ≫
          (simplicialJoinStdIso 0 1).hom) =
      SSet.horn 2 2 := by
  have hk : (inr' ⦋0⦌ ⦋1⦌).toOrderHom (1 : Fin 2) = (2 : Fin 3) := by
    apply Fin.ext
    rw [inr'_eval]
    rfl
  simpa only [hk] using simplicialJoinStd_boundary_horn.{u} (m := 0) (1 : Fin 2)

example :
    SSet.Subcomplex.range
        (simplicialJoinBifunctor.map ((SSet.horn 2 1).ι ×ₘ 𝟙 (Δ[3] : SSet.{u})) ≫
          (simplicialJoinStdIso 2 3).hom) ⊔
      SSet.Subcomplex.range
        (simplicialJoinBifunctor.map (𝟙 (Δ[2] : SSet.{u}) ×ₘ (SSet.boundary 3).ι) ≫
          (simplicialJoinStdIso 2 3).hom) =
      SSet.horn 6 1 := by
  have hk : (inl' ⦋2⦌ ⦋3⦌).toOrderHom (1 : Fin 3) = (1 : Fin 7) := by
    apply Fin.ext
    rw [inl'_eval]
    rfl
  simpa only [hk] using simplicialJoinStd_horn_boundary.{u} (n := 3) (1 : Fin 3)

example :
    SSet.Subcomplex.range
        (simplicialJoinBifunctor.map ((SSet.boundary 2).ι ×ₘ 𝟙 (Δ[3] : SSet.{u})) ≫
          (simplicialJoinStdIso 2 3).hom) ⊔
      SSet.Subcomplex.range
        (simplicialJoinBifunctor.map (𝟙 (Δ[2] : SSet.{u}) ×ₘ (SSet.horn 3 1).ι) ≫
          (simplicialJoinStdIso 2 3).hom) =
      SSet.horn 6 4 := by
  have hk : (inr' ⦋2⦌ ⦋3⦌).toOrderHom (1 : Fin 4) = (4 : Fin 7) := by
    apply Fin.ext
    rw [inr'_eval]
    rfl
  simpa only [hk] using simplicialJoinStd_boundary_horn.{u} (m := 2) (1 : Fin 4)

end LeanFormalizations.Quasicategories
