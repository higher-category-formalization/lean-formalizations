module

import LeanFormalizations.Quasicategories.InternalHomPrecompositionHomotopy

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite
open scoped Simplicial

namespace LeanFormalizations.Quasicategories.InternalHomPrecompositionHomotopyTests

private abbrev P : SSet.{0} := Δ[0]
private abbrev I : SSet.{0} := Δ[1]
private abbrev a : P ⟶ I := SSet.const (SSet.stdSimplex.obj₀Equiv.symm 0)
private abbrev b : P ⟶ I := SSet.const (SSet.stdSimplex.obj₀Equiv.symm 1)

private theorem a_ne_b : a ≠ b := by
  intro h
  have h' := congrArg (fun p : P ⟶ I =>
    p.app (op ⦋0⦌) (SSet.stdSimplex.obj₀Equiv.symm 0)) h
  have h'' : SSet.stdSimplex.obj₀Equiv.symm (0 : Fin 2) =
      SSet.stdSimplex.obj₀Equiv.symm (1 : Fin 2) := by
    simpa [a, b, SSet.const, SimplexCategory.const_eq_id] using h'
  exact (by decide : (0 : Fin 2) ≠ 1) (SSet.stdSimplex.obj₀Equiv.symm.injective h'')

-- An actual nonconstant homotopy between the two distinct vertex maps.
private noncomputable def movingH : SSet.Homotopy a b := by
  refine { h := snd _ _, h₀ := SSet.ι₀_snd _, h₁ := SSet.ι₁_snd _, rel := ?_ }
  ext n x
  exact False.elim x.1.property

-- The two actual induced precomposition maps are not identified. Test
-- against the vertex of Hom(I,I) represented by the identity of I.
private theorem precomp_ne :
    (MonoidalClosed.pre a).app I ≠ (MonoidalClosed.pre b).app I := by
  intro h
  have h' := congrArg (fun p : (ihom I).obj I ⟶ (ihom P).obj I =>
    MonoidalClosed.curry (ρ_ I).hom ≫ p) h
  rw [MonoidalClosed.curry_pre_app, MonoidalClosed.curry_pre_app] at h'
  have he := MonoidalClosed.curry_injective h'
  rw [rightUnitor_naturality, rightUnitor_naturality] at he
  exact a_ne_b ((cancel_epi (ρ_ P).hom).mp he)

-- Both actual specified endpoint restrictions.
example :
    SSet.ι₀ ≫ internalHomPrecompositionCylinder movingH.h I =
      (MonoidalClosed.pre a).app I :=
  internalHomPrecompositionCylinder_zero movingH.h a movingH.h₀ I

example :
    SSet.ι₁ ≫ internalHomPrecompositionCylinder movingH.h I =
      (MonoidalClosed.pre b).app I :=
  internalHomPrecompositionCylinder_one movingH.h b movingH.h₁ I

-- Genuine moving control: the actual induced cylinder's endpoints differ.
example :
    SSet.ι₀ ≫ internalHomPrecompositionCylinder movingH.h I ≠
      SSet.ι₁ ≫ internalHomPrecompositionCylinder movingH.h I := by
  rw [internalHomPrecompositionCylinder_zero movingH.h a movingH.h₀ I,
    internalHomPrecompositionCylinder_one movingH.h b movingH.h₁ I]
  exact precomp_ne

-- The uncurried cylinder uses the actual original interval projection,
-- not an arbitrary homotopy selected between the endpoints.
example :
    MonoidalClosed.uncurry (internalHomPrecompositionCylinder movingH.h I) =
      precompositionIntervalShuffle P ((ihom I).obj I) ≫
        movingH.h ▷ ((ihom I).obj I) ≫ (ihom.ev I).app I :=
  internalHomPrecompositionCylinder_uncurry movingH.h I

-- Original all-X result applied to the same moving cylinder.
example :
    ∃ T : (ihom I).obj I ⊗ Δ[1] ⟶ (ihom P).obj I,
      SSet.ι₀ ≫ T = (MonoidalClosed.pre a).app I ∧
      SSet.ι₁ ≫ T = (MonoidalClosed.pre b).app I :=
  internalHomPrecomposition_homotopy movingH I


-- The original left-hand interval convention, with actual endpoint maps.
private noncomputable def leftMovingH : I ⊗ P ⟶ I := fst _ _

private theorem leftMovingH_zero : precompositionLeftEndpoint P 0 ≫ leftMovingH = a :=
  CartesianMonoidalCategory.lift_fst _ _

private theorem leftMovingH_one : precompositionLeftEndpoint P 1 ≫ leftMovingH = b :=
  CartesianMonoidalCategory.lift_fst _ _

-- The actual specified input H and two actual left endpoint readbacks.
example :
    precompositionLeftEndpoint ((ihom I).obj I) 0 ≫
      leftInternalHomPrecompositionCylinder leftMovingH I = (MonoidalClosed.pre a).app I :=
  leftInternalHomPrecompositionCylinder_zero leftMovingH a leftMovingH_zero I

example :
    precompositionLeftEndpoint ((ihom I).obj I) 1 ≫
      leftInternalHomPrecompositionCylinder leftMovingH I = (MonoidalClosed.pre b).app I :=
  leftInternalHomPrecompositionCylinder_one leftMovingH b leftMovingH_one I

-- The supplied left cylinder actually has distinct endpoint maps on Hom.
example :
    precompositionLeftEndpoint ((ihom I).obj I) 0 ≫
      leftInternalHomPrecompositionCylinder leftMovingH I ≠
    precompositionLeftEndpoint ((ihom I).obj I) 1 ≫
      leftInternalHomPrecompositionCylinder leftMovingH I := by
  rw [leftInternalHomPrecompositionCylinder_zero leftMovingH a leftMovingH_zero I,
    leftInternalHomPrecompositionCylinder_one leftMovingH b leftMovingH_one I]
  exact precomp_ne

-- Literal definition via the two actual swaps, preserving the supplied H.
example :
    leftInternalHomPrecompositionCylinder leftMovingH I =
      precompositionCartesianSwap I ((ihom I).obj I) ≫
        internalHomPrecompositionCylinder (precompositionCartesianSwap P I ≫ leftMovingH) I :=
  rfl

-- The original literal left-cylinder statement with the moving input.
example :
    ∃ T : I ⊗ (ihom I).obj I ⟶ (ihom P).obj I,
      precompositionLeftEndpoint ((ihom I).obj I) 0 ≫ T = (MonoidalClosed.pre a).app I ∧
      precompositionLeftEndpoint ((ihom I).obj I) 1 ≫ T = (MonoidalClosed.pre b).app I :=
  leftInternalHomPrecomposition_homotopy leftMovingH leftMovingH_zero leftMovingH_one I

end LeanFormalizations.Quasicategories.InternalHomPrecompositionHomotopyTests
