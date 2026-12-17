module

import LeanFormalizations.Quasicategories.VertexReplacementInnerHorn

/-! The initial and middle vertices of the two-dimensional inner horn. -/

open CategoryTheory Limits Opposite SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

private abbrev hornTwo : (Δ[2] : SSet.{0}).Subcomplex := horn 2 (1 : Fin 3)
private abbrev tail (a : Fin 3) : (Δ[2] : SSet.{0}).Subcomplex := simplexTail a

private def hornVertex (a : Fin 3) : hornTwo.toSSet _⦋0⦌ :=
  ⟨stdSimplex.obj₀Equiv.symm a, by simp⟩

private def isPointedReplacement (a : Fin 3) : Prop :=
  ∃ j : (Δ[0] : SSet.{0}) ⟶ pullback (tail a).ι hornTwo.ι,
    leftAnodyneExtensions j ∧ j ≫ pullback.fst _ _ = simplexTailPoint a ∧
      j ≫ pullback.snd _ _ = SSet.const (hornVertex a)

private theorem replacement (a : Fin 3) : isPointedReplacement a := by
  obtain ⟨j, hj, htail, hhorn⟩ :=
    exists_leftAnodyneExtensions_simplexTailPoint_pullback_innerHorn (1 : Fin 3) a
      (by decide) (by decide)
  refine ⟨j, hj, htail, (cancel_mono hornTwo.ι).1 ?_⟩
  rw [Category.assoc, hhorn, SSet.const_comp]
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_const]
  rfl

example : isPointedReplacement 0 := replacement 0

example : isPointedReplacement 1 := replacement 1

-- The middle-vertex tail contains the actual nondegenerate edge 1 → 2.
example : ∃ e : (Δ[1] : SSet.{0}) ⟶ (tail 1).toSSet,
    e ≫ (tail 1).ι = stdSimplex.δ (0 : Fin 3) := by
  have hTail : tail 1 = stdSimplex.face ({0}ᶜ : Finset (Fin 3)) := by
    change stdSimplex.face (Finset.univ.filter ((1 : Fin 3) ≤ ·)) = _
    exact congrArg stdSimplex.face (by decide)
  rw [hTail]
  exact ⟨(stdSimplex.faceSingletonComplIso (0 : Fin 3)).hom,
    stdSimplex.faceSingletonComplIso_hom_ι 0⟩
