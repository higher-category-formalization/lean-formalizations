module

import LeanFormalizations.Quasicategories.JoinEndpointAdjunction
import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial CategoryTheory.Prod

namespace LeanFormalizations.Quasicategories.JoinEndpointTests

open SSet JoinEndpoint
noncomputable section

private abbrev I := (Δ[1] : SSet.{0})
private abbrev e₀ : (Δ[0] : SSet.{0}) ⟶ I := stdSimplex.δ (1 : Fin 2)
private abbrev e₁ : (Δ[0] : SSet.{0}) ⟶ I := stdSimplex.δ (0 : Fin 2)
private abbrev square : Over I := Over.mk (snd I I)
private abbrev D : SSet.{0} × SSet.{0} := (I, I)
private abbrev lower : pullback square.hom e₀ ⟶ I := pullback.fst _ _ ≫ fst I I
private abbrev upper : pullback square.hom e₁ ⟶ I := pullback.fst _ _ ≫ fst I I
private abbrev flat : pullback square.hom e₁ ⟶ I := SSet.const (stdSimplex.obj₀Equiv.symm 0)
private abbrev graded (g : pullback square.hom e₁ ⟶ I) : square ⟶ joinOver.obj D :=
  (adjunction.homEquiv square D) (lower ×ₘ g)
private abbrev extension (g : pullback square.hom e₁ ⟶ I) : I ⊗ I ⟶ simplicialJoin I I := (graded g).left
private abbrev diag : I ⟶ I ⊗ I := lift (𝟙 I) (𝟙 I)

private def lo : I ⟶ pullback square.hom e₀ :=
  pullback.lift SSet.ι₀ (stdSimplex.isTerminalObj₀.from I) (by
    change SSet.ι₀ ≫ snd I I = _ ≫ e₀
    rw [SSet.ι₀_snd, show e₀ = _ from stdSimplex.δ_one_eq_const, SSet.comp_const])
private def hi : I ⟶ pullback square.hom e₁ :=
  pullback.lift SSet.ι₁ (stdSimplex.isTerminalObj₀.from I) (by
    change SSet.ι₁ ≫ snd I I = _ ≫ e₁
    rw [SSet.ι₁_snd, show e₁ = _ from stdSimplex.δ_zero_eq_const, SSet.comp_const])

private theorem lowerEdge (g : pullback square.hom e₁ ⟶ I) :
    SSet.ι₀ ≫ extension g = simplicialJoinInl I I := by
  have eq := congrArg (lo ≫ ·) (adjunction_homEquiv_inl square D (lower ×ₘ g))
  change lo ≫ pullback.fst square.hom e₀ ≫ extension g = lo ≫ lower ≫ simplicialJoinInl I I at eq
  simpa only [lo, lower, pullback.lift_fst_assoc, Category.assoc, SSet.ι₀_fst_assoc] using eq

private theorem upperEdge (g : pullback square.hom e₁ ⟶ I) :
    SSet.ι₁ ≫ extension g = hi ≫ g ≫ simplicialJoinInr I I := by
  have h : pullback.fst square.hom e₁ ≫ extension g = g ≫ simplicialJoinInr I I :=
    adjunction_homEquiv_inr square D (lower ×ₘ g)
  have q : hi ≫ pullback.fst square.hom e₁ = SSet.ι₁ := pullback.lift_fst _ _ _
  exact (congrArg (· ≫ extension g) q.symm).trans ((Category.assoc _ _ _).trans (congrArg (hi ≫ ·) h))

-- Both color classes are nonempty. Hold the entire lower edge fixed and change only
-- the upper label. The diagonal is mixed: its color is the identity, and the change
-- is visible on this diagonal itself, not only after restricting to a pure domain.
example : diag ≫ extension upper ≫ simplicialJoinColor I I = 𝟙 I := by
  rw [show extension upper ≫ simplicialJoinColor I I = square.hom from (graded upper).w]
  exact lift_snd _ _

example : SSet.ι₀ ≫ extension upper = SSet.ι₀ ≫ extension flat ∧
    diag ≫ extension upper ≠ diag ≫ extension flat := by
  refine ⟨(lowerEdge _).trans (lowerEdge _).symm, ?_⟩
  intro e
  have tip : e₁ ≫ diag = e₁ ≫ (SSet.ι₁ : I ⟶ I ⊗ I) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, diag, lift_fst, SSet.ι₁_fst]
    · simp only [Category.assoc, diag, lift_snd, SSet.ι₁_snd, Category.comp_id, SSet.comp_const]
      exact stdSimplex.δ_zero_eq_const
  have edge (g : pullback square.hom e₁ ⟶ I) :
      e₁ ≫ diag ≫ extension g = (e₁ ≫ hi ≫ g) ≫ simplicialJoinInr I I := by
    rw [← Category.assoc, tip, Category.assoc, upperEdge, Category.assoc, Category.assoc]
  have diff := congrArg (e₁ ≫ ·) e
  rw [edge, edge] at diff
  let : Mono (simplicialJoinInr I I) := (isPullback_simplicialJoinInr_color I I).mono_fst_of_mono
  have h := (cancel_mono (simplicialJoinInr I I)).1 diff
  change e₁ ≫ hi ≫ pullback.fst square.hom e₁ ≫ fst I I = _ at h
  rw [hi, pullback.lift_fst_assoc, SSet.ι₁_fst, Category.comp_id] at h
  change e₁ = _ ≫ _ ≫ SSet.const (stdSimplex.obj₀Equiv.symm 0) at h
  rw [SSet.comp_const, SSet.comp_const] at h
  have hh := congrArg (fun a : (Δ[0] : SSet.{0}) ⟶ I ↦ (SSet.yonedaEquiv a) 0) h
  exact (by decide : (1 : Fin 2) ≠ 0) hh

-- No assumption that both fibers are inhabited. The join with empty left side
-- is recovered over the interval from the two inverse pullback comparisons.
example (Y : SSet.{1}) :
    let D' : SSet.{1} × SSet.{1} := (⊥_ SSet.{1}, Y)
    let Q := joinOver.obj D'
    let x := (isPullback_simplicialJoinInl_color D'.1 D'.2).isoPullback.inv
    let y := (isPullback_simplicialJoinInr_color D'.1 D'.2).isoPullback.inv
    (adjunction.homEquiv Q D') (x ×ₘ y) = 𝟙 Q := by
  intro D' Q x y
  apply Over.OverMorphism.ext
  apply (existsUnique_joinMap Q.hom x y).unique
  · exact ⟨((adjunction.homEquiv Q D') (x ×ₘ y)).w,
      adjunction_homEquiv_inl _ _ _, adjunction_homEquiv_inr _ _ _⟩
  · refine ⟨Category.id_comp _, ?_, ?_⟩
    · change _ ≫ 𝟙 _ = _
      rw [Category.comp_id]
      exact (isPullback_simplicialJoinInl_color D'.1 D'.2).isoPullback_inv_fst.symm
    · change _ ≫ 𝟙 _ = _
      rw [Category.comp_id]
      exact (isPullback_simplicialJoinInr_color D'.1 D'.2).isoPullback_inv_fst.symm

#print axioms existsUnique_joinMap
#print axioms hom_ext_of_endpointPullbacks
#print axioms adjunction
#print axioms adjunction_homEquiv_inl
#print axioms adjunction_homEquiv_inr

end
end LeanFormalizations.Quasicategories.JoinEndpointTests
