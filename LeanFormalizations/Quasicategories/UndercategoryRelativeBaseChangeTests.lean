module

import LeanFormalizations.Quasicategories.CoherentCylinder
import LeanFormalizations.Quasicategories.UndercategoryRelativeBaseChange
import LeanFormalizations.Quasicategories.UndercategoryRelativeTrivialFibration

open CategoryTheory Limits MorphismProperty MonoidalCategory SSet
open scoped Simplicial

namespace LeanFormalizations.Quasicategories

noncomputable section

private abbrev I : SSet.{0} := Δ[1]
private abbrev K : SSet.{0} := Δ[0]
private abbrev J : SSet.{0} := simplicialJoin K K

private abbrev edge : J ⟶ I := (simplicialJoinStdIso 0 0).hom
private abbrev zero : K ⟶ I := stdSimplex.δ (1 : Fin 2)
private abbrev one : K ⟶ I := stdSimplex.δ (0 : Fin 2)

private theorem zero_ne_one : zero ≠ one := by
  intro h
  rw [zero, one, stdSimplex.δ_one_eq_const, stdSimplex.δ_zero_eq_const] at h
  exact Fin.zero_ne_one (stdSimplex.obj₀Equiv.symm.injective
    (by simpa only [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv h))

private theorem edge_zero : simplicialJoinInl K K ≫ edge = zero := by
  rw [edge, simplicialJoinStdIso_inl, zero, stdSimplex.δ_one_eq_const]
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_map, SSet.yonedaEquiv_const]
  apply SSet.stdSimplex.ext
  intro i
  fin_cases i
  change (AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌).toOrderHom 0 = 0
  rw [AugmentedSimplexCategory.inl'_eval]
  exact Fin.ext rfl

private theorem edge_one : simplicialJoinInr K K ≫ edge = one := by
  rw [edge, simplicialJoinStdIso_inr, one, stdSimplex.δ_zero_eq_const]
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_map, SSet.yonedaEquiv_const]
  apply SSet.stdSimplex.ext
  intro i
  fin_cases i
  change (AugmentedSimplexCategory.inr' ⦋0⦌ ⦋0⦌).toOrderHom 0 = 1
  rw [AugmentedSimplexCategory.inr'_eval]
  exact Fin.ext rfl

private abbrev base : I ⨯ I ⟶ I := Limits.prod.fst
private abbrev projection : I ⊗ coherentIso ⟶ I := CartesianMonoidalCategory.fst _ _

private theorem base_not_mono : ¬ Mono base := by
  intro h
  let : Mono base := h
  have eq : Limits.prod.lift zero zero = Limits.prod.lift zero one :=
    (cancel_mono base).1 (by simp [base])
  exact zero_ne_one (by simpa using congrArg (· ≫ Limits.prod.snd) eq)

private abbrev baseCone : J ⟶ I ⨯ I := Limits.prod.lift edge edge
private abbrev totalCone : J ⟶ I ⊗ coherentIso :=
  CartesianMonoidalCategory.lift edge (SSet.const coherentIso.x₀)

private def cone : J ⟶ pullback projection base :=
  pullback.lift totalCone baseCone (by simp [projection, base, totalCone, baseCone])

private theorem cone_to_base :
    cone ≫ pullback.fst projection base ≫ projection = edge := by
  rw [← Category.assoc, cone, pullback.lift_fst, totalCone, projection,
    CartesianMonoidalCategory.lift_fst]

-- The projected cone is the nondegenerate edge, so the test is not confined
-- to diagrams whose endpoints become equal in the old base.
example :
    simplicialJoinInl K K ≫ cone ≫ pullback.fst projection base ≫ projection ≠
      simplicialJoinInr K K ≫ cone ≫ pullback.fst projection base ≫ projection := by
  rw [cone_to_base, edge_zero, edge_one]
  exact zero_ne_one

-- Pull back a coherent cylinder projection along a projection that is not mono.
example : ¬ Mono base ∧
    SSet.InnerFibration (pullback.snd projection base) ∧
    (monomorphisms SSet.{0}).rlp
      (joinExtensionsRelativeComparison (simplicialJoinInl K K) cone
        (pullback.snd projection base)) := by
  have hp := coherentIso.rlp_cylinder_fst I
  let : SSet.InnerFibration projection :=
    (SSet.innerFibration_iff _).2
      (MorphismProperty.antitone_rlp SSet.innerHornInclusions_le_monomorphisms _ hp)
  have hm : Mono (simplicialJoinInl K K ≫ edge) := by
    rw [edge_zero]
    infer_instance
  let : Mono (simplicialJoinInl K K) := mono_of_mono _ edge
  exact ⟨base_not_mono, relativeColimit_of_isPullback
    (IsPullback.of_hasPullback projection base) cone
    (rlp_monomorphisms_joinExtensionsRelativeComparison_of_rlp_monomorphisms
      _ _ projection hp)⟩

end

end LeanFormalizations.Quasicategories
