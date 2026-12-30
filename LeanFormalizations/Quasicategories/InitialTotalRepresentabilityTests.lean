module

import LeanFormalizations.Quasicategories.InitialTotalRepresentability
import LeanFormalizations.Quasicategories.PointUndercategoryLeftFibration
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# The represented family of arrows out of zero

The identity of the family represents it. Choosing instead its element over
one yields a normalized family map which misses the identity over zero.
-/

open CategoryTheory Limits Opposite SSet
open scoped Simplicial

namespace LeanFormalizations.Quasicategories.InitialTotal.Regression

noncomputable section

private abbrev I := (Δ[1] : SSet.{0})
private abbrev pt := (Δ[0] : SSet.{0})
private abbrev z := stdSimplex.obj₀Equiv.symm (0 : Fin 2)
private abbrev t := stdSimplex.obj₀Equiv.symm (1 : Fin 2)
private abbrev base (a : I _⦋0⦌) := (SSet.const a : pt ⟶ I)
private abbrev arrows (a : I _⦋0⦌) := joinExtensions (base a)
private abbrev q (a : I _⦋0⦌) := joinExtensionsProjection (base a)
private abbrev p := q z

private instance : I.Quasicategory := by
  let e := stdSimplex.isoNerve.{0} 1
  constructor
  intro n i f h h'
  obtain ⟨σ, hσ⟩ := Quasicategory.hornFilling h h' (f ≫ e.hom)
  exact ⟨σ ≫ e.inv, by rw [← Category.assoc, ← hσ]; simp⟩

private theorem hp : leftFibrations p := leftFibrations_joinExtensionsProjection_point _

-- In the strict fiber over zero the identity gives an actual point.
private def atZero : pt ⟶ pullback p (base z) :=
  pullback.lift (SSet.const (pointUndercategoryIdentity z)) (𝟙 _) (by
    rw [Category.id_comp, SSet.const_comp, joinExtensionsProjection_app_identity])

private theorem correct :
    ∀ b : I _⦋0⦌, HasSimplicialHomotopyInverse
      (kanPullbackMapOver (𝟙 (arrows z)) (Category.id_comp p) (base b)) :=
  (isInitial_iff_fiberwise p hp z (𝟙 _) (Category.id_comp p)).1
    (isInitial_pointUndercategoryIdentity z)

/-- Any proposed inverse over zero would give an actual arrow from 1 to 0. -/
private theorem missing (k : pullback p (base z) ⟶ pullback (q t) (base z)) : False := by
  let j := atZero ≫ k ≫ pullback.fst (q t) (base z)
  have e : j ≫ q t = base z := by
    dsimp only [j]
    rw [Category.assoc, Category.assoc, pullback.condition]
    simp only [base, SSet.comp_const]
  let v := SSet.yonedaEquiv j
  let r := joinExtensionsSimplexEquiv (base t) ⦋0⦌ v
  have hv : simplicialJoinInr Δ[0] Δ[0] ≫ r.val = base z := by
    apply SSet.yonedaEquiv.injective
    change (q t).app (op ⦋0⦌) (SSet.yonedaEquiv j) = _
    rw [← SSet.yonedaEquiv_comp, e]
  let edge := (simplicialJoinStdIso 0 0).inv ≫ r.val
  have hs : stdSimplex.δ (1 : Fin 2) ≫ edge = base t := by
    dsimp only [edge]
    rw [← simplicialJoinStdIso_zero_zero_inl, Category.assoc, Iso.hom_inv_id_assoc]
    exact r.property
  have ht : stdSimplex.δ (0 : Fin 2) ≫ edge = base z := by
    dsimp only [edge]
    rw [← simplicialJoinStdIso_zero_zero_inr, Category.assoc, Iso.hom_inv_id_assoc, hv]
  let a := SSet.yonedaEquiv edge
  have ha : SSet.yonedaEquiv.symm a = edge := Equiv.symm_apply_apply _ _
  rw [← ha, stdSimplex.δ_comp_yonedaEquiv_symm] at hs ht
  have s₀ := congrArg stdSimplex.obj₀Equiv (congrArg SSet.yonedaEquiv hs)
  have s₁ := congrArg stdSimplex.obj₀Equiv (congrArg SSet.yonedaEquiv ht)
  rw [Equiv.apply_symm_apply, base, SSet.yonedaEquiv_const, t, Equiv.apply_symm_apply] at s₀
  rw [Equiv.apply_symm_apply, base, SSet.yonedaEquiv_const, z, Equiv.apply_symm_apply] at s₁
  have hm := stdSimplex.monotone_apply a (show (0 : Fin 2) ≤ 1 by decide)
  change a 0 = 1 at s₀
  change a 1 = 0 at s₁
  change a 0 ≤ a 1 at hm
  rw [s₀, s₁] at hm
  exact (show ¬(1 : Fin 2) ≤ 0 by decide) hm

private theorem wrong :
    ∃ (f : arrows t ⟶ arrows z) (w : f ≫ p = q t),
      f.app (op ⦋0⦌) (pointUndercategoryIdentity t) =
        (joinExtensionsSimplexEquiv (base z) ⦋0⦌).symm
          ⟨(simplicialJoinStdIso 0 0).hom, by
            rw [simplicialJoinStdIso_zero_zero_inl, stdSimplex.δ_one_eq_const]⟩ ∧
      ¬HasSimplicialHomotopyInverse (kanPullbackMapOver f w (base z)) ∧
      ¬IsInitial (arrows z) (f.app (op ⦋0⦌) (pointUndercategoryIdentity t)) := by
  let y : (arrows z) _⦋0⦌ := (joinExtensionsSimplexEquiv (base z) ⦋0⦌).symm
    ⟨(simplicialJoinStdIso 0 0).hom, by
      rw [simplicialJoinStdIso_zero_zero_inl, stdSimplex.δ_one_eq_const]⟩
  have hy : p.app (op ⦋0⦌) y = t := by
    change SSet.yonedaEquiv (simplicialJoinInr Δ[0] Δ[0] ≫
      (simplicialJoinStdIso 0 0).hom) = _
    rw [simplicialJoinStdIso_zero_zero_inr, stdSimplex.δ_zero_eq_const, SSet.yonedaEquiv_const]
  have e := exists_normalized p hp y
  dsimp only at e
  rw [hy] at e
  obtain ⟨f, w, hw⟩ := e
  have bad : ¬HasSimplicialHomotopyInverse (kanPullbackMapOver f w (base z)) :=
    fun ⟨k, _⟩ ↦ missing k
  exact ⟨f, w, hw, bad, fun hi ↦ bad ((isInitial_iff_fiberwise p hp t f w).1 hi z)⟩

#print axioms isInitial_iff_fiberwise
#print axioms exists_normalized
#print axioms representable_iff_has_initial_total
#print axioms correct
#print axioms wrong

end

end LeanFormalizations.Quasicategories.InitialTotal.Regression
