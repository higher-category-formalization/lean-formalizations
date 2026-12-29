module

import RiehlVerity.Quasicategories.FatJoinNormalForm

open CategoryTheory Limits MonoidalCategory Opposite SSet
open scoped Simplicial

namespace LeanFormalizations.FatJoinNormalFormTests

open Quasicategories

noncomputable section

private abbrev I := (Δ[1] : SSet.{0})
private def edge : I _⦋1⦌ := stdSimplex.objMk (OrderHom.id)

private theorem mixed_injective (x y x' y' : I _⦋1⦌)
    (h : (fatJoinCylinder I I).app _ ((x, y), edge) =
      (fatJoinCylinder I I).app _ ((x', y'), edge)) : x = x' ∧ y = y' := by
  have he : Function.Surjective edge := fun i ↦ ⟨i, rfl⟩
  have e := congrArg (fatJoinDegreeEquiv I I 1) h
  rw [fatJoinDegreeEquiv_mixed _ _ _ _ he, fatJoinDegreeEquiv_mixed _ _ _ _ he] at e
  simpa using e

private theorem faces (x y : I _⦋1⦌) :
    let z := (fatJoinCylinder I I).app _ ((x, y), edge)
    fatJoinDegreeEquiv I I 0 ((fatJoin I I).δ 1 z) = .inl (I.δ 1 x) ∧
    fatJoinDegreeEquiv I I 0 ((fatJoin I I).δ 0 z) = .inr (.inr (I.δ 0 y)) := by
  have h (t : I _⦋0⦌) : ¬ Function.Surjective t := by
    intro hs
    obtain ⟨a, ha⟩ := hs 0
    obtain ⟨b, hb⟩ := hs 1
    exact (by decide : (0 : Fin 2) ≠ 1) (ha.symm.trans ((congrArg t (show a = b by omega)).trans hb))
  dsimp only
  constructor
  · erw [← SSet.δ_naturality_apply (n := 0)]
    erw [fatJoinDegreeEquiv_cylinder, dite_eq_right (h _)]
    rfl
  · erw [← SSet.δ_naturality_apply (n := 0)]
    erw [fatJoinDegreeEquiv_cylinder, dite_eq_right (h _)]
    rfl

private theorem empty_left (Y : SSet.{0}) (n : ℕ) :
    Function.Surjective ((fatJoinInr (⊥_ SSet.{0}) Y).app (op ⦋n⦌)) := by
  have hi : IsInitial ((⊥_ SSet.{0}).obj (op ⦋n⦌)) :=
    IsInitial.isInitialObj ((evaluation _ (Type 0)).obj (op ⦋n⦌)) _ initialIsInitial
  have h := (Types.initial_iff_empty _).1 ⟨hi⟩
  intro z
  rcases e : fatJoinDegreeEquiv _ _ n z with x | (⟨_, x, _⟩ | y)
  · exact (h.false x).elim
  · exact (h.false x).elim
  · exact ⟨y, (fatJoinDegreeEquiv _ _ n).injective ((fatJoinDegreeEquiv_inr ..).trans e.symm)⟩

end
end LeanFormalizations.FatJoinNormalFormTests
