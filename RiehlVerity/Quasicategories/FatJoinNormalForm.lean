/-
Copyright (c) 2026 The lean-formalizations contributors.
SPDX-License-Identifier: Apache-2.0
-/
module

public import LeanFormalizations.Quasicategories.FatJoinComparison
import LeanFormalizations.CategoryTheory.PresheafCylinderUnions

/-!
# The three types of simplices of a fat join

[Riehl–Verity, Elements, Definitions 4.2.2 and 4.2.4, pp. 105–106](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=119).

We use the existing two pushouts of `FatJoinComparison` and the endpoint
union lemma of `PresheafCylinderUnions`. The new classification descends
through both pushouts, with distinct labels retained on each nonconstant
interval simplex.

Mathlib APIs (Apache-2.0, see LICENSES/Mathlib-Apache-2.0.txt):
* Kim Morrison, Markus Himmel, Bhavik Mehta, Andrew Yang, Emily Riehl and Calle Sönne,
  [pushout cocones](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/PullbackCone.lean#L448).
* Kim Morrison, Joël Riou and Calle Sönne,
  [evaluation of pushouts](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/IsPullback/Basic.lean#L918).
* Joël Riou,
  [coverage of type pushouts](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Types/Pushouts.lean#L264).
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd)
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

noncomputable section

variable (X Y : SSet.{u})

/-- The two ends of the fat join form one pullback over the two vertices. -/
theorem isPullback_fatJoin_endpoints :
    IsPullback (coprod.desc (fatJoinInl X Y) (fatJoinInr X Y))
      (coprod.map (stdSimplex.isTerminalObj₀.from X) (stdSimplex.isTerminalObj₀.from Y))
      (fatJoinProjection X Y) (coprod.desc (stdSimplex.δ (1 : Fin 2)) (stdSimplex.δ 0)) :=
  PresheafCylinder.isPullback_coprod_desc
    (isPullback_fatJoinInl_projection X Y) (isPullback_fatJoinInr_projection X Y)

/-- The two ends of the ordinary join form one pullback over the two vertices. -/
theorem isPullback_simplicialJoin_endpoints :
    IsPullback (coprod.desc (simplicialJoinInl X Y) (simplicialJoinInr X Y))
      (coprod.map (stdSimplex.isTerminalObj₀.from X) (stdSimplex.isTerminalObj₀.from Y))
      (simplicialJoinColor X Y) (coprod.desc (stdSimplex.δ (1 : Fin 2)) (stdSimplex.δ 0)) :=
  PresheafCylinder.isPullback_coprod_desc
    (isPullback_simplicialJoinInl_color X Y) (isPullback_simplicialJoinInr_color X Y)

/-- Elements 4.2.2, with the interval written last. The two successive
gluings exhibit the single pushout of the coproduct of the cylinder ends. -/
theorem isPushout_fatJoin :
    IsPushout (coprod.desc (SSet.ι₀ : X ⊗ Y ⟶ _) SSet.ι₁) (coprod.map (fst X Y) (snd X Y))
      (fatJoinCylinder X Y) (coprod.desc (fatJoinInl X Y) (fatJoinInr X Y)) := by
  refine ⟨⟨?_⟩, ⟨PushoutCocone.IsColimit.mk _ (fun s ↦
    fatJoin.desc (coprod.inl ≫ s.inr) s.inl (coprod.inr ≫ s.inr) ?_ ?_) ?_ ?_ ?_⟩⟩
  · apply coprod.hom_ext <;> simp [ι₀_fatJoinCylinder, ι₁_fatJoinCylinder]
  · simpa using congrArg (coprod.inl ≫ ·) s.condition
  · simpa using congrArg (coprod.inr ≫ ·) s.condition
  · intro s
    exact fatJoin.cylinder_desc ..
  · intro s
    apply coprod.hom_ext <;> simp
  · intro s m hc he
    apply fatJoin.hom_ext
    · simpa using congrArg (coprod.inl ≫ ·) he
    · simpa using hc
    · simpa using congrArg (coprod.inr ≫ ·) he

variable (n : ℕ)

private abbrev Pieces :=
  X _⦋n⦌ ⊕ (({t : (Δ[1] : SSet.{u}) _⦋n⦌ // Function.Surjective t} ×
    X _⦋n⦌ × Y _⦋n⦌) ⊕ Y _⦋n⦌)

private def assemble : Pieces X Y n → fatJoin X Y _⦋n⦌
  | .inl x => (fatJoinInl X Y).app _ x
  | .inr (.inl (t, x, y)) => (fatJoinCylinder X Y).app _ ((x, y), t.val)
  | .inr (.inr y) => (fatJoinInr X Y).app _ y

private def classify (p : ((X ⊗ Y) ⊗ Δ[1]) _⦋n⦌) : Pieces X Y n := by
  classical
  exact if h : Function.Surjective p.2 then .inr (.inl (⟨p.2, h⟩, p.1))
    else if p.2 0 = 0 then .inl p.1.1 else .inr (.inr p.1.2)

private theorem classify_zero (p : (X ⊗ Y) _⦋n⦌) :
    classify X Y n (SSet.ι₀.app _ p) = .inl p.1 := by
  have h : ¬ Function.Surjective (SSet.ι₀.app _ p).2 := by
    intro hs
    obtain ⟨i, hi⟩ := hs 1
    exact (by decide : (0 : Fin 2) ≠ 1) hi
  rw [classify, dite_eq_right h]
  rfl

private theorem classify_one (p : (X ⊗ Y) _⦋n⦌) :
    classify X Y n (SSet.ι₁.app _ p) = .inr (.inr p.2) := by
  have h : ¬ Function.Surjective (SSet.ι₁.app _ p).2 := by
    intro hs
    obtain ⟨i, hi⟩ := hs 0
    exact (by decide : (1 : Fin 2) ≠ 0) hi
  rw [classify, dite_eq_right h]
  rfl

private theorem assemble_classify (p : ((X ⊗ Y) ⊗ Δ[1]) _⦋n⦌) :
    assemble X Y n (classify X Y n p) = (fatJoinCylinder X Y).app _ p := by
  by_cases h : Function.Surjective p.2
  · rw [classify, dite_eq_left h]
    rfl
  have hc (i : Fin (n + 1)) : p.2 i = p.2 0 := by
    by_contra ne
    apply h
    intro j
    by_cases e : p.2 i = j
    · exact ⟨i, e⟩
    exact ⟨0, by omega⟩
  by_cases hz : p.2 0 = 0
  · have hp : p = SSet.ι₀.app _ p.1 :=
      Prod.ext rfl (stdSimplex.ext _ _ fun i ↦ (hc i).trans hz)
    rw [hp, classify_zero]
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (ι₀_fatJoinCylinder X Y).symm _) p.1
  · have ho : p.2 0 = 1 := (by decide : ∀ j : Fin 2, j ≠ 0 → j = 1) _ hz
    have hp : p = SSet.ι₁.app _ p.1 :=
      Prod.ext rfl (stdSimplex.ext _ _ fun i ↦ (hc i).trans ho)
    rw [hp, classify_one]
    exact ConcreteCategory.congr_hom
      (NatTrans.congr_app (ι₁_fatJoinCylinder X Y).symm _) p.1

-- Descend the classification through the two evaluated pushouts. No
-- choice of a simplex in either factor is needed, even at the endpoints.
private theorem assemble_bijective : Function.Bijective (assemble X Y n) := by
  have hl := (IsPushout.of_hasPushout (SSet.ι₀ : X ⊗ Y ⟶ _) (fst X Y)).app (op ⦋n⦌)
  have hu := (IsPushout.of_hasPushout (fatJoinUpperEnd X Y) (snd X Y)).app (op ⦋n⦌)
  let c := TypeCat.ofHom (classify X Y n)
  let a : X _⦋n⦌ ⟶ Pieces X Y n := TypeCat.ofHom Sum.inl
  let b : Y _⦋n⦌ ⟶ Pieces X Y n := TypeCat.ofHom fun y ↦ .inr (.inr y)
  have e₀ : (SSet.ι₀ : X ⊗ Y ⟶ _).app (op ⦋n⦌) ≫ c = (fst X Y).app _ ≫ a := by
    ext p
    exact classify_zero X Y n p
  let d := hl.desc c a e₀
  have e₁ : (fatJoinUpperEnd X Y).app (op ⦋n⦌) ≫ d = (snd X Y).app _ ≫ b := by
    rw [fatJoinUpperEnd, NatTrans.comp_app, Category.assoc, hl.inl_desc]
    ext p
    exact classify_one X Y n p
  let decode := hu.desc d b e₁
  have left : Function.LeftInverse (fun z ↦ decode z) (assemble X Y n) := by
    rintro (x | (⟨⟨t, ht⟩, x, y⟩ | y))
    · exact (ConcreteCategory.congr_hom (hu.inl_desc d b e₁)
        ((pushout.inr SSet.ι₀ (fst X Y)).app _ x)).trans
          (ConcreteCategory.congr_hom (hl.inr_desc c a e₀) x)
    · let p : ((X ⊗ Y) ⊗ Δ[1]) _⦋n⦌ := ((x, y), t)
      have hp : Function.Surjective p.2 := ht
      have hc : classify X Y n p = .inr (.inl (⟨t, ht⟩, x, y)) := by
        rw [classify, dite_eq_left hp]
      exact (ConcreteCategory.congr_hom (hu.inl_desc d b e₁)
        ((pushout.inl SSet.ι₀ (fst X Y)).app _ p)).trans
          ((ConcreteCategory.congr_hom (hl.inl_desc c a e₀) p).trans hc)
    · exact ConcreteCategory.congr_hom (hu.inr_desc d b e₁) y
  refine ⟨left.injective, fun z ↦ ?_⟩
  obtain ⟨p, rfl⟩ | ⟨y, rfl⟩ := Types.eq_or_eq_of_isPushout hu z
  · obtain ⟨p, rfl⟩ | ⟨x, rfl⟩ := Types.eq_or_eq_of_isPushout hl p
    · exact ⟨_, assemble_classify X Y n p⟩
    · exact ⟨.inl x, rfl⟩
  · exact ⟨.inr (.inr y), rfl⟩

/-- Elements 4.2.2. The middle summands are indexed by all monotone
surjections onto the interval. Each carries the entire pair of simplices. -/
def fatJoinDegreeEquiv :
    fatJoin X Y _⦋n⦌ ≃ X _⦋n⦌ ⊕ (({t : (Δ[1] : SSet.{u}) _⦋n⦌ // Function.Surjective t} ×
      X _⦋n⦌ × Y _⦋n⦌) ⊕ Y _⦋n⦌) :=
  (Equiv.ofBijective _ (assemble_bijective X Y n)).symm

@[simp]
theorem fatJoinDegreeEquiv_inl (x : X _⦋n⦌) :
    fatJoinDegreeEquiv X Y n ((fatJoinInl X Y).app _ x) = .inl x :=
  (fatJoinDegreeEquiv X Y n).apply_symm_apply (.inl x)

@[simp]
theorem fatJoinDegreeEquiv_inr (y : Y _⦋n⦌) :
    fatJoinDegreeEquiv X Y n ((fatJoinInr X Y).app _ y) = .inr (.inr y) :=
  (fatJoinDegreeEquiv X Y n).apply_symm_apply (.inr (.inr y))

theorem fatJoinDegreeEquiv_mixed (t : (Δ[1] : SSet.{u}) _⦋n⦌) (ht : Function.Surjective t)
    (x : X _⦋n⦌) (y : Y _⦋n⦌) :
    fatJoinDegreeEquiv X Y n ((fatJoinCylinder X Y).app _ ((x, y), t)) =
      .inr (.inl (⟨t, ht⟩, x, y)) :=
  (fatJoinDegreeEquiv X Y n).apply_symm_apply (.inr (.inl (⟨t, ht⟩, x, y)))

/-- A cylinder simplex, including a restriction of a mixed simplex, keeps
both labels precisely when its interval coordinate is still surjective. -/
theorem fatJoinDegreeEquiv_cylinder (p : ((X ⊗ Y) ⊗ Δ[1]) _⦋n⦌) :
    fatJoinDegreeEquiv X Y n ((fatJoinCylinder X Y).app _ p) = by
      classical
      exact if h : Function.Surjective p.2 then .inr (.inl (⟨p.2, h⟩, p.1))
        else if p.2 0 = 0 then .inl p.1.1 else .inr (.inr p.1.2) := by
  rw [← assemble_classify]
  exact (fatJoinDegreeEquiv X Y n).apply_symm_apply (classify X Y n p)

/-- The degreewise description commutes with maps in both factors. -/
theorem fatJoinDegreeEquiv_map {X Y X' Y' : SSet.{u}} (f : X ⟶ X') (g : Y ⟶ Y')
    (z : fatJoin X Y _⦋n⦌) :
    fatJoinDegreeEquiv X' Y' n ((fatJoin.map f g).app _ z) =
      Sum.map (f.app _) (Sum.map (Prod.map id (Prod.map (f.app _) (g.app _))) (g.app _))
        (fatJoinDegreeEquiv X Y n z) := by
  obtain ⟨w, rfl⟩ := (fatJoinDegreeEquiv X Y n).symm.surjective z
  rw [Equiv.apply_symm_apply, ← Equiv.eq_symm_apply]
  rcases w with x | (⟨t, x, y⟩ | y)
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app (fatJoin.inl_map f g) _) x
  · let p : ((X ⊗ Y) ⊗ Δ[1]) _⦋n⦌ := ((x, y), t.val)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (fatJoin.cylinder_map f g) _) p
  · exact ConcreteCategory.congr_hom (NatTrans.congr_app (fatJoin.inr_map f g) _) y

end

end LeanFormalizations.Quasicategories
