module

public import LeanFormalizations.Quasicategories.RightMappingSpaces
public import LeanFormalizations.InfinityCosmos.QuasicategoryInfinityCosmos
public import LeanFormalizations.Quasicategories.OvercategoryRelativeQuasicategory
import LeanFormalizations.Quasicategories.InternalHomPushout
import LeanFormalizations.Quasicategories.FatJoinComparison
import Mathlib.CategoryTheory.Adjunction.Evaluation
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# The strict cone fiber need not be isomorphic to the slice

[Elements, Exercise 4.2.ii](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=122), printed p. 108.
The strict fiber tests extensions from the product of the cone with
the parameter. Joyal's slice instead joins the parameter to the base.
Already over a point, an edge is tested by a square versus a triangle.

Use the object representing Boolean labels on all edges as in
CartesianTriangleChoicesTests. The labels of degenerate edges count:
the square has nine edges, three prescribed, and the triangle has six,
one prescribed. The resulting counts obstruct even an abstract isomorphism
of simplicial sets. They do not obstruct categorical equivalence.

Mathlib [evaluation adjunction](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Adjunction/Evaluation.lean#L88-L111)
by Adam Topaz (copyright 2021),
[currying](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Monoidal/Closed/Basic.lean)
by Kim Morrison, Bhavik Mehta, Daniel Carranza and Joël Riou
(copyright 2020 Kim Morrison),
[finite cardinals](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/SetTheory/Cardinal/Finite.lean)
by Aaron Anderson (copyright 2021). Apache-2.0, see `LICENSES/Mathlib-Apache-2.0.txt`.
-/

@[expose] public section

open CategoryTheory Limits Opposite SSet MonoidalClosed CartesianMonoidalCategory
open scoped MonoidalCategory Simplicial

universe u

namespace LeanFormalizations.Quasicategories.StrictConeFiber

noncomputable section

section Fiber

variable {J A : SSet.{u}} (d : J ⟶ A)

local notation "inc" => simplicialJoinInr Δ[0] J

/-- Strict pullback of precomposition along the base of the cone, at
the point of the exponential corresponding to d. -/
abbrev fiber : SSet.{u} :=
  pullback ((pre inc).app A) (curry (fst J Δ[0] ≫ d))
/-- This restriction is the actual map between the chosen qCat cotensors. -/
theorem restriction (Q : QCat.{u}) :
    ((quasicategoryInfinityCosmos.cotensor (simplicialJoin Δ[0] J) Q).restrict
      (quasicategoryInfinityCosmos.cotensor J Q) inc).hom =
        (pre inc).app Q.obj := by
  exact congrArg (fun f ↦ f.hom) (InfinityCosmos.SimplicialCotensor.quasicategory_restrict inc Q)

/-- The strict fiber is itself a quasicategory. -/
theorem quasicategory [A.Quasicategory] : (fiber d).Quasicategory := by
  have : Mono inc := (isPullback_simplicialJoinInr_color Δ[0] J).mono_fst_of_mono
  have hi : InnerFibration ((pre inc).app A) :=
    ((quasicategoryIsofibrations_iff _).mp (quasicategoryIsofibrations_pre_of_mono inc A)).1
  have : (Δ[0] : SSet.{u}).Quasicategory :=
    (quasicategory_iff_of_isTerminal (𝟙 _) stdSimplex.isTerminalObj₀).mpr
      ⟨innerFibrations.of_isIso _⟩
  have : InnerFibration (pullback.snd ((pre inc).app A) (curry (fst J Δ[0] ≫ d))) :=
    ⟨innerFibrations.of_isPullback (IsPullback.of_hasPullback _ _) hi.1⟩
  exact quasicategory_of_innerFibration (pullback.snd ((pre inc).app A) (curry (fst J Δ[0] ≫ d)))

variable {T U : SSet.{u}}

/-- Currying takes the fixed base condition to literal extension. -/
theorem fixed (p : T ⟶ (ihom (simplicialJoin Δ[0] J)).obj A) :
    p ≫ (pre inc).app A = stdSimplex.isTerminalObj₀.from T ≫ curry (fst J Δ[0] ≫ d) ↔
      inc ▷ T ≫ uncurry p = fst J T ≫ d := by
  rw [← uncurry_injective.eq_iff, uncurry_pre_app, uncurry_natural_left, uncurry_curry,
    whiskerLeft_fst_assoc]

/-- Families in the fiber are extensions on a product, with the entire base fixed. -/
def family (T : SSet.{u}) :
    (T ⟶ fiber d) ≃ { f : simplicialJoin Δ[0] J ⊗ T ⟶ A //
      inc ▷ T ≫ f = fst J T ≫ d } where
  toFun p := ⟨uncurry (p ≫ pullback.fst _ _), (fixed d _).mp (by
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact congrArg (· ≫ _) (stdSimplex.isTerminalObj₀.hom_ext _ _))⟩
  invFun f := pullback.lift (curry f.val) (stdSimplex.isTerminalObj₀.from T)
    ((fixed d _).mpr (by rw [uncurry_curry]; exact f.property))
  left_inv p := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, curry_uncurry]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  right_inv f := by
    apply Subtype.ext
    dsimp only
    rw [pullback.lift_fst, uncurry_curry]

/-- In particular, this computes all face and degeneracy operators. -/
theorem family_pre (p : T ⟶ fiber d) (h : U ⟶ T) :
    (family d U (h ≫ p)).val = simplicialJoin Δ[0] J ◁ h ≫ (family d T p).val := by
  change uncurry ((h ≫ p) ≫ pullback.fst ((pre inc).app A) (curry (fst J Δ[0] ≫ d))) = _
  rw [Category.assoc, uncurry_natural_left]
  rfl

end Fiber
section Count

open MorphismProperty

private abbrev edge := op ⦋1⦌
private abbrev colors : SSet.{0} := (evaluationRightAdjoint (Type 0) edge).obj Bool
private abbrev label {T : SSet.{0}} := (evaluationAdjunctionLeft (Type 0) edge).homEquiv T Bool

private theorem pre_label {T U : SSet.{0}} (i : T ⟶ U) (l : U.obj edge ⟶ Bool) :
    i ≫ label l = label (i.app edge ≫ l) :=
  ((evaluationAdjunctionLeft (Type 0) edge).homEquiv_naturality_left i l).symm

private theorem extend {T U : SSet.{0}} (i : T ⟶ U) [Mono i] (g : T ⟶ colors) :
    ∃ f, i ≫ f = g := by
  let l := label.symm g
  let m : U.obj edge ⟶ Bool := ↾(Function.extend (i.app edge) l (fun _ ↦ false))
  have h : i.app edge ≫ m = l := by
    apply ConcreteCategory.hom_ext
    intro x
    exact (injective_of_mono (i.app edge)).extend_apply (fun y ↦ l y) (fun _ ↦ false) x
  exact ⟨label m, by rw [pre_label, h]; exact Equiv.apply_symm_apply _ _⟩

private theorem qc : colors.Quasicategory := by
  constructor
  intro n j f _ _
  obtain ⟨g, hg⟩ := extend Λ[n+2,j].ι f
  exact ⟨g, hg.symm⟩
private def freeLabels {T U : SSet.{0}} (i : T ⟶ U) [Mono i] (g : T ⟶ colors) :
    {f : U ⟶ colors // i ≫ f = g} ≃ (↥((Set.range (i.app edge))ᶜ) → Bool) := by
  classical
  let f := (extend i g).choose
  have hf : i ≫ f = g := (extend i g).choose_spec
  let a := label.symm f
  let m (v : ↥((Set.range (i.app edge))ᶜ) → Bool) : U.obj edge ⟶ Bool :=
    ↾fun x ↦ if h : x ∈ Set.range (i.app edge) then a x else v ⟨x, h⟩
  have fixedLabel (v) : i.app edge ≫ m v = i.app edge ≫ a := by
    apply ConcreteCategory.hom_ext
    intro x
    exact dite_eq_left (Set.mem_range_self (f := i.app edge) x)
  refine {
    toFun := fun w z ↦ label.symm w.val z.val
    invFun := fun v ↦ ⟨label (m v), by
      rw [pre_label, fixedLabel, ← pre_label]
      exact (congrArg (i ≫ ·) (Equiv.apply_symm_apply label f)).trans hf⟩
    left_inv := ?_
    right_inv := ?_ }
  · rintro ⟨w, hw⟩
    apply Subtype.ext
    apply label.symm.injective
    dsimp only
    rw [Equiv.symm_apply_apply]
    apply ConcreteCategory.hom_ext
    intro x
    by_cases h : x ∈ Set.range (i.app edge)
    · obtain ⟨y, rfl⟩ := h
      have eq : i.app edge ≫ a = i.app edge ≫ label.symm w := by
        apply label.injective
        rw [← pre_label, ← pre_label]
        simp only [a, Equiv.apply_symm_apply, hw, hf]
      exact (ConcreteCategory.congr_hom (fixedLabel (fun z ↦ label.symm w z.val)) y).trans
        (ConcreteCategory.congr_hom eq y)
    · exact dite_eq_right h
  · intro v
    funext x
    dsimp only
    rw [Equiv.symm_apply_apply]
    exact dite_eq_right x.property
private theorem count {T U : SSet.{0}} [Finite (U.obj edge)]
    (i : T ⟶ U) [Mono i] (g : T ⟶ colors) :
    Nat.card {f : U ⟶ colors // i ≫ f = g} =
      2 ^ (Nat.card (U.obj edge) - Nat.card (T.obj edge)) := by
  classical
  let s := Set.range (i.app edge)
  let := Fintype.ofFinite (U.obj edge)
  have hc : Nat.card ↥(sᶜ) = Nat.card (U.obj edge) - Nat.card (T.obj edge) := by
    have he : Nat.card ↥(sᶜ) = Nat.card (U.obj edge) - Nat.card ↥s := by
      simp only [Nat.card_eq_fintype_card, Fintype.card_compl_set]
    exact he.trans (congrArg (Nat.card (U.obj edge) - ·)
      (Nat.card_range_of_injective (injective_of_mono (i.app edge))))
  rw [Nat.card_congr (freeLabels i g), Nat.card_fun, hc]
  simp

private def pairs (n : ℕ) :
    (Δ[n] : SSet.{0}) _⦋1⦌ ≃ {p : Fin (n + 1) × Fin (n + 1) // p.1 ≤ p.2} :=
  stdSimplex.objEquiv.trans {
    toFun := fun f ↦ ⟨(f.toOrderHom 0, f.toOrderHom 1), f.toOrderHom.monotone (by decide)⟩
    invFun := fun p ↦ SimplexCategory.mkOfLe p.val.1 p.val.2 p.property
    left_inv := fun f ↦ SimplexCategory.Hom.ext_one_left _ _ rfl rfl
    right_inv := fun p ↦ Subtype.ext rfl }

private theorem small : Nat.card ((Δ[0] : SSet.{0}) _⦋1⦌) = 1 ∧
    Nat.card ((Δ[1] : SSet.{0}) _⦋1⦌) = 3 ∧ Nat.card ((Δ[2] : SSet.{0}) _⦋1⦌) = 6 := by
  simp only [Nat.card_congr (pairs 0), Nat.card_congr (pairs 1), Nat.card_congr (pairs 2),
    Nat.card_eq_fintype_card]
  decide
private theorem strict_count (d : (Δ[0] : SSet.{0}) ⟶ colors) :
    Nat.card ((fiber d) _⦋1⦌) = 64 := by
  let E := (simplicialJoinStdIso.{0} 0 0).app edge
  have hm : Mono (simplicialJoinInr (Δ[0] : SSet.{0}) Δ[0]) :=
    (isPullback_simplicialJoinInr_color _ _).mono_fst_of_mono
  have monoProd {A B : SSet.{0}} (i : A ⟶ B) [Mono i] : Mono (i ▷ (Δ[1] : SSet.{0})) := by
    constructor
    intro Z a b h
    apply CartesianMonoidalCategory.hom_ext
    · apply (cancel_mono i).mp
      simpa only [Category.assoc, whiskerRight_fst] using congrArg (· ≫ fst B Δ[1]) h
    · simpa only [Category.assoc, whiskerRight_snd] using congrArg (· ≫ snd B Δ[1]) h
  have hprod := monoProd (simplicialJoinInr (Δ[0] : SSet.{0}) Δ[0])
  have : Finite ((simplicialJoin (Δ[0] : SSet.{0}) Δ[0] ⊗ Δ[1]).obj edge) := by
    change Finite ((simplicialJoin Δ[0] Δ[0]).obj edge × (Δ[1] : SSet.{0}).obj edge)
    have : Finite ((simplicialJoin (Δ[0] : SSet.{0}) Δ[0]).obj edge) :=
      Finite.of_equiv _ E.toEquiv.symm
    infer_instance
  rw [Nat.card_congr SSet.yonedaEquiv.symm, Nat.card_congr (family d Δ[1]), count]
  change 2 ^ (Nat.card ((simplicialJoin (Δ[0] : SSet.{0}) Δ[0]).obj edge ×
    (Δ[1] : SSet.{0}).obj edge) - Nat.card ((Δ[0] : SSet.{0}).obj edge ×
    (Δ[1] : SSet.{0}).obj edge)) = 64
  rw [Nat.card_prod, Nat.card_prod, Nat.card_congr E.toEquiv]
  change 2 ^ (Nat.card ((Δ[1] : SSet.{0}) _⦋1⦌) * Nat.card ((Δ[1] : SSet.{0}) _⦋1⦌) -
    Nat.card ((Δ[0] : SSet.{0}) _⦋1⦌) * Nat.card ((Δ[1] : SSet.{0}) _⦋1⦌)) = 64
  rw [small.1, small.2.1]
  decide

private theorem slice_count (d : (Δ[0] : SSet.{0}) ⟶ colors) :
    Nat.card ((leftJoinExtensions d) _⦋1⦌) = 32 := by
  let E := (simplicialJoinStdIso.{0} 1 0).app edge
  have : Mono (simplicialJoinInr (Δ[1] : SSet.{0}) Δ[0]) :=
    (isPullback_simplicialJoinInr_color _ _).mono_fst_of_mono
  have : Finite ((simplicialJoin (Δ[1] : SSet.{0}) Δ[0]).obj edge) :=
    Finite.of_equiv _ E.toEquiv.symm
  rw [Nat.card_congr (leftJoinExtensionsSimplexEquiv d ⦋1⦌), count, Nat.card_congr E.toEquiv]
  change 2 ^ (Nat.card ((Δ[2] : SSet.{0}) _⦋1⦌) - Nat.card ((Δ[0] : SSet.{0}) _⦋1⦌)) = 32
  rw [small.1, small.2.2]
  decide
/-- Already for a point diagram the strict fiber may have twice as many
edges as Joyal's slice, so no simplicial isomorphism exists. -/
theorem counterexample :
    ∃ (A : SSet.{0}) (_ : A.Quasicategory) (d : Δ[0] ⟶ A),
      (fiber d).Quasicategory ∧ (leftJoinExtensions d).Quasicategory ∧
      Nat.card ((fiber d) _⦋1⦌) = 64 ∧ Nat.card ((leftJoinExtensions d) _⦋1⦌) = 32 ∧
      ¬ Nonempty (fiber d ≅ leftJoinExtensions d) := by
  let d : (Δ[0] : SSet.{0}) ⟶ colors := label (↾fun _ ↦ false)
  let := qc
  refine ⟨colors, qc, d, quasicategory d, quasicategory_leftJoinExtensions d,
    strict_count d, slice_count d, ?_⟩
  rintro ⟨i⟩
  have h : (64 : ℕ) = 32 := (strict_count d).symm.trans
    ((Nat.card_congr (i.app edge).toEquiv).trans (slice_count d))
  exact (by decide : (64 : ℕ) ≠ 32) h

end Count
end

end LeanFormalizations.Quasicategories.StrictConeFiber
