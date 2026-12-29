module

public import LeanFormalizations.Quasicategories.RelativeCellPullback
public import Mathlib.CategoryTheory.MorphismProperty.TransfiniteComposition
import Mathlib.CategoryTheory.SmallObject.WellOrderInductionData

/-!
# Transfinite closure of lifting for fixed-object icon comparisons

For the transfinite step of Riehl–Verity, *Homotopy coherent adjunctions
and the formal theory of monads*, 4.4.2, transpose a lift into powered
enriched categories. Keep both coordinates of the matching problem
separately, so no pullback in simplicial categories is needed.

The induction follows Joël Riou's [transfinite lifting argument](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/SmallObject/TransfiniteCompositionLifting.lean#L142-L244)
in Mathlib (copyright 2024 Joël Riou, Apache-2.0). Here the two matching
conditions are imposed together and the initial value is fixed by
surjectivity at the bottom.
-/

public section

open CategoryTheory Limits EnrichedCategory MonoidalCategory Opposite
open scoped Simplicial

universe u v w

namespace LeanFormalizations.Quasicategories.FixedFunctionMappingSpace.Icon

open RightMappingComparison
attribute [local instance] enrichedFunctorCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false

section

variable {A B C D : SCat.{u}} {K L : SSet.{u}}
  (f : A ⟶ B) (p : C ⟶ D) (i : K ⟶ L)

/-- A lift on the parameter and a lift on the source are equivalent
problems. The restriction of powers fixes objects, forcing the labels. -/
theorem power_iff :
    (∀ φ : B → C, HasLiftingProperty i (enrichedComparison f p φ)) ↔
    ∀ (a : A ⟶ power L C) (x : B ⟶ power K C) (y : B ⟶ power L D),
      a ≫ restrictPower i C = f ≫ x →
      a ≫ powerMap L p = f ≫ y →
      x ≫ powerMap K p = y ≫ restrictPower i D →
      ∃ z : B ⟶ power L C, f ≫ z = a ∧ z ≫ restrictPower i C = x ∧ z ≫ powerMap L p = y := by
  constructor
  · intro h a x y ha hb hc
    let φ : B → C := x.obj
    have ha' : a.obj = φ ∘ f.obj := congrArg (fun m : A ⟶ power K C ↦ m.obj) ha
    have hy : y.obj = p.obj ∘ φ := congrArg (fun m : B ⟶ power K D ↦ m.obj) hc.symm
    let s := (represent φ K).symm ⟨x, rfl⟩
    let t := (represent (φ ∘ f.obj) L).symm ⟨a, ha'⟩
    let u := (represent (p.obj ∘ φ) L).symm ⟨y, hy⟩
    have e : t ≫ post _ p = u ≫ pre _ f := by
      apply represent_hom_ext
      erw [represent_post, represent_pre f u]
      simp only [t, u, Equiv.apply_symm_apply]
      exact hb
    have sq : CommSq s i (enrichedComparison f p φ) (pullback.lift t u e) := by
      constructor
      apply pullback.hom_ext
      · rw [Category.assoc, enrichedComparison_fst, Category.assoc, pullback.lift_fst]
        apply represent_hom_ext
        rw [represent_pre, represent_natural]
        simp only [s, t, Equiv.apply_symm_apply]
        exact ha.symm
      · rw [Category.assoc, enrichedComparison_snd, Category.assoc, pullback.lift_snd]
        apply represent_hom_ext
        rw [represent_post, represent_natural]
        simp only [s, u, Equiv.apply_symm_apply]
        exact hc
    have := h φ
    refine ⟨(represent φ L sq.lift).val, ?_, ?_, ?_⟩
    · have he : sq.lift ≫ pre φ f = t := by
        rw [← enrichedComparison_fst f p φ, ← Category.assoc, sq.fac_right, pullback.lift_fst]
      have H := represent_pre f sq.lift
      rw [he] at H
      simp only [t, Equiv.apply_symm_apply] at H
      exact H.symm
    · have H := represent_natural φ i sq.lift
      rw [sq.fac_left] at H
      simp only [s, Equiv.apply_symm_apply] at H
      exact H.symm
    · have he : sq.lift ≫ post φ p = u := by
        rw [← enrichedComparison_snd f p φ, ← Category.assoc, sq.fac_right, pullback.lift_snd]
      have H := represent_post p sq.lift
      rw [he] at H
      simp only [u, Equiv.apply_symm_apply] at H
      exact H.symm
  · intro h φ
    constructor
    intro s t sq
    let a := t ≫ pullback.fst (post (φ ∘ f.obj) p) (pre (p.obj ∘ φ) f)
    let y := t ≫ pullback.snd (post (φ ∘ f.obj) p) (pre (p.obj ∘ φ) f)
    have e₁ : i ≫ a = s ≫ pre φ f := by
      unfold a
      rw [← Category.assoc, ← sq.w, Category.assoc, enrichedComparison_fst]
    have e₂ : a ≫ post _ p = y ≫ pre _ f := by
      unfold a y
      erw [Category.assoc, pullback.condition, Category.assoc]
    have e₃ : s ≫ post φ p = i ≫ y := by
      unfold y
      rw [← Category.assoc, ← sq.w, Category.assoc, enrichedComparison_snd]
    obtain ⟨z, hz, hx, hy⟩ := h (represent _ L a).val (represent _ K s).val
      (represent _ L y).val
      ((represent_natural _ i a).symm.trans
        ((congrArg (fun m ↦ (represent _ K m).val) e₁).trans (represent_pre f s)))
      ((represent_post p a).symm.trans
        ((congrArg (fun m ↦ (represent _ L m).val) e₂).trans (represent_pre f y)))
      ((represent_post p s).symm.trans
        ((congrArg (fun m ↦ (represent _ K m).val) e₃).trans (represent_natural _ i y)))
    have ho : z.obj = φ := (congrArg (fun m : B ⟶ power K C ↦ m.obj) hx).trans
      (represent φ K s).property
    let l := (represent φ L).symm ⟨z, ho⟩
    have hl : (represent φ L l).val = z := by simp only [l, Equiv.apply_symm_apply]
    refine CommSq.HasLift.mk' ⟨l, ?_, ?_⟩
    · apply represent_hom_ext
      rw [represent_natural, hl]
      exact hx
    · apply pullback.hom_ext
      · rw [Category.assoc, enrichedComparison_fst]
        apply represent_hom_ext
        rw [represent_pre, hl]
        exact hz
      · rw [Category.assoc, enrichedComparison_snd]
        apply represent_hom_ext
        rw [represent_post, hl]
        exact hy

end

section

variable {J : Type w} [LinearOrder J] [OrderBot J] [SuccOrder J] [WellFoundedLT J]
  {E : Type u} [Category.{v} E] {A B T U V : E} {f : A ⟶ B}
  (c : TransfiniteCompositionOfShape J f) (p : T ⟶ U) (q : T ⟶ V)
  (x : B ⟶ U) (y : B ⟶ V)

private theorem incl_eq {j k : J} (a : j ⟶ k) :
    c.F.map a ≫ c.incl.app k = c.incl.app j :=
  (c.incl.naturality a).trans (Category.comp_id _)

private def choices : Jᵒᵖ ⥤ Type v where
  obj j := {m : c.F.obj j.unop ⟶ T //
    m ≫ p = c.incl.app j.unop ≫ x ∧ m ≫ q = c.incl.app j.unop ≫ y}
  map a := ↾fun m ↦ ⟨c.F.map a.unop ≫ m.val, by
    rw [Category.assoc, m.property.1, ← Category.assoc, incl_eq], by
    rw [Category.assoc, m.property.2, ← Category.assoc, incl_eq]⟩
  map_id j := by
    apply ConcreteCategory.hom_ext
    intro m
    apply Subtype.ext
    exact (congrArg (· ≫ m.val) (c.F.map_id _)).trans (Category.id_comp _)
  map_comp a b := by
    apply ConcreteCategory.hom_ext
    intro m
    apply Subtype.ext
    exact (congrArg (· ≫ m.val) (c.F.map_comp b.unop a.unop)).trans (Category.assoc ..)

local notation "S" => choices c p q x y

private theorem at_limit (j : J) (hj : Order.IsSuccLimit j)
    (s : ((OrderHom.Subtype.val (· ∈ Set.Iio j)).monotone.functor.op ⋙ S).sections) :
    ∃ z : (S).obj (op j), ∀ (i : J) (hi : i < j),
      (S).map (homOfLE hi.le).op z = s.1 ⟨⟨i, hi⟩⟩ := by
  let d : Cocone ((OrderHom.Subtype.val (· ∈ Set.Iio j)).monotone.functor ⋙ c.F) :=
    Cocone.mk T
      { app := fun i ↦ (s.1 ⟨i⟩).val
        naturality := fun i k a ↦ by
          exact (congrArg Subtype.val (s.2 a.op)).trans (Category.comp_id _).symm }
  let h := c.F.isColimitOfIsWellOrderContinuous j hj
  have e (i : J) (hi : i < j) :
      c.F.map (homOfLE hi.le) ≫ h.desc d = (s.1 ⟨⟨i, hi⟩⟩).val := h.fac d ⟨i, hi⟩
  refine ⟨⟨h.desc d, h.hom_ext ?_, h.hom_ext ?_⟩, fun i hi ↦ Subtype.ext (e i hi)⟩
  · rintro ⟨i, hi⟩
    change c.F.map (homOfLE hi.le) ≫ h.desc d ≫ p = c.F.map _ ≫ c.incl.app j ≫ x
    rw [← Category.assoc, e i hi, ← Category.assoc, incl_eq]
    exact (s.1 ⟨⟨i, hi⟩⟩).property.1
  · rintro ⟨i, hi⟩
    change c.F.map (homOfLE hi.le) ≫ h.desc d ≫ q = c.F.map _ ≫ c.incl.app j ≫ y
    rw [← Category.assoc, e i hi, ← Category.assoc, incl_eq]
    exact (s.1 ⟨⟨i, hi⟩⟩).property.2

private theorem simultaneous (a : A ⟶ T) (ha : a ≫ p = f ≫ x) (hb : a ≫ q = f ≫ y)
    (step : ∀ j : J, ¬ IsMax j → ∀ z : (S).obj (op j),
      ∃ z' : (S).obj (op (Order.succ j)), (S).map (homOfLE (Order.le_succ j)).op z' = z) :
    ∃ z : B ⟶ T, f ≫ z = a ∧ z ≫ p = x ∧ z ≫ q = y := by
  let D : (S).WellOrderInductionData :=
    { succ := fun j hj z ↦ (step j hj z).choose
      map_succ := fun j hj z ↦ (step j hj z).choose_spec
      lift := fun j hj s ↦ (at_limit c p q x y j hj s).choose
      map_lift := fun j hj s i hi ↦ (at_limit c p q x y j hj s).choose_spec i hi }
  have e : c.isoBot.hom ≫ f = c.incl.app ⊥ := by
    exact (congrArg (c.isoBot.hom ≫ ·) c.fac.symm).trans (c.isoBot.hom_inv_id_assoc _)
  obtain ⟨s, hs⟩ := D.surjective ⟨c.isoBot.hom ≫ a, by
    rw [Category.assoc, ha, ← Category.assoc, e], by
    rw [Category.assoc, hb, ← Category.assoc, e]⟩
  let d : Cocone c.F := Cocone.mk T
    { app := fun j ↦ (s.1 (op j)).val
      naturality := fun j k u ↦ by
        exact (congrArg Subtype.val (s.2 u.op)).trans (Category.comp_id _).symm }
  have fac (j : J) : c.incl.app j ≫ c.isColimit.desc d = (s.1 (op j)).val :=
    c.isColimit.fac d j
  refine ⟨c.isColimit.desc d, ?_, c.isColimit.hom_ext ?_, c.isColimit.hom_ext ?_⟩
  · have hs' : (s.1 (op ⊥)).val = c.isoBot.hom ≫ a := congrArg Subtype.val hs
    refine (congrArg (· ≫ c.isColimit.desc d) c.fac.symm).trans ?_
    rw [Category.assoc, fac, hs', c.isoBot.inv_hom_id_assoc]
  · intro j
    exact (Category.assoc ..).symm.trans ((congrArg (· ≫ p) (fac j)).trans
      (s.1 (op j)).property.1)
  · intro j
    exact (Category.assoc ..).symm.trans ((congrArg (· ≫ q) (fac j)).trans
      (s.1 (op j)).property.2)

end

variable {J : Type w} [LinearOrder J] [OrderBot J] [SuccOrder J] [WellFoundedLT J]
  {A B C D : SCat.{u}} {f : A ⟶ B}
  (c : TransfiniteCompositionOfShape J f) (p : C ⟶ D)

/-- The successor lifting hypotheses produce a compatible lift through
the actual transfinite composition, including its limit stages. -/
theorem transfinite {K L : SSet.{u}} (i : K ⟶ L)
    (step : ∀ j : J, ¬ IsMax j → ∀ φ : c.F.obj (Order.succ j) → C,
      HasLiftingProperty i (enrichedComparison (c.F.map (homOfLE (Order.le_succ j))) p φ)) :
    ∀ φ : B → C, HasLiftingProperty i (enrichedComparison f p φ) := by
  apply (power_iff f p i).2
  intro a x y ha hb hc
  refine simultaneous c (restrictPower i C) (powerMap L p) x y a ha hb ?_
  intro j hj z
  let m := homOfLE (Order.le_succ j)
  let n := c.incl.app (Order.succ j)
  have e : c.F.map m ≫ n = c.incl.app j := incl_eq c m
  obtain ⟨d, hd, hx, hy⟩ := (power_iff (c.F.map m) p i).1 (step j hj)
    z.val (n ≫ x) (n ≫ y)
    (by rw [← Category.assoc, e]; exact z.property.1)
    (by rw [← Category.assoc, e]; exact z.property.2)
    (by rw [Category.assoc, hc, Category.assoc])
  exact ⟨⟨d, hx, hy⟩, Subtype.ext hd⟩

/-- In particular take categorical anodyne extensions or all monomorphisms. -/
theorem transfinite_rlp (W : MorphismProperty SSet.{u})
    (step : ∀ j : J, ¬ IsMax j → ∀ φ : c.F.obj (Order.succ j) → C,
      W.rlp (enrichedComparison (c.F.map (homOfLE (Order.le_succ j))) p φ)) (φ : B → C) :
    W.rlp (enrichedComparison f p φ) :=
  fun _ _ i hi ↦ transfinite c p i (fun j hj ψ ↦ step j hj ψ i hi) φ

end

end LeanFormalizations.Quasicategories.FixedFunctionMappingSpace.Icon
