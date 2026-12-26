module

public import LeanFormalizations.CategoryTheory.CoproductSwitchPrior
import all LeanFormalizations.CategoryTheory.CoproductSwitchPrior
public import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty

/-!
# Saturation with strict predecessor colimits

[Cisinski 2.1.2–4, pp. 28–30](https://cisinski.app.uni-regensburg.de/CatLR.pdf#page=44),
30 July 2026. At a limit stage the comparison itself can be a noninvertible
attachment. For 2.1.4(f) we separate lifting at a displayed colimit from existence
of that colimit (Hub #4233).
-/

public section

open CategoryTheory Limits MorphismProperty

universe w v u

namespace LeanFormalizations
open CoproductSwitch

variable {C : Type u} [Category.{v} C]

/-- Expose the displayed-colimit test of the coproduct construction for ordinary imports. -/
theorem CoproductSwitch.prior_iff (W : MorphismProperty C) {K : Type w} [LinearOrder K]
    (F : K ⥤ C) (k : K) :
    prior W F k ↔ ∃ c : Cocone ((Set.principalSegIio k).monotone.functor ⋙ F),
      Nonempty (IsColimit c) ∧ ∃ q : c.pt ⟶ F.obj k, W q ∧
        ∀ a : Set.Iio k, c.ι.app a ≫ q = F.map (homOfLE a.property.le) := Iff.rfl

/-- Cisinski 2.1.2. The class must also supply the final colimit. -/
structure StrictPrefixSaturated (W : MorphismProperty C) : Prop where
  retract : W.IsStableUnderRetracts
  cobase : W.IsStableUnderCobaseChange
  transfinite : ∀ (K : Type w) [LinearOrder K] [OrderBot K] [WellFoundedLT K] (F : K ⥤ C),
    (∀ k, k ≠ ⊥ → prior W F k) → ∃ s : Cocone F, Nonempty (IsColimit s) ∧ W (s.ι.app ⊥)

namespace StrictPrefixSaturated

variable {W : MorphismProperty C}

/-- The one-stage diagram forces identities, even for a noncanonical choice of colimit. -/
theorem id_mem (h : StrictPrefixSaturated.{w} W) (X : C) : W (𝟙 X) := by
  let F := (Functor.const PUnit.{w+1}).obj X
  obtain ⟨s, ⟨hs⟩, hw⟩ := h.transfinite _ F (fun _ hk ↦ (hk (Subsingleton.elim _ _)).elim)
  let last : IsTerminal (⊥ : PUnit.{w+1}) :=
    IsTerminal.ofUniqueHom (fun _ ↦ homOfLE le_top) (fun _ _ ↦ Subsingleton.elim _ _)
  let e := hs.coconePointUniqueUpToIso (colimitOfDiagramTerminal last F)
  have sq : IsPushout (𝟙 X) (s.ι.app ⊥) (𝟙 X) e.hom := by
    apply IsPushout.of_horiz_isIso
    constructor
    rw [hs.comp_coconePointUniqueUpToIso_hom, Category.id_comp]
    rfl
  have := h.cobase
  exact W.of_isPushout sq hw

/-- Continuous transfinite closure follows by taking identity comparisons at limits. -/
theorem continuous (h : StrictPrefixSaturated.{w} W) :
    IsStableUnderTransfiniteComposition.{w} W := by
  refine ⟨fun K _ _ _ _ ↦ ⟨?_⟩⟩
  rintro X Y f ⟨r⟩
  let _ := r.isWellOrderContinuous
  obtain ⟨s, ⟨hs⟩, hw⟩ := h.transfinite K r.F
    (fun _ hk ↦ prior_of_continuous W r.F h.id_mem r.map_mem hk)
  let e := hs.coconePointUniqueUpToIso r.isColimit
  have sq : IsPushout r.isoBot.hom (s.ι.app ⊥) f e.hom := by
    apply IsPushout.of_horiz_isIso
    constructor
    rw [hs.comp_coconePointUniqueUpToIso_hom]
    exact (congrArg (r.isoBot.hom ≫ ·) r.fac.symm).trans (Iso.hom_inv_id_assoc _ _)
  have := h.cobase
  exact W.of_isPushout sq hw

variable {K : Type w} [LinearOrder K] [WellFoundedLT K] {F : K ⥤ C}

/-- Recursively choose compatible arrows. The option is internal to the recursion:
the hom types need not be inhabited before the extension step is proved. -/
private theorem coherent {A : C} (R : ∀ k, (F.obj k ⟶ A) → Prop)
    (extend : ∀ (k : K) (g : ∀ i : Set.Iio k, F.obj i.val ⟶ A), (∀ i, R i.val (g i)) →
      (∀ i j : Set.Iio k, ∀ hij : i.val < j.val, F.map (homOfLE hij.le) ≫ g j = g i) →
      ∃ f, R k f ∧ ∀ i : Set.Iio k, F.map (homOfLE i.property.le) ≫ f = g i) :
    ∃ f : ∀ k, F.obj k ⟶ A, (∀ k, R k (f k)) ∧
      ∀ i j, ∀ hij : i < j, F.map (homOfLE hij.le) ≫ f j = f i := by
  classical
  let Good (k : K) (prev : ∀ i, i < k → Option (F.obj i ⟶ A)) (f : F.obj k ⟶ A) :=
    R k f ∧ ∀ i (hi : i < k), prev i hi = some (F.map (homOfLE hi.le) ≫ f)
  let step (k : K) (prev : ∀ i, i < k → Option (F.obj i ⟶ A)) :=
    if h : ∃ f, Good k prev f then some h.choose else none
  let l := wellFounded_lt.fix (C := fun i ↦ Option (F.obj i ⟶ A)) step
  have valid (k : K) : ∃ f, l k = some f ∧ Good k (fun i _ ↦ l i) f := by
    apply (wellFounded_lt (α := K)).induction k
    intro k ih
    choose g hg using fun i : Set.Iio k ↦ ih i.val i.property
    obtain ⟨f, hf, he⟩ := extend k g (fun i ↦ (hg i).2.1) (fun i j hij ↦
      Option.some.inj (((hg j).2.2 i.val hij).symm.trans (hg i).1))
    have ex : ∃ f, Good k (fun i _ ↦ l i) f :=
      ⟨f, hf, fun i hi ↦ (hg ⟨i, hi⟩).1.trans (congrArg some (he ⟨i, hi⟩).symm)⟩
    refine ⟨ex.choose, ?_, ex.choose_spec⟩
    exact (wellFounded_lt.fix_eq step k).trans (dite_eq_left ex)
  choose f hf using valid
  exact ⟨f, fun i ↦ (hf i).2.1,
    fun i j hij ↦ Option.some.inj (((hf j).2.2 i hij).symm.trans (hf i).1)⟩

omit [WellFoundedLT K] in
private theorem natural {A : C} (f : ∀ k, F.obj k ⟶ A)
    (h : ∀ i j, ∀ hij : i < j, F.map (homOfLE hij.le) ≫ f j = f i)
    (i j : K) (a : i ⟶ j) : F.map a ≫ f j = f i := by
  rcases (leOfHom a).eq_or_lt with rfl | hij
  · rw [Subsingleton.elim a (𝟙 _), F.map_id, Category.id_comp]
  · exact h i j hij

variable [OrderBot K]

/-- The strict-prefix lifting argument needs just a displayed final colimit.
No continuity or invertibility is required of the comparison at a limit. -/
theorem llp_of_isColimit (P : MorphismProperty C)
    (attach : ∀ k, k ≠ ⊥ → prior P.llp F k) {s : Cocone F} (hs : IsColimit s) :
    P.llp (s.ι.app ⊥) := by
  intro A B p hp
  constructor
  intro a b sq
  let R (k : K) (f : F.obj k ⟶ A) :=
    f ≫ p = s.ι.app k ≫ b ∧ (k = ⊥ → F.map (homOfLE bot_le) ≫ f = a)
  obtain ⟨f, hf, h⟩ : ∃ f : ∀ k, F.obj k ⟶ A, (∀ k, R k (f k)) ∧
      ∀ i j, ∀ hij : i < j, F.map (homOfLE hij.le) ≫ f j = f i := by
    apply coherent R
    intro k g hg compat
    by_cases hk : k = ⊥
    · subst k
      refine ⟨a, ⟨sq.w, fun _ ↦ ?_⟩, fun i ↦ (not_lt_bot i.property).elim⟩
      rw [show homOfLE (bot_le : (⊥ : K) ≤ ⊥) = 𝟙 _ from rfl, F.map_id, Category.id_comp]
    obtain ⟨c, ⟨hc⟩, q, hq, fac⟩ := attach k hk
    let G := (Set.principalSegIio k).monotone.functor ⋙ F
    let t : Cocone G := ⟨A, ⟨g, fun i j u ↦
      (natural (F := G) g compat i j u).trans (Category.comp_id _).symm⟩⟩
    have aux : CommSq (hc.desc t) q p (s.ι.app k ≫ b) := by
      constructor
      apply hc.hom_ext
      intro i
      rw [← Category.assoc, hc.fac, ← Category.assoc, fac, s.w_assoc]
      exact (hg i).1
    have := hq p hp
    refine ⟨aux.lift, ⟨aux.fac_right, fun e ↦ (hk e).elim⟩, fun i ↦ ?_⟩
    rw [← fac i, Category.assoc, aux.fac_left, hc.fac]
  let t : Cocone F := ⟨A, ⟨f, fun i j u ↦
    (natural f h i j u).trans (Category.comp_id _).symm⟩⟩
  refine ⟨⟨⟨hs.desc t, ?_, ?_⟩⟩⟩
  · rw [hs.fac]
    have eq := (hf ⊥).2 rfl
    rw [show homOfLE (bot_le : (⊥ : K) ≤ ⊥) = 𝟙 _ from rfl, F.map_id, Category.id_comp] at eq
    exact eq
  · apply hs.hom_ext
    intro i
    rw [← Category.assoc, hs.fac]
    exact (hf i).1

/-- Cisinski 2.1.4(f) when the ambient category has small colimits. -/
theorem llp [HasColimitsOfSize.{w, w} C] (P : MorphismProperty C) :
    StrictPrefixSaturated.{w} P.llp := by
  refine ⟨inferInstance, inferInstance, ?_⟩
  intro K _ _ _ F attach
  exact ⟨colimit.cocone F, ⟨colimit.isColimit F⟩, llp_of_isColimit P attach (colimit.isColimit F)⟩

end StrictPrefixSaturated
end LeanFormalizations
