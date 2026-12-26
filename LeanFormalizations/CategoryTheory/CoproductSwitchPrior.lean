module

public import LeanFormalizations.CategoryTheory.CoproductSwitchClosure

/-!
# Earlier-stage comparisons in the coproduct refinement

Cisinski, Definition 2.1.2 and Remark 2.1.3, use comparison maps from colimits of all
earlier stages. At a successor this colimit can be taken at the preceding index; at a
limit of our refinement the stage itself is the colimit. The bridge below only uses this
direction and does not identify two general definitions of saturation.
-/

public section
open CategoryTheory Limits MorphismProperty
universe w v u
namespace LeanFormalizations.CoproductSwitch
noncomputable section
variable {C : Type u} [Category.{v} C] (W : MorphismProperty C)

/-- A displayed colimit of the earlier stages with its canonical comparison in `W`. -/
def prior {K : Type*} [LinearOrder K] (F : K ⥤ C) (k : K) : Prop :=
  ∃ c : Cocone ((Set.principalSegIio k).monotone.functor ⋙ F), Nonempty (IsColimit c) ∧
    ∃ q : c.pt ⟶ F.obj k, W q ∧ ∀ a : Set.Iio k, c.ι.app a ≫ q = F.map (homOfLE a.property.le)

/-- For this continuous presentation, any noninitial stage satisfies the earlier-colimit
test: identity at a limit, and the actual successor map otherwise. -/
theorem prior_of_continuous {K : Type w} [LinearOrder K] [OrderBot K] [SuccOrder K]
    (F : K ⥤ C) [F.IsWellOrderContinuous] (ids : ∀ X, W (𝟙 X))
    (step : ∀ i, ¬ IsMax i → W (F.map (homOfLE (Order.le_succ i)))) {k : K} (hk : k ≠ ⊥) : prior W F k := by
  by_cases hl : Order.IsSuccLimit k
  · exact ⟨(Set.principalSegIio k).cocone F, ⟨F.isColimitOfIsWellOrderContinuous k hl⟩, 𝟙 _, ids _,
      fun _ ↦ Category.comp_id _⟩
  · have np := (Order.not_isSuccLimit_iff.mp hl).resolve_left (fun h ↦ hk (isMin_iff_eq_bot.mp h))
    obtain ⟨i,hi⟩ := Order.not_isSuccPrelimit_iff.mp np
    obtain rfl : k = Order.succ i := hi.succ_eq.symm
    let a : Set.Iio (Order.succ i) := ⟨i, hi.lt⟩
    have hm := not_isMax_of_lt hi.lt
    let last : IsTerminal a := IsTerminal.ofUniqueHom
      (fun j ↦ homOfLE (show j.val ≤ i from (Order.lt_succ_iff_of_not_isMax hm).mp j.property))
      (fun _ _ ↦ Subsingleton.elim _ _)
    let G := (Set.principalSegIio (Order.succ i)).monotone.functor ⋙ F
    refine ⟨coconeOfDiagramTerminal last G, ⟨colimitOfDiagramTerminal last G⟩, F.map (homOfLE hi.le), ?_, ?_⟩
    · exact step i hm
    · intro j
      change F.map _ ≫ F.map _ = F.map _
      rw [← F.map_comp]; rfl

/-- Membership for the particular comparison using only the supplied mixed coproducts.
The final colimit from the closure hypothesis may differ from the given target coproduct. -/
theorem memOfPrior [W.IsStableUnderCobaseChange] (ids : ∀ X, W (𝟙 X))
    {I : Type w} [LinearOrder I] [OrderBot (WithTop I)] [SuccOrder (WithTop I)] [WellFoundedLT (WithTop I)]
    (closed : ∀ F : WithTop I ⥤ C, (∀ k, k ≠ ⊥ → prior W F k) →
      ∃ s : Cocone F, Nonempty (IsColimit s) ∧ W (s.ι.app ⊥))
    {A B : Discrete I ⥤ C} (τ : A ⟶ B) (hτ : ∀ i, W (τ.app i))
    (c : ∀ k, Cocone ((sweep τ).obj k)) (hc : ∀ k, IsColimit (c k))
    {x : Cocone A} {y : Cocone B} (hx : IsColimit x) (hy : IsColimit y)
    (m : x.pt ⟶ y.pt) (hm : ∀ i, x.ι.app i ≫ m = τ.app i ≫ y.ι.app i) : W m := by
  let r := refinementIn τ c hc hx hy m hm W hτ
  let _ := r.isWellOrderContinuous
  obtain ⟨s,⟨hs⟩,w⟩ := closed r.F (fun _ h ↦ prior_of_continuous W r.F ids r.map_mem h)
  let e := hs.coconePointUniqueUpToIso r.isColimit
  have sq : IsPushout r.isoBot.hom (s.ι.app ⊥) m e.hom := by
    apply IsPushout.of_horiz_isIso
    constructor
    rw [hs.comp_coconePointUniqueUpToIso_hom]
    exact (congrArg (r.isoBot.hom ≫ ·) r.fac.symm).trans (Iso.hom_inv_id_assoc _ _)
  exact W.of_isPushout sq w

/-- The existence-form transfinite closure test in Cisinski 2.1.2 suffices as well.
Only coproducts of the indicated shape are needed; the supplied final colimit need not be
the one used in the refinement. No extra retract closure or iso-invariance is assumed. -/
theorem stableOfPrior [W.IsStableUnderCobaseChange] (ids : ∀ X, W (𝟙 X))
    (closed : ∀ (K : Type w) [LinearOrder K] [OrderBot K] [WellFoundedLT K] (F : K ⥤ C),
      (∀ k, k ≠ ⊥ → prior W F k) → ∃ s : Cocone F, Nonempty (IsColimit s) ∧ W (s.ι.app ⊥))
    (I : Type w) [HasCoproductsOfShape I C] : W.IsStableUnderCoproductsOfShape I := by
  classical
  let _ : LinearOrder I := linearOrderOfSTO WellOrderingRel
  let _ : WellFoundedLT I := ⟨WellOrderingRel.isWellOrder.wf.apply⟩
  let _ : OrderBot (WithTop I) := WellFoundedLT.toOrderBot _
  let _ : SuccOrder (WithTop I) := SuccOrder.ofLinearWellFoundedLT _
  constructor
  intro A B x y hx hy τ hτ m hm
  let c (k : WithTop I) := colimit.cocone ((sweep τ).obj k)
  let hc (k : WithTop I) : IsColimit (c k) := colimit.isColimit _
  exact memOfPrior W ids (closed _) τ hτ c hc hx hy m hm

end
end LeanFormalizations.CoproductSwitch
