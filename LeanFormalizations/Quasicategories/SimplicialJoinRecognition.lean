module

public import LeanFormalizations.Quasicategories.SimplicialJoinStdNaturality
import all LeanFormalizations.Quasicategories.SimplicialJoinQuasicategory

/-!
# Recognizing the simplicial join

For a pair of maps into a simplicial set, suppose every pair of simplices
extends uniquely across the ordered sum of their domains. Then the two maps
extend uniquely to the simplicial join. If the two inclusions are the fibers
over the endpoints of a map to the interval, this extension is an isomorphism.

This is a criterion for comparisons such as the ordinary nerve and join
(HTT §1.2.8, p. 41). The ordered cuts and their interval coordinates are
the ones used for Joyal's theorem in `SimplicialJoinQuasicategory`.
-/

public section

open CategoryTheory Opposite
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

open SSet AugmentedSimplexCategory

noncomputable section

variable {X Y W : SSet.{u}} {n p q : ℕ}
/-- Every pair of simplices has a unique extension across their ordered sum. -/
@[expose]
def UniqueMixedSimplices (i : X ⟶ W) (j : Y ⟶ W) : Prop :=
  ∀ ⦃p q : ℕ⦄ (x : Δ[p] ⟶ X) (y : Δ[q] ⟶ Y), ∃! t : Δ[p + q + 1] ⟶ W,
    stdSimplex.map (inl' ⦋p⦌ ⦋q⦌) ≫ t = x ≫ i ∧
    stdSimplex.map (inr' ⦋p⦌ ⦋q⦌) ≫ t = y ≫ j

variable {i : X ⟶ W} {j : Y ⟶ W}

/-- Test against every precomposition lying in either pure block.
This formulation is stable under arbitrary simplex operators. -/
private def RespectsPure (i : X ⟶ W) (j : Y ⟶ W)
    (s : Δ[n] ⟶ simplicialJoin X Y) (t : Δ[n] ⟶ W) : Prop :=
  (∀ {k} (a : Δ[k] ⟶ Δ[n]) (x : Δ[k] ⟶ X), a ≫ s = x ≫ simplicialJoinInl X Y →
    a ≫ t = x ≫ i) ∧
  (∀ {k} (a : Δ[k] ⟶ Δ[n]) (y : Δ[k] ⟶ Y), a ≫ s = y ≫ simplicialJoinInr X Y →
    a ≫ t = y ≫ j)

private theorem RespectsPure.precomp {s : Δ[n] ⟶ simplicialJoin X Y} {t : Δ[n] ⟶ W}
    (h : RespectsPure i j s t) (b : Δ[p] ⟶ Δ[n]) :
    RespectsPure i j (b ≫ s) (b ≫ t) := by
  constructor
  · intro k a x hx
    rw [← Category.assoc] at hx ⊢
    exact h.1 _ _ hx
  · intro k a y hy
    rw [← Category.assoc] at hy ⊢
    exact h.2 _ _ hy

private theorem respectsPure_splice (x : Δ[p] ⟶ X) (y : Δ[q] ⟶ Y)
    (t : Δ[p + q + 1] ⟶ W)
    (hl : stdSimplex.map (inl' ⦋p⦌ ⦋q⦌) ≫ t = x ≫ i)
    (hr : stdSimplex.map (inr' ⦋p⦌ ⦋q⦌) ≫ t = y ≫ j) :
    RespectsPure i j (splice x y) t := by
  let c := splice x y ≫ color X Y
  constructor
  · intro k a z hz
    have hs : StrictMono (inl' ⦋p⦌ ⦋q⦌).toOrderHom := by
      intro i j hij
      simpa only [Fin.lt_def, inl'_eval, Fin.val_cast, Fin.val_castAdd] using hij
    obtain ⟨b, rfl⟩ := through_block (n := p + q + 1) (p := p) (q := q)
      (inl' ⦋p⦌ ⦋q⦌) (inr' ⦋p⦌ ⦋q⦌) hs (block_cases _ _) c a 0 1
      (endpoints_ne 0) (by unfold c; rw [← Category.assoc, hz, Category.assoc,
        inl_color, pre_endpoint]) (by unfold c; rw [← Category.assoc, splice_right,
        Category.assoc, inr_color, pre_endpoint])
    have : Mono (simplicialJoinInl X Y) := mono_inl X Y
    rw [Category.assoc, splice_left, ← Category.assoc, cancel_mono] at hz
    rw [Category.assoc, hl, ← Category.assoc, hz]
  · intro k a z hz
    have hs : StrictMono (inr' ⦋p⦌ ⦋q⦌).toOrderHom := by
      intro i j hij
      simpa only [Fin.lt_def, inr'_eval, Fin.val_cast, Fin.val_natAdd,
        Nat.add_lt_add_iff_left] using hij
    obtain ⟨b, rfl⟩ := through_block (n := p + q + 1) (p := q) (q := p)
      (inr' ⦋p⦌ ⦋q⦌) (inl' ⦋p⦌ ⦋q⦌) hs (fun l ↦ (block_cases _ _ l).symm) c a 1 0
      (endpoints_ne 0).symm (by unfold c; rw [← Category.assoc, hz, Category.assoc,
        inr_color, pre_endpoint]) (by unfold c; rw [← Category.assoc, splice_left,
        Category.assoc, inl_color, pre_endpoint])
    have : Mono (simplicialJoinInr X Y) := mono_inr X Y
    rw [Category.assoc, splice_right, ← Category.assoc, cancel_mono] at hz
    rw [Category.assoc, hr, ← Category.assoc, hz]

private theorem disjoint_blocks (x : Δ[n] ⟶ X) (y : Δ[n] ⟶ Y) :
    x ≫ simplicialJoinInl X Y ≠ y ≫ simplicialJoinInr X Y := by
  intro h
  have e := congrArg (fun s ↦ s ≫ color X Y) h
  rw [Category.assoc, inl_color, pre_endpoint, Category.assoc, inr_color,
    pre_endpoint] at e
  exact endpoints_ne n e

private theorem UniqueMixedSimplices.simplex (h : UniqueMixedSimplices i j)
    (s : Δ[n] ⟶ simplicialJoin X Y) : ∃! t, RespectsPure i j s t := by
  refine sameColor_induction (fun _ a _ ↦ ∃! t, RespectsPure i j a t)
    ?_ ?_ ?_ s s rfl
  · intro k x _
    refine ⟨x ≫ i, ⟨?_, ?_⟩, ?_⟩
    · intro l a z hz
      have : Mono (simplicialJoinInl X Y) := mono_inl X Y
      rw [← Category.assoc, cancel_mono] at hz
      rw [← Category.assoc, hz]
    · intro l a z hz
      rw [← Category.assoc] at hz
      exact (disjoint_blocks _ _ hz).elim
    · intro t ht
      simpa only [Category.id_comp] using ht.1 (𝟙 _) x (Category.id_comp _)
  · intro k y _
    refine ⟨y ≫ j, ⟨?_, ?_⟩, ?_⟩
    · intro l a z hz
      rw [← Category.assoc] at hz
      exact (disjoint_blocks _ _ hz.symm).elim
    · intro l a z hz
      have : Mono (simplicialJoinInr X Y) := mono_inr X Y
      rw [← Category.assoc, cancel_mono] at hz
      rw [← Category.assoc, hz]
    · intro t ht
      simpa only [Category.id_comp] using ht.2 (𝟙 _) y (Category.id_comp _)
  · intro p q x _ y _
    obtain ⟨t, ⟨hl, hr⟩, hu⟩ := h x y
    exact ⟨t, respectsPure_splice _ _ _ hl hr, fun u h ↦
      hu u ⟨h.1 _ x (splice_left x y), h.2 _ y (splice_right x y)⟩⟩

-- At each simplex use the unique extension. Its universal property gives
-- naturality without a case split on the simplex operator.
private def UniqueMixedSimplices.extension (h : UniqueMixedSimplices i j) :
    simplicialJoin X Y ⟶ W where
  app d := TypeCat.ofHom fun s ↦
    SSet.yonedaEquiv (h.simplex (SSet.yonedaEquiv.symm s)).exists.choose
  naturality := by
    rintro ⟨⟨n⟩⟩ ⟨⟨m⟩⟩ a
    apply ConcreteCategory.hom_ext
    intro z
    let s : Δ[n] ⟶ simplicialJoin X Y := SSet.yonedaEquiv.symm z
    let b := a.unop
    change SSet.yonedaEquiv
      (h.simplex (SSet.yonedaEquiv.symm ((simplicialJoin X Y).map b.op z))).exists.choose =
      W.map b.op (SSet.yonedaEquiv (h.simplex s).exists.choose)
    rw [← SSet.yonedaEquiv_symm_naturality_left, SSet.yonedaEquiv_naturality]
    exact congrArg SSet.yonedaEquiv ((h.simplex _).unique
      (h.simplex _).exists.choose_spec ((h.simplex s).exists.choose_spec.precomp _))

private theorem UniqueMixedSimplices.extension_spec (h : UniqueMixedSimplices i j)
    (s : Δ[n] ⟶ simplicialJoin X Y) : RespectsPure i j s (s ≫ h.extension) := by
  have he : s ≫ h.extension = (h.simplex s).exists.choose := by
    apply SSet.yonedaEquiv.injective
    change SSet.yonedaEquiv
      (h.simplex (SSet.yonedaEquiv.symm (SSet.yonedaEquiv s))).exists.choose = _
    rw [Equiv.symm_apply_apply]
  rw [he]
  exact (h.simplex _).exists.choose_spec

private theorem simplex_ext {T : SSet.{u}} {f g : T ⟶ W}
    (h : ∀ n (s : Δ[n] ⟶ T), s ≫ f = s ≫ g) : f = g := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro z
  obtain ⟨s, rfl⟩ := SSet.yonedaEquiv.surjective z
  exact congrArg SSet.yonedaEquiv (h n s)

/-- If all mixed simplices exist uniquely, the two maps extend uniquely
to a map from the join. No assumption on the pure simplices of the target
is needed for this assertion. -/
theorem UniqueMixedSimplices.existsUnique
    (h : UniqueMixedSimplices i j) :
    ∃! f : simplicialJoin X Y ⟶ W, simplicialJoinInl X Y ≫ f = i ∧
      simplicialJoinInr X Y ≫ f = j := by
  refine ⟨h.extension, ⟨simplex_ext ?_, simplex_ext ?_⟩, ?_⟩
  · intro n x
    simpa only [Category.id_comp, Category.assoc] using
      (h.extension_spec (x ≫ simplicialJoinInl X Y)).1 (𝟙 _) x (Category.id_comp _)
  · intro n y
    simpa only [Category.id_comp, Category.assoc] using
      (h.extension_spec (y ≫ simplicialJoinInr X Y)).2 (𝟙 _) y (Category.id_comp _)
  · rintro f ⟨hf, hg⟩
    apply simplex_ext
    intro n s
    refine (h.simplex s).unique ⟨?_, ?_⟩ (h.extension_spec s)
    · intro k a x hx
      rw [← Category.assoc, hx, Category.assoc, hf]
    · intro k a y hy
      rw [← Category.assoc, hy, Category.assoc, hg]

-- The two restrictions already fix the interval coordinate, even on mixed
-- simplices. This lets us compare cuts before comparing the two blocks.
private theorem endpoint_mixed (X Y : SSet.{u}) :
    UniqueMixedSimplices (endpoint X 0) (endpoint Y 1) := by
  intro p q x y
  refine ⟨splice x y ≫ color X Y, ⟨?_, ?_⟩, ?_⟩
  · rw [← Category.assoc, splice_left, Category.assoc, inl_color]
  · rw [← Category.assoc, splice_right, Category.assoc, inr_color]
  · rintro t ⟨hl, hr⟩
    apply (cancel_epi (simplicialJoinStdIso p q).hom).1
    apply simplicialJoinStd_hom_ext
    · rw [← Category.assoc, ← Category.assoc, simplicialJoinStdIso_inl, hl,
        ← Category.assoc, splice_left, Category.assoc, inl_color]
    · rw [← Category.assoc, ← Category.assoc, simplicialJoinStdIso_inr, hr,
        ← Category.assoc, splice_right, Category.assoc, inr_color]

private theorem injective_extension [Mono i] [Mono j] (f : simplicialJoin X Y ⟶ W)
    (hf : simplicialJoinInl X Y ≫ f = i) (hg : simplicialJoinInr X Y ≫ f = j)
    (c : W ⟶ Δ[1]) (hc : f ≫ c = color X Y)
    (s t : Δ[n] ⟶ simplicialJoin X Y) (e : s ≫ f = t ≫ f) : s = t := by
  have h : s ≫ color X Y = t ≫ color X Y := by
    rw [← hc, ← Category.assoc, e, Category.assoc]
  refine sameColor_induction (fun _ a b ↦ a ≫ f = b ≫ f → a = b)
    ?_ ?_ ?_ s t h e
  · intro k x z he
    rw [Category.assoc, Category.assoc, hf, cancel_mono] at he
    rw [he]
  · intro k y z he
    rw [Category.assoc, Category.assoc, hg, cancel_mono] at he
    rw [he]
  · intro p q x x' y y' he
    have hl := congrArg (fun a ↦ stdSimplex.map (inl' ⦋p⦌ ⦋q⦌) ≫ a) he
    have hr := congrArg (fun a ↦ stdSimplex.map (inr' ⦋p⦌ ⦋q⦌) ≫ a) he
    simp only [← Category.assoc, splice_left] at hl
    simp only [← Category.assoc, splice_right] at hr
    rw [Category.assoc, Category.assoc, hf, cancel_mono] at hl
    rw [Category.assoc, Category.assoc, hg, cancel_mono] at hr
    rw [hl, hr]

private theorem UniqueMixedSimplices.surjective_extension (h : UniqueMixedSimplices i j)
    (c : W ⟶ Δ[1])
    (hl : ∀ n (w : Δ[n] ⟶ W), w ≫ c = endpoint Δ[n] 0 → ∃ x, w = x ≫ i)
    (hr : ∀ n (w : Δ[n] ⟶ W), w ≫ c = endpoint Δ[n] 1 → ∃ y, w = y ≫ j)
    (f : simplicialJoin X Y ⟶ W)
    (hf : simplicialJoinInl X Y ≫ f = i) (hg : simplicialJoinInr X Y ≫ f = j)
    (w : Δ[n] ⟶ W) : ∃ s, s ≫ f = w := by
  let z := w ≫ c ≫ (simplicialJoinStdIso 0 0).inv
  refine sameColor_induction (fun k a _ ↦ ∀ t : Δ[k] ⟶ W, t ≫ c = a ≫ color Δ[0] Δ[0] →
    ∃ s, s ≫ f = t) ?_ ?_ ?_ z z rfl w (by
      unfold z
      rw [color_point, Category.assoc, Category.assoc,
        Iso.inv_hom_id, Category.comp_id])
  · intro k a _ t ht
    rw [Category.assoc, inl_color, pre_endpoint] at ht
    obtain ⟨x, rfl⟩ := hl k t ht
    exact ⟨x ≫ simplicialJoinInl X Y, by rw [Category.assoc, hf]⟩
  · intro k b _ t ht
    rw [Category.assoc, inr_color, pre_endpoint] at ht
    obtain ⟨y, rfl⟩ := hr k t ht
    exact ⟨y ≫ simplicialJoinInr X Y, by rw [Category.assoc, hg]⟩
  · intro p q a _ b _ t ht
    obtain ⟨x, hx⟩ := hl p (stdSimplex.map (inl' ⦋p⦌ ⦋q⦌) ≫ t) (by
      rw [Category.assoc, ht, ← Category.assoc, splice_left, Category.assoc,
        inl_color, pre_endpoint])
    obtain ⟨y, hy⟩ := hr q (stdSimplex.map (inr' ⦋p⦌ ⦋q⦌) ≫ t) (by
      rw [Category.assoc, ht, ← Category.assoc, splice_right, Category.assoc,
        inr_color, pre_endpoint])
    refine ⟨splice x y, (h x y).unique ⟨?_, ?_⟩ ⟨hx, hy⟩⟩
    · rw [← Category.assoc, splice_left, Category.assoc, hf]
    · rw [← Category.assoc, splice_right, Category.assoc, hg]

/-- The extension is an isomorphism when the two maps identify their
domains with the fibers of an interval coordinate over its endpoints. -/
theorem UniqueMixedSimplices.isIso [Mono i] [Mono j]
    (h : UniqueMixedSimplices i j) (c : W ⟶ Δ[1])
    (hc₀ : i ≫ c = SSet.const (stdSimplex.obj₀Equiv.symm 0))
    (hc₁ : j ≫ c = SSet.const (stdSimplex.obj₀Equiv.symm 1))
    (hl : ∀ n (w : Δ[n] ⟶ W), w ≫ c = SSet.const (stdSimplex.obj₀Equiv.symm 0) →
      ∃ x, w = x ≫ i)
    (hr : ∀ n (w : Δ[n] ⟶ W), w ≫ c = SSet.const (stdSimplex.obj₀Equiv.symm 1) →
      ∃ y, w = y ≫ j)
    (f : simplicialJoin X Y ⟶ W)
    (hf : simplicialJoinInl X Y ≫ f = i) (hg : simplicialJoinInr X Y ≫ f = j) : IsIso f := by
  have hc : f ≫ c = color X Y := by
    refine (endpoint_mixed X Y).existsUnique.unique ⟨?_, ?_⟩ ⟨inl_color _ _, inr_color _ _⟩
    · rw [← Category.assoc, hf]
      exact hc₀
    · rw [← Category.assoc, hg]
      exact hc₁
  apply (NatTrans.isIso_iff_isIso_app f).2
  rintro ⟨⟨n⟩⟩
  apply (CategoryTheory.isIso_iff_bijective _).2
  constructor
  · intro a b hab
    obtain ⟨s, rfl⟩ := SSet.yonedaEquiv.surjective a
    obtain ⟨t, rfl⟩ := SSet.yonedaEquiv.surjective b
    exact congrArg SSet.yonedaEquiv (injective_extension f hf hg c hc s t
      (SSet.yonedaEquiv.injective hab))
  · intro a
    obtain ⟨w, rfl⟩ := SSet.yonedaEquiv.surjective a
    obtain ⟨s, rfl⟩ := h.surjective_extension c hl hr f hf hg w
    exact ⟨SSet.yonedaEquiv s, rfl⟩

end

end LeanFormalizations.Quasicategories
