module

import all LeanFormalizations.Quasicategories.TwistedArrowCenteredBoundary
import all LeanFormalizations.Quasicategories.TwistedArrowMappingSpace
import all LeanFormalizations.Quasicategories.TwistedArrowHorn

/-!
# Faces of the centered double ordinal

The first block and the reversed last block have the same index set.
A face operator acts on both sets of labels, leaving the middle vertex fixed.
-/

open CategoryTheory Opposite
open scoped Simplicial
universe u

namespace LeanFormalizations.Quasicategories.TwistedArrowCenteredBoundary

open SSet AugmentedSimplexCategory

private theorem splitVertex {n : ℕ} (v : Vertex n) :
    (∃ i, left i = v) ∨ v = middle n ∨ (∃ i, right i = v) := by
  by_cases h : v.val < n + 1
  · exact Or.inl ⟨⟨v.val, h⟩, Fin.ext rfl⟩
  by_cases h' : v.val = n + 1
  · exact Or.inr (.inl (Fin.ext h'))
  refine Or.inr (.inr ⟨⟨n + 1 + n + 1 - v.val, by omega⟩, ?_⟩)
  apply Fin.ext
  simp only [right]
  omega

private theorem leftFormula {d : SimplexCategory} (i : Fin (d.len + 1)) :
    (inl' d ⦋0⦌ ≫ includeSuffixPointOrdinal.app d).toOrderHom i = left i := by
  change (inl' (suffixPointOrdinal.obj d) d).toOrderHom ((inl' d ⦋0⦌).toOrderHom i) = _
  apply Fin.ext
  rw [inl'_eval, inl'_eval]
  rfl

private theorem middleFormula (d : SimplexCategory) :
    (inr' d ⦋0⦌ ≫ includeSuffixPointOrdinal.app d).toOrderHom 0 = middle d.len := by
  change (inl' (suffixPointOrdinal.obj d) d).toOrderHom ((inr' d ⦋0⦌).toOrderHom 0) = _
  apply Fin.ext
  rw [inl'_eval, inr'_eval]
  rfl

private theorem rightFormula {d : SimplexCategory} (i : Fin (d.len + 1)) :
    (inr' (suffixPointOrdinal.obj d) d).toOrderHom i.rev = right i := by
  apply Fin.ext
  rw [inr'_eval]
  change d.len + 1 + 1 + i.rev.val = d.len + 1 + d.len + 1 - i.val
  rw [Fin.val_rev]
  omega

private theorem map_left {d e : SimplexCategory} (f : d ⟶ e) (i : Fin (d.len + 1)) :
    (centeredTwistedOrdinal.map f).toOrderHom (left i) = left (f.toOrderHom i) := by
  have h : (inl' d ⦋0⦌ ≫ includeSuffixPointOrdinal.app d) ≫ centeredTwistedOrdinal.map f =
      f ≫ inl' e ⦋0⦌ ≫ includeSuffixPointOrdinal.app e := by
    rw [Category.assoc, ← includeSuffixPointOrdinal.naturality, ← Category.assoc]
    erw [inl_comp_tensorHomOf f (𝟙 ⦋0⦌), Category.assoc]
  rw [← leftFormula (d := d), ← leftFormula (d := e)]
  exact congrArg (fun g ↦ g.toOrderHom i) h

private theorem map_middle {d e : SimplexCategory} (f : d ⟶ e) :
    (centeredTwistedOrdinal.map f).toOrderHom (middle d.len) = middle e.len := by
  have h : (inr' d ⦋0⦌ ≫ includeSuffixPointOrdinal.app d) ≫ centeredTwistedOrdinal.map f =
      inr' e ⦋0⦌ ≫ includeSuffixPointOrdinal.app e := by
    rw [Category.assoc, ← includeSuffixPointOrdinal.naturality, ← Category.assoc]
    erw [inr_comp_tensorHomOf f (𝟙 ⦋0⦌), Category.id_comp]
  rw [← middleFormula d, ← middleFormula e]
  exact congrArg (fun g ↦ g.toOrderHom 0) h

private theorem map_right {d e : SimplexCategory} (f : d ⟶ e) (i : Fin (d.len + 1)) :
    (centeredTwistedOrdinal.map f).toOrderHom (right i) = right (f.toOrderHom i) := by
  have h : inr' (suffixPointOrdinal.obj d) d ≫ centeredTwistedOrdinal.map f =
      SimplexCategory.rev.map f ≫ inr' (suffixPointOrdinal.obj e) e :=
    inr_comp_tensorHomOf (suffixPointOrdinal.map f) (SimplexCategory.rev.map f)
  have hp := congrArg (fun g ↦ g.toOrderHom i.rev) h
  change (centeredTwistedOrdinal.map f).toOrderHom
    ((inr' (suffixPointOrdinal.obj d) d).toOrderHom i.rev) =
      (inr' (suffixPointOrdinal.obj e) e).toOrderHom
        ((SimplexCategory.rev.map f).toOrderHom i.rev) at hp
  simpa only [SimplexCategory.rev_map_apply, Fin.rev_rev, rightFormula] using hp

private theorem centeredMono {d e : SimplexCategory} (f : d ⟶ e) [Mono f] :
    Mono (centeredTwistedOrdinal.map f) := by
  rw [SimplexCategory.mono_iff_injective]
  have hf := (SimplexCategory.mono_iff_injective (f := f)).1 inferInstance
  intro x y h
  rcases splitVertex (n := d.len) x with ⟨i, rfl⟩ | rfl | ⟨i, rfl⟩ <;>
    rcases splitVertex (n := d.len) y with ⟨j, rfl⟩ | rfl | ⟨j, rfl⟩ <;>
    simp only [map_left, map_middle, map_right] at h
  · exact congrArg left (hf (Fin.ext (congrArg (fun t : Vertex e.len ↦ t.val) h)))
  · exact ((left_lt_middle _).ne h).elim
  · exact (left_ne_right _ _ h).elim
  · exact ((left_lt_middle _).ne h.symm).elim
  · rfl
  · exact ((middle_lt_right _).ne h).elim
  · exact (left_ne_right _ _ h.symm).elim
  · exact ((middle_lt_right _).ne h.symm).elim
  · exact congrArg right (hf (right_injective _ h))

private theorem range_left {d e : SimplexCategory} (f : d ⟶ e) (i : Fin (e.len + 1)) :
    left i ∈ Set.range (centeredTwistedOrdinal.map f).toOrderHom ↔
      i ∈ Set.range f.toOrderHom := by
  constructor
  · rintro ⟨v, h⟩
    rcases splitVertex (n := d.len) v with ⟨j, rfl⟩ | rfl | ⟨j, rfl⟩
    · rw [map_left] at h
      exact ⟨j, Fin.ext (congrArg (fun t : Vertex e.len ↦ t.val) h)⟩
    · rw [map_middle] at h
      exact ((left_lt_middle i).ne h.symm).elim
    · rw [map_right] at h
      exact (left_ne_right _ _ h.symm).elim
  · rintro ⟨j, rfl⟩
    exact ⟨left j, map_left f j⟩

private theorem range_right {d e : SimplexCategory} (f : d ⟶ e) (i : Fin (e.len + 1)) :
    right i ∈ Set.range (centeredTwistedOrdinal.map f).toOrderHom ↔
      i ∈ Set.range f.toOrderHom := by
  constructor
  · rintro ⟨v, h⟩
    rcases splitVertex (n := d.len) v with ⟨j, rfl⟩ | rfl | ⟨j, rfl⟩
    · rw [map_left] at h
      exact (left_ne_right _ _ h).elim
    · rw [map_middle] at h
      exact ((middle_lt_right i).ne h).elim
    · rw [map_right] at h
      exact ⟨j, right_injective _ h⟩
  · rintro ⟨j, rfl⟩
    exact ⟨right j, map_right f j⟩

open TwistedArrowHorn (simplex_mono_with_range simplex_factors_through_mono
  simplex_range_comp_subset)

/-- Two presentations meeting the first block admit a common boundary
presentation. The residual case lies entirely in the constant suffix. -/
private theorem commonFactor {d e₁ e₂ k : SimplexCategory}
    (f : e₁ ⟶ k) (g : e₂ ⟶ k) [Mono f] [Mono g]
    (a : d ⟶ centeredTwistedOrdinal.obj e₁) (b : d ⟶ centeredTwistedOrdinal.obj e₂)
    (h : a ≫ centeredTwistedOrdinal.map f = b ≫ centeredTwistedOrdinal.map g)
    (hl : ∃ i, left i ∈ Set.range (a ≫ centeredTwistedOrdinal.map f).toOrderHom) :
    ∃ (e : SimplexCategory) (p : e ⟶ e₁) (q : e ⟶ e₂) (c : d ⟶ centeredTwistedOrdinal.obj e),
      p ≫ f = q ≫ g ∧ c ≫ centeredTwistedOrdinal.map p = a ∧
        c ≫ centeredTwistedOrdinal.map q = b := by
  classical
  let S := Finset.univ.filter fun z ↦ z ∈ Set.range f.toOrderHom ∧ z ∈ Set.range g.toOrderHom
  have ha := simplex_range_comp_subset a (centeredTwistedOrdinal.map f)
  have hb := simplex_range_comp_subset b (centeredTwistedOrdinal.map g)
  rw [← h] at hb
  obtain ⟨i, hi⟩ := hl
  have hn : S.Nonempty := ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _,
    (range_left f i).1 (ha hi), (range_left g i).1 (hb hi)⟩⟩
  obtain ⟨e, r, hrMono, hr⟩ := simplex_mono_with_range (d := k) S hn
  let : Mono r := hrMono
  obtain ⟨p, hp⟩ := simplex_factors_through_mono r f (by
    rw [hr]
    exact fun _ hx ↦ (Finset.mem_filter.1 hx).2.1)
  obtain ⟨q, hq⟩ := simplex_factors_through_mono r g (by
    rw [hr]
    exact fun _ hx ↦ (Finset.mem_filter.1 hx).2.2)
  have hc : Set.range (a ≫ centeredTwistedOrdinal.map f).toOrderHom ⊆
      Set.range (centeredTwistedOrdinal.map r).toOrderHom := by
    intro z hz
    rcases splitVertex (n := k.len) z with ⟨j, rfl⟩ | rfl | ⟨j, rfl⟩
    · rw [range_left, hr]
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (range_left f j).1 (ha hz), (range_left g j).1 (hb hz)⟩
    · exact ⟨middle e.len, map_middle r⟩
    · rw [range_right, hr]
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (range_right f j).1 (ha hz), (range_right g j).1 (hb hz)⟩
  let : Mono (centeredTwistedOrdinal.map r) := centeredMono r
  obtain ⟨c, hcr⟩ := simplex_factors_through_mono _ (centeredTwistedOrdinal.map r) hc
  let : Mono (centeredTwistedOrdinal.map f) := centeredMono f
  let : Mono (centeredTwistedOrdinal.map g) := centeredMono g
  refine ⟨e, p, q, c, hp.trans hq.symm, ?_, ?_⟩
  · apply (cancel_mono (centeredTwistedOrdinal.map f)).1
    rw [Category.assoc, ← Functor.map_comp, hp, hcr]
  · apply (cancel_mono (centeredTwistedOrdinal.map g)).1
    rw [Category.assoc, ← Functor.map_comp, hq, hcr, h]

private theorem suffix_val (d : SimplexCategory) (i : Fin ((suffixPointOrdinal.obj d).len + 1)) :
    ((includeSuffixPointOrdinal.app d).toOrderHom i).val = i.val := by
  change ((inl' (suffixPointOrdinal.obj d) d).toOrderHom i).val = _
  rw [inl'_eval]
  rfl

private theorem target_val (d : SimplexCategory)
    (i : Fin ((prefixPointReversedOrdinal.obj d).len + 1)) :
    ((includeCenteredTargetOrdinal.app d).toOrderHom i).val = d.len + 1 + i.val := by
  have split : (inl' ⦋0⦌ d).toOrderHom 0 = i ∨
      ∃ j, (inr' ⦋0⦌ d).toOrderHom j = i := by
    by_cases hi : i.val = 0
    · left
      apply Fin.ext
      rw [inl'_eval, hi]
      rfl
    right
    have hb : i.val < 0 + d.len + 1 + 1 := i.isLt
    refine ⟨⟨i.val - 1, by omega⟩, Fin.ext ?_⟩
    rw [inr'_eval]
    change 1 + (i.val - 1) = i.val
    omega
  rcases split with rfl | ⟨j, rfl⟩
  · change ((inl' ⦋0⦌ d ≫ includeCenteredTargetOrdinal.app d).toOrderHom 0).val = _
    rw [← includeSuffixPointOrdinal_tip, middleFormula, inl'_eval]
    rfl
  · have h : inr' ⦋0⦌ d ≫ includeCenteredTargetOrdinal.app d =
        inr' (suffixPointOrdinal.obj d) d :=
      (inr_comp_tensorHomOf (inr' d ⦋0⦌) (𝟙 d)).trans (Category.id_comp _)
    change ((inr' ⦋0⦌ d ≫ includeCenteredTargetOrdinal.app d).toOrderHom j).val = _
    rw [h, inr'_eval, inr'_eval]
    change d.len + 1 + 1 + j.val = d.len + 1 + (1 + j.val)
    omega

private theorem target_mono (d : SimplexCategory) : Mono (includeCenteredTargetOrdinal.app d) := by
  rw [SimplexCategory.mono_iff_injective]
  intro a b h
  have e := congrArg Fin.val h
  rw [target_val, target_val] at e
  exact Fin.ext (Nat.add_left_cancel e)

private theorem target_range (d : SimplexCategory) (v : Vertex d.len) :
    v ∈ Set.range (includeCenteredTargetOrdinal.app d).toOrderHom ↔ middle d.len ≤ v := by
  constructor
  · rintro ⟨i, rfl⟩
    rw [Fin.le_def, target_val]
    exact Nat.le_add_right _ _
  · intro h
    have hv : d.len + 1 ≤ v.val := h
    have hlen : (prefixPointReversedOrdinal.obj d).len = 0 + d.len + 1 := rfl
    refine ⟨⟨v.val - (d.len + 1), by rw [hlen]; omega⟩, Fin.ext ?_⟩
    rw [target_val]
    exact Nat.add_sub_of_le hv

private theorem tip_left (d : SimplexCategory) (i : Fin (d.len + 1)) :
    (includeTwistedOrdinal.app d).toOrderHom (TwistedArrowHorn.leftVertex i) = left i := by
  have h : inl' d d ≫ includeTwistedOrdinal.app d = inl' d ⦋0⦌ ≫ includeSuffixPointOrdinal.app d :=
    inl_comp_tensorHomOf (inl' d ⦋0⦌) (𝟙 d)
  rw [← TwistedArrowHorn.inl_apply (d := d), ← leftFormula (d := d)]
  exact congrArg (fun g ↦ g.toOrderHom i) h

private theorem tip_right (d : SimplexCategory) (i : Fin (d.len + 1)) :
    (includeTwistedOrdinal.app d).toOrderHom (TwistedArrowHorn.rightVertex i) = right i := by
  have h : inr' d d ≫ includeTwistedOrdinal.app d = inr' (suffixPointOrdinal.obj d) d :=
    (inr_comp_tensorHomOf (inl' d ⦋0⦌) (𝟙 d)).trans (Category.id_comp _)
  rw [← TwistedArrowHorn.inr_rev_apply (d := d), ← rightFormula (d := d)]
  exact congrArg (fun g ↦ g.toOrderHom i.rev) h

/-- The prescribed full face is either the slice or the twisted simplex. -/
private inductive Side where
  | slice
  | twisted

private def Side.ordinal : Side → SimplexCategory ⥤ SimplexCategory
  | .slice => suffixPointOrdinal
  | .twisted => twistedArrowOrdinal

private def Side.inc : (s : Side) → s.ordinal ⟶ centeredTwistedOrdinal
  | .slice => includeSuffixPointOrdinal
  | .twisted => includeTwistedOrdinal

private def Side.contains {n : ℕ} (s : Side) (v : Vertex n) : Prop :=
  match s with
  | .slice => v ≤ middle n
  | .twisted => v ≠ middle n

private theorem Side.inc_mono (s : Side) (d : SimplexCategory) : Mono (s.inc.app d) := by
  cases s
  · change Mono (includeSuffixPointOrdinal.app d)
    rw [SimplexCategory.mono_iff_injective]
    intro a b h
    exact Fin.ext ((suffix_val d a).symm.trans ((congrArg Fin.val h).trans (suffix_val d b)))
  · change Mono (includeTwistedOrdinal.app d)
    rw [SimplexCategory.mono_iff_injective]
    intro a b h
    rcases TwistedArrowHorn.left_or_right (n := d.len) a with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
      rcases TwistedArrowHorn.left_or_right (n := d.len) b with ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
      simp only [tip_left, tip_right] at h
    · exact congrArg TwistedArrowHorn.leftVertex
        (Fin.ext (congrArg (fun v : Vertex d.len ↦ v.val) h))
    · exact (left_ne_right _ _ h).elim
    · exact (left_ne_right _ _ h.symm).elim
    · exact congrArg TwistedArrowHorn.rightVertex (right_injective _ h)

private theorem Side.inc_range (s : Side) (d : SimplexCategory) (v : Vertex d.len) :
    v ∈ Set.range (s.inc.app d).toOrderHom ↔ s.contains v := by
  cases s
  · change v ∈ Set.range (includeSuffixPointOrdinal.app d).toOrderHom ↔ v ≤ middle d.len
    constructor
    · rintro ⟨i, rfl⟩
      rw [Fin.le_def, suffix_val]
      exact Nat.le_of_lt_succ i.isLt
    · intro hv
      exact ⟨⟨v.val, Nat.lt_succ_of_le hv⟩, Fin.ext (suffix_val d _)⟩
  · change v ∈ Set.range (includeTwistedOrdinal.app d).toOrderHom ↔ v ≠ middle d.len
    constructor
    · rintro ⟨i, rfl⟩
      rcases TwistedArrowHorn.left_or_right (n := d.len) i with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · rw [tip_left]
        exact (left_lt_middle _).ne
      · rw [tip_right]
        exact (middle_lt_right _).ne'
    · intro h
      rcases splitVertex v with ⟨j, rfl⟩ | rfl | ⟨j, rfl⟩
      · exact ⟨_, tip_left d j⟩
      · exact (h rfl).elim
      · exact ⟨_, tip_right d j⟩

/-- The inclusion of the prescribed face is cartesian on ordinal maps. -/
private theorem Side.factor (s : Side) {d e k : SimplexCategory} (f : e ⟶ k)
    (a : d ⟶ centeredTwistedOrdinal.obj e) (b : d ⟶ s.ordinal.obj k)
    (h : a ≫ centeredTwistedOrdinal.map f = b ≫ s.inc.app k) :
    ∃ c : d ⟶ s.ordinal.obj e, c ≫ s.inc.app e = a ∧ c ≫ s.ordinal.map f = b := by
  let : Mono (s.inc.app e) := s.inc_mono e
  let : Mono (s.inc.app k) := s.inc_mono k
  have ha : Set.range a.toOrderHom ⊆ Set.range (s.inc.app e).toOrderHom := by
    rintro _ ⟨j, rfl⟩
    rw [s.inc_range]
    have hj : (centeredTwistedOrdinal.map f).toOrderHom (a.toOrderHom j) ∈
        Set.range (s.inc.app k).toOrderHom :=
      ⟨b.toOrderHom j, congrArg (fun g ↦ g.toOrderHom j) h.symm⟩
    rw [s.inc_range] at hj
    rcases splitVertex (n := e.len) (a.toOrderHom j) with ⟨i, hi⟩ | hi | ⟨i, hi⟩
    · rw [← hi]
      cases s
      · exact (left_lt_middle i).le
      · exact (left_lt_middle i).ne
    · rw [hi, map_middle] at hj
      rw [hi]
      cases s
      · exact le_rfl
      · exact (hj rfl).elim
    · rw [← hi, map_right] at hj
      rw [← hi]
      cases s
      · exact (not_le_of_gt (middle_lt_right _) hj).elim
      · exact (middle_lt_right i).ne'
  obtain ⟨c, hc⟩ := simplex_factors_through_mono a _ ha
  refine ⟨c, hc, (cancel_mono (s.inc.app k)).1 ?_⟩
  rw [Category.assoc, s.inc.naturality, ← Category.assoc, hc, h]

private theorem suffix_factor {d e : SimplexCategory} (a : d ⟶ centeredTwistedOrdinal.obj e)
    (h : ¬ ∃ i, left i ∈ Set.range a.toOrderHom) :
    ∃ c : d ⟶ prefixPointReversedOrdinal.obj e, c ≫ includeCenteredTargetOrdinal.app e = a := by
  let : Mono (includeCenteredTargetOrdinal.app e) := target_mono e
  apply simplex_factors_through_mono
  intro z hz
  rw [target_range]
  rcases splitVertex (n := e.len) z with ⟨i, rfl⟩ | rfl | ⟨i, rfl⟩
  · exact (h ⟨i, hz⟩).elim
  · exact le_rfl
  · exact (middle_lt_right _).le

private theorem noLeft_of_comp {d e k : SimplexCategory} (f : e ⟶ k)
    (a : d ⟶ centeredTwistedOrdinal.obj e)
    (h : ¬ ∃ i, left i ∈ Set.range (a ≫ centeredTwistedOrdinal.map f).toOrderHom) :
    ¬ ∃ i, left i ∈ Set.range a.toOrderHom := by
  rintro ⟨i, j, hj⟩
  apply h
  refine ⟨f.toOrderHom i, j, ?_⟩
  exact (congrArg (centeredTwistedOrdinal.map f).toOrderHom hj).trans (map_left f i)

private def Side.domain (s : Side) (n : ℕ) : (Δ[n + 1 + n + 1] : SSet.{u}).Subcomplex :=
  match s with
  | .slice => sliceDomain n
  | .twisted => twistedDomain n

private theorem Side.mem_domain (s : Side) {n : ℕ} {d : SimplexCategory}
    (a : d ⟶ centeredTwistedOrdinal.obj ⦋n⦌) :
    stdSimplex.objEquiv.symm a ∈ (s.domain.{u} n).obj (op d) ↔
      (∀ j, s.contains (n := n) (a.toOrderHom j)) ∨
      (∀ j, middle n ≤ a.toOrderHom j) ∨
      ∃ i : Fin (n + 1), left i ∉ Set.range a.toOrderHom ∧ right i ∉ Set.range a.toOrderHom := by
  cases d with
  | mk k =>
    let v : (Δ[n + 1 + n + 1] : SSet.{u}) _⦋k⦌ := stdSimplex.objEquiv.symm a
    have hface (S : Finset (Vertex n)) :
        v ∈ (stdSimplex.face S).obj (op ⦋k⦌) ↔ ∀ j : Fin (k + 1), a.toOrderHom j ∈ S :=
      stdSimplex.mem_face_iff S v
    change v ∈ (s.domain n).obj (op ⦋k⦌) ↔ _
    have hr (z : Vertex n) : z ∈ rightArm n ↔ middle n ≤ z := by
      rw [rightArm, Finset.mem_filter, and_iff_right (Finset.mem_univ _)]
    cases s <;>
      simp only [Side.domain, sliceDomain, twistedDomain, Subfunctor.iSup_obj, Set.mem_iUnion,
        hface, Cover, Sum.exists, Fin.exists_fin_two, sliceFace, twistedFace, ite_true,
        leftArm, doubledFace, Side.contains, Finset.mem_filter,
        Finset.mem_univ, true_and, Finset.mem_erase, and_true, or_assoc, SimplexCategory.len_mk,
        Set.mem_range, not_exists, ← forall_and]
    all_goals
      constructor
      · rintro (h | h | ⟨i, h⟩)
        · exact Or.inl h
        · exact Or.inr (.inl fun j ↦ (hr _).1 (h j))
        · exact Or.inr (.inr ⟨i, fun j ↦ (h j).symm⟩)
      · rintro (h | h | ⟨i, h⟩)
        · exact Or.inl h
        · exact Or.inr (.inl fun j ↦ (hr _).2 (h j))
        · exact Or.inr (.inr ⟨i, fun j ↦ (h j).symm⟩)

end LeanFormalizations.Quasicategories.TwistedArrowCenteredBoundary
