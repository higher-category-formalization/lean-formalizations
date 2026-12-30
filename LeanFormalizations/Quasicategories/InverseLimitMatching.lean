module

public import Mathlib.AlgebraicTopology.ModelCategory.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.CategoryTheory.Whiskering
public import Mathlib.Order.Zorn
public import Mathlib.Order.UpperLower.Basic
import Mathlib.Order.WellFounded

/-!
# Relative matching maps of well-founded inverse diagrams

For a diagram on the opposite of a well-founded partial order, the
matching object at an index is the limit over all strictly smaller indices.
Lifting against the relative matching comparisons gives a lift on the
actual limit over any lower set of indices. This is an ingredient for the
transfinite strict extension-fibre argument in the proof of HTT A.3.2.24,
following the source investigation of A.3.2.26.

Upstreamed from the independently reviewed HTT Book stack at
`6fb00e15f2bdfc6c853ba3f1f26b6d16245ef6c4`, for the native Shared lock.
-/

@[expose] public section

open CategoryTheory Limits Opposite HomotopicalAlgebra

universe u v w

namespace LeanFormalizations.Quasicategories.InverseLimitMatching

noncomputable section

section Families

variable {J : Type w} [PartialOrder J] {T : J → Type v}
variable (r : ∀ {j k : J}, j ≤ k → T k → T j) (S : Set J)

private structure PartialFamily where
  dom : Set J
  lower : IsLowerSet dom
  subset : dom ⊆ S
  value : ∀ j ∈ dom, T j
  compatible : ∀ {j k : J} (h : j ≤ k) (hj : j ∈ dom) (hk : k ∈ dom),
    r h (value k hk) = value j hj

namespace PartialFamily

private instance : Preorder (PartialFamily r S) where
  le a b := ∃ h : a.dom ⊆ b.dom, ∀ j (hj : j ∈ a.dom), a.value j hj = b.value j (h hj)
  le_refl a := ⟨fun _ h ↦ h, fun _ _ ↦ rfl⟩
  le_trans a b c hab hbc :=
    ⟨fun _ h ↦ hbc.choose (hab.choose h), fun j hj ↦
      (hab.choose_spec j hj).trans (hbc.choose_spec j (hab.choose hj))⟩

private instance : Nonempty (PartialFamily r S) :=
  ⟨⟨∅, isLowerSet_empty, Set.empty_subset _, fun _ h ↦ h.elim,
    fun _ hj _ ↦ hj.elim⟩⟩

private theorem chain_bddAbove (c : Set (PartialFamily r S)) (hc : IsChain (· ≤ ·) c)
    (_ : c.Nonempty) : BddAbove c := by
  classical
  let U : Set J := ⋃ a : c, a.val.dom
  let chosen (j : J) (hj : j ∈ U) : c := (Set.mem_iUnion.mp hj).choose
  have hchosen (j : J) (hj : j ∈ U) : j ∈ (chosen j hj).val.dom := (Set.mem_iUnion.mp hj).choose_spec
  let v (j : J) (hj : j ∈ U) : T j := (chosen j hj).val.value j (hchosen j hj)
  have recover (a : c) (j : J) (hj : j ∈ a.val.dom) (hU : j ∈ U) :
      v j hU = a.val.value j hj := by
    let b := chosen j hU
    rcases hc.total b.property a.property with h | h
    · obtain ⟨hdom, hv⟩ := h
      exact hv j (hchosen j hU)
    · obtain ⟨hdom, hv⟩ := h
      exact (hv j hj).symm
  let upper : PartialFamily r S := {
    dom := U
    lower := by
      intro j k h hk
      obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hk
      exact Set.mem_iUnion.mpr ⟨a, a.val.lower h ha⟩
    subset := by
      intro j hj
      obtain ⟨a, ha⟩ := Set.mem_iUnion.mp hj
      exact a.val.subset ha
    value := v
    compatible := by
      intro j k h hj hk
      let a := chosen k hk
      have hk' := hchosen k hk
      have hj' := a.val.lower h hk'
      rw [recover a j hj' hj, recover a k hk' hk]
      exact a.val.compatible h hj' hk' }
  refine ⟨upper, fun a ha ↦ ?_⟩
  have hs : a.dom ⊆ U := fun j hj ↦ Set.mem_iUnion.mpr ⟨⟨a, ha⟩, hj⟩
  exact ⟨hs, fun j hj ↦ (recover ⟨a, ha⟩ j hj (hs hj)).symm⟩

end PartialFamily

/-- A compatible family over a lower set of a well-founded partial order can be
constructed whenever each compatible family on the strict predecessors extends
one more stage. This includes the empty lower set. -/
private theorem exists_compatibleFamily [WellFoundedLT J] (hS : IsLowerSet S)
    (rid : ∀ (j : J) (x : T j), r (le_refl j) x = x)
    (extend : ∀ j ∈ S, ∀ (f : ∀ k : J, k < j → T k),
      (∀ {a b : J} (h : a ≤ b) (ha : a < j) (hb : b < j), r h (f b hb) = f a ha) →
        ∃ x : T j, ∀ k (hk : k < j), r hk.le x = f k hk) :
    ∃ f : ∀ j ∈ S, T j, ∀ {j k : J} (h : j ≤ k) (hj : j ∈ S) (hk : k ∈ S),
      r h (f k hk) = f j hj := by
  classical
  obtain ⟨p, hp⟩ := zorn_le_nonempty (α := PartialFamily r S) (PartialFamily.chain_bddAbove r S)
  have hfull : S ⊆ p.dom := by
    intro j hj
    by_contra hn
    obtain ⟨m, hm, hmin⟩ := wellFounded_lt.has_min (S \ p.dom) ⟨j, hj, hn⟩
    have hprev (k : J) (hk : k < m) : k ∈ p.dom := by
      by_contra hnot
      exact hmin k ⟨hS hk.le hm.1, hnot⟩ hk
    obtain ⟨x, hx⟩ := extend m hm.1 (fun k hk ↦ p.value k (hprev k hk))
      (fun h ha hb ↦ p.compatible h (hprev _ ha) (hprev _ hb))
    let U := insert m p.dom
    let v (k : J) (hk : k ∈ U) : T k :=
      if he : k = m then he.symm ▸ x else p.value k ((Set.mem_insert_iff.mp hk).resolve_left he)
    have vold (k : J) (hk : k ∈ p.dom) (hU : k ∈ U) : v k hU = p.value k hk := by
      have hne : k ≠ m := fun he ↦ hm.2 (he ▸ hk)
      simp [v, hne]
    have vnew (hU : m ∈ U) : v m hU = x := by simp [v]
    let q : PartialFamily r S := {
      dom := U
      lower := by
        intro b a hab hb
        rcases Set.mem_insert_iff.mp hb with hbm | hb'
        · subst b
          rcases lt_or_eq_of_le hab with hlt | he
          · exact Set.mem_insert_of_mem _ (hprev a hlt)
          · subst a
            exact Set.mem_insert _ _
        · exact Set.mem_insert_of_mem _ (p.lower hab hb')
      subset := by
        intro a ha
        rcases Set.mem_insert_iff.mp ha with ham | ha'
        · subst a
          exact hm.1
        · exact p.subset ha'
      value := v
      compatible := by
        intro a b hab ha hb
        rcases Set.mem_insert_iff.mp hb with hbm | hb'
        · subst b
          rw [vnew hb]
          rcases Set.mem_insert_iff.mp ha with ham | ha'
          · subst a
            rw [vnew ha]
            exact rid m x
          · rw [vold a ha' ha]
            exact hx a (lt_of_le_of_ne hab (fun he ↦ hm.2 (he ▸ ha')))
        · rw [vold b hb' hb, vold a (p.lower hab hb') ha]
          exact p.compatible hab _ _ }
    have he : p ≤ q := ⟨fun _ hk ↦ Set.mem_insert_of_mem _ hk, fun k hk ↦
      (vold k hk (Set.mem_insert_of_mem _ hk)).symm⟩
    exact hm.2 ((hp he).choose (Set.mem_insert _ _))
  exact ⟨fun j hj ↦ p.value j (hfull hj), fun h hj hk ↦ p.compatible h (hfull hj) (hfull hk)⟩

end Families

variable {C : Type u} [Category.{v} C] {J : Type w} [PartialOrder J]
variable [HasLimitsOfSize.{w,w} C]

/-- Restrict an inverse diagram to a full subcategory on the indicated indices. -/
abbrev restrict (F : Jᵒᵖ ⥤ C) (S : Set J) : Sᵒᵖ ⥤ C := S.mono_coe.functor.op ⋙ F

/-- The restricted natural transformation has the original components. -/
abbrev restrictMap {F G : Jᵒᵖ ⥤ C} (η : F ⟶ G) (S : Set J) : restrict F S ⟶ restrict G S :=
  Functor.whiskerLeft S.mono_coe.functor.op η

/-- The actual matching object at `j`, formed from all strictly smaller indices. -/
abbrev matchingObject (F : Jᵒᵖ ⥤ C) (j : J) := limit (restrict F (Set.Iio j))

/-- The actual matching map, with its original restriction maps as the limit legs. -/
def matchingMap (F : Jᵒᵖ ⥤ C) (j : J) : F.obj (op j) ⟶ matchingObject F j :=
  limit.lift (restrict F (Set.Iio j)) (Cone.mk (F := restrict F (Set.Iio j)) _ {
    app k := F.map (homOfLE k.unop.property.le).op
    naturality k l a := by
      change 𝟙 _ ≫ _ = F.map (homOfLE k.unop.property.le).op ≫
        F.map ((Set.Iio j).mono_coe.functor.op.map a)
      rw [Category.id_comp, ← F.map_comp]
      exact congrArg F.map (Subsingleton.elim _ _) })

@[reassoc (attr := simp)] theorem matchingMap_π (F : Jᵒᵖ ⥤ C) (j : J) (k : (Set.Iio j)ᵒᵖ) :
    matchingMap F j ≫ limit.π (restrict F (Set.Iio j)) k = F.map (homOfLE k.unop.property.le).op :=
  by
    unfold matchingMap
    rw [limit.lift_π]

/-- A natural transformation commutes with the actual matching maps. -/
theorem matchingMap_naturality {F G : Jᵒᵖ ⥤ C} (η : F ⟶ G) (j : J) :
    matchingMap F j ≫ limMap (restrictMap η (Set.Iio j)) = η.app (op j) ≫ matchingMap G j := by
  apply limit.hom_ext
  intro k
  rw [Category.assoc, limMap_π, matchingMap_π_assoc, Category.assoc, matchingMap_π]
  exact η.naturality (homOfLE k.unop.property.le).op

variable [HasPullbacks C]

/-- The relative matching comparison to the actual pullback of the matching
objects and the target at the original index. -/
def relativeComparison {F G : Jᵒᵖ ⥤ C} (η : F ⟶ G) (j : J) :
    F.obj (op j) ⟶ pullback (limMap (restrictMap η (Set.Iio j))) (matchingMap G j) :=
  pullback.lift (matchingMap F j) (η.app (op j)) (matchingMap_naturality η j)

@[reassoc (attr := simp)] theorem relativeComparison_fst {F G : Jᵒᵖ ⥤ C} (η : F ⟶ G) (j : J) :
    relativeComparison η j ≫ pullback.fst _ _ = matchingMap F j := pullback.lift_fst ..

@[reassoc (attr := simp)] theorem relativeComparison_snd {F G : Jᵒᵖ ⥤ C} (η : F ⟶ G) (j : J) :
    relativeComparison η j ≫ pullback.snd _ _ = η.app (op j) := pullback.lift_snd ..

set_option backward.isDefEq.respectTransparency false in
/-- A lift against every actual relative matching comparison gives a lift against
 the map of limits over any lower subset. No assumption is made on the cardinality
 of the order or on continuity of the two diagrams. -/
theorem hasLiftingProperty_limitMap_of_relativeComparisons [WellFoundedLT J]
    {F G : Jᵒᵖ ⥤ C} (η : F ⟶ G) {S : Set J} (hS : IsLowerSet S)
    {A B : C} (i : A ⟶ B)
    (h : ∀ j ∈ S, HasLiftingProperty i (relativeComparison η j)) :
    HasLiftingProperty i (limMap (restrictMap η S)) where
  sq_hasLift {a b} sq := by
    let aAt (j : S) : A ⟶ F.obj (op j.val) := a ≫ limit.π (restrict F S) (op j)
    let bAt (j : S) : B ⟶ G.obj (op j.val) := b ≫ limit.π (restrict G S) (op j)
    have aNat {j k : S} (hjk : j ≤ k) : aAt k ≫ F.map (homOfLE (show j.val ≤ k.val from hjk)).op = aAt j := by
      change (a ≫ limit.π (restrict F S) (op k)) ≫ (restrict F S).map (homOfLE hjk).op = _
      rw [Category.assoc, limit.w]
    have bNat {j k : S} (hjk : j ≤ k) : bAt k ≫ G.map (homOfLE (show j.val ≤ k.val from hjk)).op = bAt j := by
      change (b ≫ limit.π (restrict G S) (op k)) ≫ (restrict G S).map (homOfLE hjk).op = _
      rw [Category.assoc, limit.w]
    have pointwise (j : S) : aAt j ≫ η.app (op j.val) = i ≫ bAt j := by
      change (a ≫ limit.π (restrict F S) (op j)) ≫ (restrictMap η S).app (op j) = _
      rw [Category.assoc, ← limMap_π, ← Category.assoc, sq.w, Category.assoc]
    let T (j : S) := { f : B ⟶ F.obj (op j.val) // i ≫ f = aAt j ∧ f ≫ η.app (op j.val) = bAt j }
    let r {j k : S} (hjk : j ≤ k) (w : T k) : T j :=
      ⟨w.val ≫ F.map (homOfLE (show j.val ≤ k.val from hjk)).op, by
        rw [← Category.assoc, w.property.1, aNat hjk], by
        rw [Category.assoc, η.naturality, ← Category.assoc, w.property.2, bNat hjk]⟩
    have rid (j : S) (x : T j) : r (le_refl j) x = x := by
      apply Subtype.ext
      change x.val ≫ F.map (homOfLE (le_refl j.val)).op = x.val
      simp
    have extend : ∀ k ∈ (Set.univ : Set S), ∀ (f : ∀ j : S, j < k → T j),
        (∀ {j l : S} (hjl : j ≤ l) (hj : j < k) (hl : l < k), r hjl (f l hl) = f j hj) →
        ∃ x : T k, ∀ j (hj : j < k), r hj.le x = f j hj := by
      intro k _ f hf
      let index (j : Set.Iio k.val) : S := ⟨j.val, hS j.property.le k.property⟩
      let prev (j : Set.Iio k.val) : T (index j) := f (index j) j.property
      let cone : Cone (restrict F (Set.Iio k.val)) := Cone.mk B {
        app j := (prev j.unop).val
        naturality j l g := by
          let hle : index l.unop ≤ index j.unop := leOfHom g.unop
          change 𝟙 B ≫ (prev l.unop).val = (prev j.unop).val ≫
            F.map (homOfLE (show (index l.unop).val ≤ (index j.unop).val from hle)).op
          rw [Category.id_comp]
          exact (congrArg Subtype.val (hf hle l.unop.property j.unop.property)).symm }
      let p := limit.lift _ cone
      have w : p ≫ limMap (restrictMap η (Set.Iio k.val)) = bAt k ≫ matchingMap G k.val := by
        apply limit.hom_ext
        intro j
        rw [Category.assoc, limMap_π, ← Category.assoc, Category.assoc (bAt k), matchingMap_π]
        change (limit.lift _ cone ≫ limit.π _ j) ≫ _ = _
        rw [limit.lift_π]
        exact (prev j.unop).property.2.trans (bNat (show index j.unop ≤ k from j.unop.property.le)).symm
      let c := pullback.lift p (bAt k) w
      have hw : aAt k ≫ relativeComparison η k.val = i ≫ c := by
        apply pullback.hom_ext
        · simp only [Category.assoc, relativeComparison_fst, c, pullback.lift_fst]
          apply limit.hom_ext
          intro j
          simp only [Category.assoc, matchingMap_π, p, limit.lift_π]
          exact (aNat (show index j.unop ≤ k from j.unop.property.le)).trans (prev j.unop).property.1.symm
        · simp only [Category.assoc, relativeComparison_snd, c, pullback.lift_snd]
          exact pointwise k
      let wSq : CommSq (aAt k) i (relativeComparison η k.val) c := ⟨hw⟩
      let : wSq.HasLift := (h k.val k.property).sq_hasLift wSq
      have hleft : wSq.lift ≫ matchingMap F k.val = p := by
        have e := congrArg (· ≫ pullback.fst (limMap (restrictMap η (Set.Iio k.val))) (matchingMap G k.val)) wSq.fac_right
        simpa only [Category.assoc, relativeComparison_fst, c, pullback.lift_fst] using e
      have hright : wSq.lift ≫ η.app (op k.val) = bAt k := by
        have e := congrArg (· ≫ pullback.snd (limMap (restrictMap η (Set.Iio k.val))) (matchingMap G k.val)) wSq.fac_right
        simpa only [Category.assoc, relativeComparison_snd, c, pullback.lift_snd] using e
      refine ⟨⟨wSq.lift, wSq.fac_left, hright⟩, ?_⟩
      intro j hj
      apply Subtype.ext
      have e := congrArg (· ≫ limit.π (restrict F (Set.Iio k.val)) (op ⟨j.val, hj⟩)) hleft
      simpa only [Category.assoc, matchingMap_π, p, limit.lift_π] using e
    obtain ⟨f, hf⟩ := exists_compatibleFamily (@r) (Set.univ : Set S) isLowerSet_univ rid extend
    let t : Cone (restrict F S) := Cone.mk B {
      app j := (f j.unop trivial).val
      naturality j k a := by
        let hle : k.unop ≤ j.unop := leOfHom a.unop
        change 𝟙 B ≫ (f k.unop trivial).val = (f j.unop trivial).val ≫
          F.map (homOfLE (show k.unop.val ≤ j.unop.val from hle)).op
        rw [Category.id_comp]
        exact (congrArg Subtype.val (hf hle trivial trivial)).symm }
    refine ⟨⟨{ l := limit.lift _ t, fac_left := ?_, fac_right := ?_ }⟩⟩
    · apply limit.hom_ext
      intro j
      rw [Category.assoc, limit.lift_π]
      exact (f j.unop trivial).property.1
    · apply limit.hom_ext
      intro j
      rw [Category.assoc, limMap_π, ← Category.assoc, limit.lift_π]
      exact (f j.unop trivial).property.2

/-- Right lifting classes pass from the actual relative matching maps to the
actual limit comparison over a lower set. -/
theorem rlp_limitMap_of_relativeComparisons [WellFoundedLT J] (W : MorphismProperty C)
    {F G : Jᵒᵖ ⥤ C} (η : F ⟶ G) {S : Set J} (hS : IsLowerSet S)
    (h : ∀ j ∈ S, W.rlp (relativeComparison η j)) : W.rlp (limMap (restrictMap η S)) := by
  intro A B i hi
  exact hasLiftingProperty_limitMap_of_relativeComparisons η hS i (fun j hj ↦ h j hj i hi)

section ModelCategory

variable [ModelCategory C] [WellFoundedLT J]

/-- Fibrational relative matching maps give a fibration on the actual limit. -/
theorem fibration_limitMap_of_relativeComparisons {F G : Jᵒᵖ ⥤ C} (η : F ⟶ G)
    {S : Set J} (hS : IsLowerSet S) (h : ∀ j ∈ S, Fibration (relativeComparison η j)) :
    Fibration (limMap (restrictMap η S)) := by
  apply (fibration_iff _).2
  rw [← trivialCofibrations_rlp C]
  apply rlp_limitMap_of_relativeComparisons _ η hS
  intro j hj
  rw [trivialCofibrations_rlp]
  exact (fibration_iff _).1 (h j hj)

/-- Trivial fibrational relative matching maps give a trivial fibration on the
actual limit over a lower subset. -/
theorem trivialFibration_limitMap_of_relativeComparisons {F G : Jᵒᵖ ⥤ C} (η : F ⟶ G)
    {S : Set J} (hS : IsLowerSet S)
    (h : ∀ j ∈ S, trivialFibrations C (relativeComparison η j)) :
    trivialFibrations C (limMap (restrictMap η S)) := by
  rw [← cofibrations_rlp C]
  apply rlp_limitMap_of_relativeComparisons _ η hS
  intro j hj
  rw [cofibrations_rlp]
  exact h j hj

/-- Fibrational relative comparisons of a pointwise weak equivalence on a
lower set are trivial fibrations on that set. -/
theorem trivialFibration_relativeComparisons_of_pointwise_on_lowerSet {F G : Jᵒᵖ ⥤ C} (η : F ⟶ G)
    {S : Set J} (hS : IsLowerSet S) (hf : ∀ j ∈ S, Fibration (relativeComparison η j))
    (hw : ∀ j ∈ S, WeakEquivalence (η.app (op j))) :
    ∀ j ∈ S, trivialFibrations C (relativeComparison η j) := by
  intro j
  refine (wellFounded_lt (α := J)).induction
    (C := fun j ↦ j ∈ S → trivialFibrations C (relativeComparison η j)) j ?_
  intro j ih hj
  have hIio : IsLowerSet (Set.Iio j) := fun _ _ hle hlt ↦ lt_of_le_of_lt hle hlt
  have hlim := trivialFibration_limitMap_of_relativeComparisons η hIio
    (fun k hk ↦ ih k hk (hS (le_of_lt hk) hj))
  have hp : trivialFibrations C (pullback.snd (limMap (restrictMap η (Set.Iio j))) (matchingMap G j)) :=
    (trivialFibrations C).pullback_snd _ _ hlim
  let : WeakEquivalence (pullback.snd (limMap (restrictMap η (Set.Iio j))) (matchingMap G j)) :=
    ((mem_trivialFibrations_iff _).1 hp).2
  have : WeakEquivalence (relativeComparison η j ≫
      pullback.snd (limMap (restrictMap η (Set.Iio j))) (matchingMap G j)) := by
    rw [relativeComparison_snd]
    exact hw j hj
  exact (mem_trivialFibrations_iff _).2 ⟨hf j hj, weakEquivalence_of_postcomp (relativeComparison η j)
    (pullback.snd (limMap (restrictMap η (Set.Iio j))) (matchingMap G j))⟩

/-- For a pointwise weak equivalence with fibrational relative matching maps,
all these relative maps are trivial fibrations by well-founded induction. -/
theorem trivialFibration_relativeComparisons_of_pointwise {F G : Jᵒᵖ ⥤ C} (η : F ⟶ G)
    (hf : ∀ j, Fibration (relativeComparison η j)) (hw : ∀ j, WeakEquivalence (η.app (op j))) :
    ∀ j, trivialFibrations C (relativeComparison η j) :=
  fun j ↦ trivialFibration_relativeComparisons_of_pointwise_on_lowerSet η (S := Set.univ)
    isLowerSet_univ (fun k _ ↦ hf k) (fun k _ ↦ hw k) j (Set.mem_univ j)

/-- The inverse limit comparison is a trivial fibration when the pointwise
weak equivalence and relative fibration hypotheses hold on the lower set. -/
theorem trivialFibration_limitMap_of_pointwise_on_lowerSet {F G : Jᵒᵖ ⥤ C} (η : F ⟶ G)
    {S : Set J} (hS : IsLowerSet S) (hf : ∀ j ∈ S, Fibration (relativeComparison η j))
    (hw : ∀ j ∈ S, WeakEquivalence (η.app (op j))) : trivialFibrations C (limMap (restrictMap η S)) :=
  trivialFibration_limitMap_of_relativeComparisons η hS
    (trivialFibration_relativeComparisons_of_pointwise_on_lowerSet η hS hf hw)

/-- The inverse limit over a lower subset sends a pointwise weak equivalence
with fibrational relative matching comparisons to a trivial fibration. -/
theorem trivialFibration_limitMap_of_pointwise {F G : Jᵒᵖ ⥤ C} (η : F ⟶ G)
    (hf : ∀ j, Fibration (relativeComparison η j)) (hw : ∀ j, WeakEquivalence (η.app (op j)))
    {S : Set J} (hS : IsLowerSet S) : trivialFibrations C (limMap (restrictMap η S)) :=
  trivialFibration_limitMap_of_pointwise_on_lowerSet η hS (fun j _ ↦ hf j) (fun j _ ↦ hw j)

end ModelCategory

end
end LeanFormalizations.Quasicategories.InverseLimitMatching
