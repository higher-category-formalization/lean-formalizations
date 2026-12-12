module

public import LeanFormalizations.Quasicategories.FirstOuterHornPrism
public import LeanFormalizations.Quasicategories.LastOuterHornFilling

/-!
# Boundaries of the centered twisted-arrow simplex

The two restrictions in the auxiliary simplicial set in HA Proposition
5.2.1.10 prescribe two full faces and the centered doubled boundary.
For restriction to the slice, every missing face pairs across the
middle vertex.
-/

public section

open CategoryTheory Limits Opposite
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

open SSet

/-- The finite vertex data for a face pairing on a simplex subcomplex. -/
structure SimplexFacePairing {n : ℕ} (A : (Δ[n] : SSet.{u}).Subcomplex) where
  pivot : Finset (Fin (n + 1)) → Fin (n + 1)
  pivot_insert (s : Finset (Fin (n + 1))) : pivot (insert (pivot s) s) = pivot s
  pivot_erase (s : Finset (Fin (n + 1))) : pivot (s.erase (pivot s)) = pivot s
  missing_insert {s : Finset (Fin (n + 1))} :
    ¬stdSimplex.face s ≤ A → ¬stdSimplex.face (insert (pivot s) s) ≤ A
  missing_erase {s : Finset (Fin (n + 1))} :
    ¬stdSimplex.face s ≤ A → ¬stdSimplex.face (s.erase (pivot s)) ≤ A

namespace SimplexFacePairing

variable {n : ℕ} {A : (Δ[n] : SSet.{u}).Subcomplex}

private noncomputable def support {d : ℕ} (s : (Δ[n] : SSet.{u}).nonDegenerate d) :
    Finset (Fin (n + 1)) :=
  (stdSimplex.nonDegenerateEquiv' s).val

private theorem support_iff {d : ℕ} (s : (Δ[n] : SSet.{u}).nonDegenerate d) (j : Fin (n + 1)) :
    j ∈ support s ↔ ∃ k : Fin (d + 1), s.val k = j :=
  stdSimplex.nonDegenerateEquiv'_iff s j

private theorem face_support {d : ℕ} (s : (Δ[n] : SSet.{u}).nonDegenerate d) :
    stdSimplex.face (support s) = Subcomplex.ofSimplex s.val :=
  stdSimplex.face_nonDegenerateEquiv' s

private theorem notMem_iff {d : ℕ} (s : (Δ[n] : SSet.{u}).nonDegenerate d) :
    s.val ∉ A.obj (op ⦋d⦌) ↔ ¬stdSimplex.face (support s) ≤ A := by
  rw [face_support, Subcomplex.ofSimplex_le_iff]

private theorem eq_simplex_iff_support {d e : ℕ} (s : (Δ[n] : SSet.{u}).nonDegenerate d)
    (t : (Δ[n] : SSet.{u}).nonDegenerate e) :
    SSet.S.mk s.val = SSet.S.mk t.val ↔ support s = support t := by
  rw [SSet.S.eq_iff_ofSimplex_eq s.val t.val s.property t.property, ← face_support, ← face_support]
  exact ⟨fun h ↦ Finset.Subset.antisymm
    ((stdSimplex.face_le_face_iff _ _).1 h.le) ((stdSimplex.face_le_face_iff _ _).1 h.ge),
    congrArg stdSimplex.face⟩

private abbrev Lower (P : SimplexFacePairing A) :=
  {s : Finset (Fin (n + 1)) // (¬stdSimplex.face s ≤ A) ∧ P.pivot s ∉ s}

private theorem lower_card_pos {P : SimplexFacePairing A} (s : Lower P) : 0 < s.val.card := by
  by_contra! h
  have he : s.val = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
  exact s.property.1 (by rw [he, stdSimplex.face_empty]; exact bot_le)

private abbrev lowerDim {P : SimplexFacePairing A} (s : Lower P) := s.val.card - 1

private noncomputable def upperSimplex {P : SimplexFacePairing A} (s : Lower P) :
    (Δ[n] : SSet.{u}).nonDegenerate (lowerDim s + 1) :=
  stdSimplex.nonDegenerateEquiv'.symm
    ⟨insert (P.pivot s.val) s.val, by
      change (insert (P.pivot s.val) s.val).card = s.val.card - 1 + 1 + 1
      rw [Finset.card_insert_of_notMem s.property.2]
      have := lower_card_pos s
      omega⟩

private theorem support_upper {P : SimplexFacePairing A} (s : Lower P) :
    support (upperSimplex s) = insert (P.pivot s.val) s.val :=
  congrArg Subtype.val (Equiv.apply_symm_apply stdSimplex.nonDegenerateEquiv' _)

private noncomputable def pivotIndex {P : SimplexFacePairing A} (s : Lower P) :
    Fin (lowerDim s + 2) :=
  Classical.choose ((support_iff (upperSimplex s) (P.pivot s.val)).1
    (by rw [support_upper]; exact Finset.mem_insert_self _ _))

private theorem upper_at_pivotIndex {P : SimplexFacePairing A} (s : Lower P) :
    (upperSimplex s).val (pivotIndex s) = P.pivot s.val :=
  Classical.choose_spec ((support_iff (upperSimplex s) (P.pivot s.val)).1
    (by rw [support_upper]; exact Finset.mem_insert_self _ _))

private noncomputable def lowerSimplex {P : SimplexFacePairing A} (s : Lower P) :
    (Δ[n] : SSet.{u}).nonDegenerate (lowerDim s) :=
  ⟨Δ[n].δ (pivotIndex s) (upperSimplex s).val, by
    rw [stdSimplex.mem_nonDegenerate_iff_strictMono]
    exact ((stdSimplex.mem_nonDegenerate_iff_strictMono _).1 (upperSimplex s).property).comp
      (Fin.strictMono_succAbove _)⟩

private theorem support_lower {P : SimplexFacePairing A} (s : Lower P) :
    support (lowerSimplex s) = s.val := by
  ext j
  rw [support_iff]
  change (∃ k, (Δ[n] : SSet.{u}).δ (pivotIndex s) (upperSimplex s).val k = j) ↔ _
  simp only [stdSimplex.δ_apply]
  have hm := (stdSimplex.mem_nonDegenerate_iff_strictMono _).1 (upperSimplex s).property
  constructor
  · rintro ⟨k, rfl⟩
    have h := (support_iff (upperSimplex s) _).2 ⟨(pivotIndex s).succAbove k, rfl⟩
    rw [support_upper, Finset.mem_insert] at h
    exact h.resolve_left (fun e ↦ Fin.succAbove_ne _ _ (hm.injective (e.trans (upper_at_pivotIndex s).symm)))
  · intro hj
    have h : j ∈ support (upperSimplex s) := by
      rw [support_upper]
      exact Finset.mem_insert_of_mem hj
    obtain ⟨k, hk⟩ := (support_iff (upperSimplex s) j).1 h
    have hne : k ≠ pivotIndex s := fun e ↦
      s.property.2 (((e ▸ upper_at_pivotIndex s).symm.trans hk) ▸ hj)
    obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq hne
    exact ⟨i, hi ▸ hk⟩

@[implicit_reducible]
private noncomputable def pairingCore (P : SimplexFacePairing A) : A.PairingCore where
  ι := Lower P
  dim := lowerDim
  simplex s := (upperSimplex s).val
  index := pivotIndex
  nonDegenerate₁ s := (upperSimplex s).property
  nonDegenerate₂ s := (lowerSimplex s).property
  notMem₁ s := (notMem_iff (upperSimplex s)).2
    (by rw [support_upper]; exact P.missing_insert s.property.1)
  notMem₂ s := (notMem_iff (lowerSimplex s)).2
    (by rw [support_lower]; exact s.property.1)
  injective_type₁' {s t} h := by
    have he := (eq_simplex_iff_support (upperSimplex s) (upperSimplex t)).1 h
    have erase (v : Lower P) :
        (support (upperSimplex v)).erase (P.pivot (support (upperSimplex v))) = v.val := by
      rw [support_upper, P.pivot_insert, Finset.erase_insert v.property.2]
    exact Subtype.ext ((erase s).symm.trans ((congrArg (fun v ↦ v.erase (P.pivot v)) he).trans (erase t)))
  injective_type₂' {s t} h := by
    apply Subtype.ext
    simpa only [support_lower] using (eq_simplex_iff_support (lowerSimplex s) (lowerSimplex t)).1 h
  type₁_ne_type₂' s t h := by
    have he := (eq_simplex_iff_support (upperSimplex s) (lowerSimplex t)).1 h
    rw [support_upper, support_lower] at he
    have hp := congrArg P.pivot he
    rw [P.pivot_insert] at hp
    exact t.property.2 (hp ▸ he ▸ Finset.mem_insert_self _ _)
  surjective' a := by
    let simplex := a.1
    let b : (Δ[n] : SSet.{u}).nonDegenerate simplex.dim := ⟨simplex.simplex, simplex.nonDegenerate⟩
    let vertices := support b
    have h := (notMem_iff b).1 a.2
    by_cases hp : P.pivot vertices ∈ vertices
    · let s : Lower P :=
        ⟨vertices.erase (P.pivot vertices), P.missing_erase h, by
          rw [P.pivot_erase]; exact Finset.notMem_erase _ _⟩
      refine ⟨s, Or.inl ((eq_simplex_iff_support b (upperSimplex s)).2 ?_)⟩
      rw [support_upper]
      change vertices = insert (P.pivot (vertices.erase (P.pivot vertices))) (vertices.erase (P.pivot vertices))
      rw [P.pivot_erase, Finset.insert_erase hp]
    · let s : Lower P := ⟨vertices, h, hp⟩
      exact ⟨s, Or.inr ((eq_simplex_iff_support b (lowerSimplex s)).2 (support_lower s).symm)⟩

private theorem regular (P : SimplexFacePairing A) (rank : Finset (Fin (n + 1)) → ℕ)
    (decreases : ∀ s t, (¬stdSimplex.face s ≤ A) → (¬stdSimplex.face t ≤ A) →
      P.pivot s ∉ s → P.pivot t ∉ t → s ≠ t → s ⊂ insert (P.pivot t) t → rank s < rank t) :
    (pairingCore P).IsRegular := by
  classical
  let e := pairingCore P
  let measureRank : e.ι → ℕ := fun s ↦ rank s.val
  constructor
  apply (measure measureRank).wf.mono
  intro s t h
  have hlt : stdSimplex.face (support (lowerSimplex s)) <
      stdSimplex.face (support (upperSimplex t)) := by
    rw [face_support, face_support]
    exact h.2
  rw [support_lower, support_upper, lt_iff_le_not_ge, stdSimplex.face_le_face_iff,
    stdSimplex.face_le_face_iff] at hlt
  apply decreases s.val t.val s.property.1 t.property.1 s.property.2 t.property.2 _
    (lt_iff_le_not_ge.2 hlt)
  exact fun he ↦ h.1 (Subtype.ext he)

private theorem inner (P : SimplexFacePairing A)
    (interior : ∀ s, (¬stdSimplex.face s ≤ A) → P.pivot s ∉ s →
      (∃ l ∈ s, l < P.pivot s) ∧ (∃ r ∈ s, P.pivot s < r)) :
    (pairingCore P).IsInner := by
  constructor
  · intro s he
    obtain ⟨l, hl, hlt⟩ := (interior s.val s.property.1 s.property.2).1
    have hm : l ∈ support (upperSimplex s) := by
      rw [support_upper]; exact Finset.mem_insert_of_mem hl
    obtain ⟨j, rfl⟩ := (support_iff (upperSimplex s) l).1 hm
    change pivotIndex s = 0 at he
    have hj : pivotIndex s ≤ j := he.symm ▸ Fin.zero_le j
    have hp := stdSimplex.monotone_apply (upperSimplex s).val hj
    exact (not_lt_of_ge ((upper_at_pivotIndex s) ▸ hp)) hlt
  · intro s he
    obtain ⟨r, hr, hlt⟩ := (interior s.val s.property.1 s.property.2).2
    have hm : r ∈ support (upperSimplex s) := by
      rw [support_upper]; exact Finset.mem_insert_of_mem hr
    obtain ⟨j, rfl⟩ := (support_iff (upperSimplex s) r).1 hm
    change pivotIndex s = Fin.last (lowerDim s + 1) at he
    have hj : j ≤ pivotIndex s := he.symm ▸ Fin.le_last j
    have hp := stdSimplex.monotone_apply (upperSimplex s).val hj
    exact (not_lt_of_ge ((upper_at_pivotIndex s) ▸ hp)) hlt

/-- A regular pairing that always inserts an interior vertex exhibits the
subcomplex inclusion as inner anodyne. -/
theorem innerAnodyneExtensions (P : SimplexFacePairing A)
    (rank : Finset (Fin (n + 1)) → ℕ)
    (decreases : ∀ s t, (¬stdSimplex.face s ≤ A) → (¬stdSimplex.face t ≤ A) →
      P.pivot s ∉ s → P.pivot t ∉ t → s ≠ t → s ⊂ insert (P.pivot t) t → rank s < rank t)
    (interior : ∀ s, (¬stdSimplex.face s ≤ A) → P.pivot s ∉ s →
      (∃ l ∈ s, l < P.pivot s) ∧ (∃ r ∈ s, P.pivot s < r)) :
    SSet.innerAnodyneExtensions A.ι := by
  let e := pairingCore P
  let : e.IsRegular := regular P rank decreases
  let : e.IsInner := inner P interior
  exact e.pairing.innerAnodyneExtensions

end SimplexFacePairing

namespace TwistedArrowCenteredBoundary

abbrev Vertex (n : ℕ) := Fin (n + 1 + n + 1 + 1)

private def middle (n : ℕ) : Vertex n := ⟨n + 1, by omega⟩

private def left {n : ℕ} (i : Fin (n + 1)) : Vertex n :=
  ⟨i.val, by omega⟩

private def right {n : ℕ} (i : Fin (n + 1)) : Vertex n :=
  ⟨n + 1 + n + 1 - i.val, by omega⟩

private theorem left_lt_middle {n : ℕ} (i : Fin (n + 1)) : left i < middle n := i.isLt

private theorem middle_lt_right {n : ℕ} (i : Fin (n + 1)) : middle n < right i := by
  change n + 1 < n + 1 + n + 1 - i.val
  omega

private def leftArm (n : ℕ) : Finset (Vertex n) := Finset.univ.filter (· ≤ middle n)

def rightArm (n : ℕ) : Finset (Vertex n) := Finset.univ.filter (middle n ≤ ·)

private def doubledFace {n : ℕ} (i : Fin (n + 1)) : Finset (Vertex n) :=
  (Finset.univ.erase (left i)).erase (right i)

private abbrev Cover (n : ℕ) := Fin 2 ⊕ Fin (n + 1)

private def sliceFace (n : ℕ) : Cover n → Finset (Vertex n)
  | .inl j => if j = 0 then leftArm n else rightArm n
  | .inr j => doubledFace j

private def twistedFace (n : ℕ) : Cover n → Finset (Vertex n)
  | .inl j => if j = 0 then Finset.univ.erase (middle n) else rightArm n
  | .inr j => doubledFace j

/-- The doubled boundary and the two arms meeting at the middle vertex. -/
def sliceDomain (n : ℕ) : (Δ[n + 1 + n + 1] : SSet.{u}).Subcomplex :=
  ⨆ i, stdSimplex.face (sliceFace n i)

/-- The doubled boundary, the face without the middle vertex and the right arm. -/
def twistedDomain (n : ℕ) : (Δ[n + 1 + n + 1] : SSet.{u}).Subcomplex :=
  ⨆ i, stdSimplex.face (twistedFace n i)

private theorem nonempty_face_le_iSup {n : ℕ} {s : Finset (Fin (n + 1))}
    (hs : s.Nonempty) {ι : Type*} (U : ι → (Δ[n] : SSet.{u}).Subcomplex) :
    stdSimplex.face s ≤ ⨆ i, U i ↔ ∃ i, stdSimplex.face s ≤ U i := by
  classical
  let d := s.card - 1
  have hcard : s.card = d + 1 := by
    have := Finset.card_pos.2 hs
    dsimp [d]
    omega
  let a : (Δ[n] : SSet.{u}).nonDegenerate d := stdSimplex.nonDegenerateEquiv'.symm ⟨s, hcard⟩
  have ha : (stdSimplex.nonDegenerateEquiv' a).val = s :=
    congrArg Subtype.val (Equiv.apply_symm_apply stdSimplex.nonDegenerateEquiv' _)
  rw [← ha, stdSimplex.face_nonDegenerateEquiv']
  simp only [Subcomplex.ofSimplex_le_iff, CategoryTheory.Subfunctor.iSup_obj, Set.mem_iUnion]

private theorem missing_doubledFace {n : ℕ} (s : Finset (Vertex n)) (i : Fin (n + 1)) :
    ¬s ⊆ doubledFace i ↔ left i ∈ s ∨ right i ∈ s := by
  classical
  simp only [Finset.subset_iff, doubledFace, Finset.mem_erase, Finset.mem_univ, and_true]
  push Not
  constructor
  · rintro ⟨j, hj, h⟩
    by_cases e : j = right i
    · exact Or.inr (e ▸ hj)
    · exact Or.inl (h e ▸ hj)
  · rintro (hl | hr)
    · exact ⟨_, hl, fun _ ↦ rfl⟩
    · exact ⟨_, hr, fun h ↦ (h rfl).elim⟩

private def SliceMissing {n : ℕ} (s : Finset (Vertex n)) : Prop :=
  (∃ x ∈ s, x < middle n) ∧ (∃ y ∈ s, middle n < y) ∧
    ∀ i : Fin (n + 1), left i ∈ s ∨ right i ∈ s

private theorem sliceMissing_iff {n : ℕ} (s : Finset (Vertex n)) :
    (¬stdSimplex.face s ≤ sliceDomain.{u} n) ↔ SliceMissing s := by
  classical
  by_cases hs : s.Nonempty
  · rw [sliceDomain, nonempty_face_le_iSup hs]
    simp only [not_exists, stdSimplex.face_le_face_iff, Sum.forall, sliceFace,
      Fin.forall_fin_two, ite_true, ite_eq_right (show (1 : Fin 2) ≠ 0 by decide), missing_doubledFace]
    unfold SliceMissing
    simp only [leftArm, rightArm, Finset.subset_iff, Finset.mem_filter,
      Finset.mem_univ, true_and]
    push Not
    tauto
  · have h : s = ∅ := Finset.not_nonempty_iff_eq_empty.1 hs
    simp [h, SliceMissing]

private theorem sliceMissing_insert {n : ℕ} {s : Finset (Vertex n)} (h : SliceMissing s) :
    SliceMissing (insert (middle n) s) := by
  obtain ⟨⟨x, hx, hxl⟩, ⟨y, hy, hyl⟩, hboth⟩ := h
  exact ⟨⟨x, Finset.mem_insert_of_mem hx, hxl⟩, ⟨y, Finset.mem_insert_of_mem hy, hyl⟩,
    fun i ↦ (hboth i).imp Finset.mem_insert_of_mem Finset.mem_insert_of_mem⟩

private theorem sliceMissing_erase {n : ℕ} {s : Finset (Vertex n)} (h : SliceMissing s) :
    SliceMissing (s.erase (middle n)) := by
  obtain ⟨⟨x, hx, hxl⟩, ⟨y, hy, hyl⟩, hboth⟩ := h
  refine ⟨⟨x, Finset.mem_erase.2 ⟨hxl.ne, hx⟩, hxl⟩,
    ⟨y, Finset.mem_erase.2 ⟨hyl.ne.symm, hy⟩, hyl⟩, fun i ↦ (hboth i).imp ?_ ?_⟩
  · exact fun hi ↦ Finset.mem_erase.2 ⟨(left_lt_middle i).ne, hi⟩
  · exact fun hi ↦ Finset.mem_erase.2 ⟨(middle_lt_right i).ne.symm, hi⟩

private def slicePairing (n : ℕ) : SimplexFacePairing (sliceDomain.{u} n) where
  pivot _ := middle n
  pivot_insert _ := rfl
  pivot_erase _ := rfl
  missing_insert h := (sliceMissing_iff _).2 (sliceMissing_insert ((sliceMissing_iff _).1 h))
  missing_erase h := (sliceMissing_iff _).2 (sliceMissing_erase ((sliceMissing_iff _).1 h))

/-- The boundary domain for restriction to the point overcategory is
inner anodyne in the centered simplex. -/
theorem innerAnodyne_sliceDomain (n : ℕ) : SSet.innerAnodyneExtensions (sliceDomain.{u} n).ι := by
  apply (slicePairing n).innerAnodyneExtensions Finset.card
  · intro s t _ _ hs _ hne hsub
    have hst : s ⊆ t := fun j hj ↦
      (Finset.mem_insert.1 (hsub.le hj)).resolve_left (fun e ↦ hs (e ▸ hj))
    exact Finset.card_lt_card (hst.ssubset_of_ne hne)
  · intro s h _
    exact ⟨((sliceMissing_iff s).1 h).1, ((sliceMissing_iff s).1 h).2.1⟩

private def TwistedMissing {n : ℕ} (s : Finset (Vertex n)) : Prop :=
  middle n ∈ s ∧ (∃ x ∈ s, x < middle n) ∧
    ∀ i : Fin (n + 1), left i ∈ s ∨ right i ∈ s

private theorem twistedMissing_iff {n : ℕ} (s : Finset (Vertex n)) :
    (¬stdSimplex.face s ≤ twistedDomain.{u} n) ↔ TwistedMissing s := by
  classical
  by_cases hs : s.Nonempty
  · rw [twistedDomain, nonempty_face_le_iSup hs]
    simp only [not_exists, stdSimplex.face_le_face_iff, Sum.forall, twistedFace,
      Fin.forall_fin_two, ite_true, ite_eq_right (show (1 : Fin 2) ≠ 0 by decide),
      missing_doubledFace]
    unfold TwistedMissing
    simp only [rightArm, Finset.subset_iff, Finset.mem_filter, Finset.mem_erase,
      Finset.mem_univ, true_and]
    push Not
    have h : (∃ x ∈ s, x ≠ middle n → False) ↔ middle n ∈ s := by
      constructor
      · rintro ⟨x, hx, hn⟩
        have e : x = middle n := Classical.byContradiction hn
        exact e ▸ hx
      · exact fun hx ↦ ⟨_, hx, fun hn ↦ hn rfl⟩
    rw [h]
    tauto
  · have h : s = ∅ := Finset.not_nonempty_iff_eq_empty.1 hs
    simp [h, TwistedMissing]

private def leftIndices {n : ℕ} (s : Finset (Vertex n)) : Finset (Fin (n + 1)) :=
  Finset.univ.filter (fun i ↦ left i ∈ s)

private theorem leftIndices_nonempty {n : ℕ} {s : Finset (Vertex n)} (h : TwistedMissing s) :
    (leftIndices s).Nonempty := by
  obtain ⟨x, hx, hlt⟩ := h.2.1
  let i : Fin (n + 1) := ⟨x.val, hlt⟩
  exact ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, (show left i = x from Fin.ext rfl).symm ▸ hx⟩⟩

private def firstLeft {n : ℕ} (s : Finset (Vertex n)) : Fin (n + 1) :=
  if h : (leftIndices s).Nonempty then (leftIndices s).min' h else 0

private theorem left_firstLeft_mem {n : ℕ} {s : Finset (Vertex n)} (h : TwistedMissing s) :
    left (firstLeft s) ∈ s := by
  have hn := leftIndices_nonempty h
  rw [firstLeft, dite_eq_left hn]
  have hm : (leftIndices s).min' hn ∈ leftIndices s := Finset.min'_mem _ _
  exact (Finset.mem_filter.1 hm).2

private theorem left_ne_right {n : ℕ} (i j : Fin (n + 1)) : left i ≠ right j :=
  ((left_lt_middle i).trans (middle_lt_right j)).ne

private theorem right_injective (n : ℕ) : Function.Injective (@right n) := by
  intro p q e
  have h := congrArg Fin.val e
  change n + 1 + n + 1 - p.val = n + 1 + n + 1 - q.val at h
  exact Fin.ext (by omega)

private theorem leftIndices_insert_right {n : ℕ} (s : Finset (Vertex n)) (j : Fin (n + 1)) :
    leftIndices (insert (right j) s) = leftIndices s := by
  ext i
  simp [leftIndices, left_ne_right]

private theorem leftIndices_erase_right {n : ℕ} (s : Finset (Vertex n)) (j : Fin (n + 1)) :
    leftIndices (s.erase (right j)) = leftIndices s := by
  ext i
  simp [leftIndices, left_ne_right]

private theorem twistedMissing_insert_right {n : ℕ} {s : Finset (Vertex n)}
    (h : TwistedMissing s) (j : Fin (n + 1)) : TwistedMissing (insert (right j) s) := by
  obtain ⟨hm, ⟨x, hx, hl⟩, htris⟩ := h
  exact ⟨Finset.mem_insert_of_mem hm, ⟨x, Finset.mem_insert_of_mem hx, hl⟩,
    fun i ↦ (htris i).imp Finset.mem_insert_of_mem Finset.mem_insert_of_mem⟩

private theorem twistedMissing_erase_pivot {n : ℕ} {s : Finset (Vertex n)}
    (h : TwistedMissing s) : TwistedMissing (s.erase (right (firstLeft s))) := by
  refine ⟨Finset.mem_erase.2 ⟨(middle_lt_right _).ne, h.1⟩,
    ⟨left (firstLeft s), Finset.mem_erase.2 ⟨left_ne_right _ _, left_firstLeft_mem h⟩,
      left_lt_middle _⟩, ?_⟩
  intro i
  by_cases hi : i = firstLeft s
  · subst i
    exact Or.inl (Finset.mem_erase.2 ⟨left_ne_right _ _, left_firstLeft_mem h⟩)
  · exact (h.2.2 i).imp
      (fun hv ↦ Finset.mem_erase.2 ⟨left_ne_right _ _, hv⟩)
      (fun hv ↦ Finset.mem_erase.2 ⟨fun he ↦ hi (right_injective n he), hv⟩)

private def twistedPairing (n : ℕ) : SimplexFacePairing (twistedDomain.{u} n) where
  pivot s := right (firstLeft s)
  pivot_insert s := by
    simp [firstLeft, leftIndices_insert_right]
  pivot_erase s := by
    simp [firstLeft, leftIndices_erase_right]
  missing_insert h := (twistedMissing_iff _).2
    (twistedMissing_insert_right ((twistedMissing_iff _).1 h) _)
  missing_erase h := (twistedMissing_iff _).2
    (twistedMissing_erase_pivot ((twistedMissing_iff _).1 h))

private def lowerRank {n : ℕ} (s : Finset (Vertex n)) : ℕ :=
  (n + 1) * s.card + (n - (firstLeft s).val)

private theorem twisted_rank_decreases {n : ℕ} (s t : Finset (Vertex n))
    (hs : TwistedMissing s) (ht : TwistedMissing t)
    (hsp : right (firstLeft s) ∉ s) (htp : right (firstLeft t) ∉ t)
    (hne : s ≠ t) (hsub : s ⊂ insert (right (firstLeft t)) t) : lowerRank s < lowerRank t := by
  have hc := Finset.card_lt_card hsub
  rw [Finset.card_insert_of_notMem htp] at hc
  have hcard : s.card ≤ t.card := Nat.lt_succ_iff.1 hc
  by_cases e : s.card = t.card
  · have hn := leftIndices_nonempty ht
    have hm := leftIndices_nonempty hs
    have hsub' : leftIndices s ⊆ leftIndices t := by
      have H : leftIndices s ⊆ leftIndices (insert (right (firstLeft t)) t) :=
        fun i hi ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _,
          hsub.le (Finset.mem_filter.1 hi).2⟩
      rwa [leftIndices_insert_right] at H
    have hi : firstLeft t ≤ firstLeft s := by
      rw [firstLeft, dite_eq_left hn, firstLeft, dite_eq_left hm]
      exact Finset.min'_le _ _ (hsub' (Finset.min'_mem _ _))
    have ne : firstLeft t ≠ firstLeft s := by
      intro he
      have hst : s ⊆ t := fun j hj ↦ (Finset.mem_insert.1 (hsub.le hj)).resolve_left
        (fun ee ↦ hsp ((ee.trans (congrArg right he)) ▸ hj))
      exact hne (Finset.eq_of_subset_of_card_le hst e.ge)
    have hlt := hi.lt_of_ne ne
    change (firstLeft t).val < (firstLeft s).val at hlt
    have hsle := (firstLeft s).isLt
    unfold lowerRank
    rw [e]
    omega
  · have hlt : s.card < t.card := lt_of_le_of_ne hcard e
    have hmul := Nat.mul_le_mul_left (n + 1) (Nat.succ_le_of_lt hlt)
    rw [Nat.mul_succ] at hmul
    unfold lowerRank
    omega


open SimplexFacePairing in
private theorem twistedLowerDim_pos {n : ℕ} (s : Lower (twistedPairing.{u} n)) :
    0 < lowerDim s := by
  have hs := (twistedMissing_iff s.val).1 s.property.1
  obtain ⟨x, hx, hlt⟩ := hs.2.1
  have hsub : ({x, middle n} : Finset _) ⊆ s.val :=
    Finset.insert_subset_iff.2 ⟨hx, Finset.singleton_subset_iff.2 hs.1⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem (by simpa using hlt.ne), Finset.card_singleton] at hc
  change 0 < s.val.card - 1
  omega

open SimplexFacePairing in
private theorem twistedPivot_ne_zero {n : ℕ} (s : Lower (twistedPairing.{u} n)) :
    pivotIndex s ≠ 0 := by
  intro he
  have hs := (twistedMissing_iff s.val).1 s.property.1
  have hmem : middle n ∈ support (upperSimplex s) := by
    rw [support_upper]
    exact Finset.mem_insert_of_mem hs.1
  obtain ⟨j, hj⟩ := (support_iff (upperSimplex s) (middle n)).1 hmem
  have hj' : pivotIndex s ≤ j := he.symm ▸ Fin.zero_le j
  have hle : (upperSimplex s).val (pivotIndex s) ≤ (upperSimplex s).val j :=
    stdSimplex.monotone_apply (upperSimplex s).val hj'
  erw [upper_at_pivotIndex s, hj] at hle
  exact (middle_lt_right (firstLeft s.val)).not_ge hle

private theorem firstLeft_le_of_mem {n : ℕ} {s : Finset (Vertex n)} (hs : TwistedMissing s)
    {i : Fin (n + 1)} (hi : left i ∈ s) : firstLeft s ≤ i := by
  have hn := leftIndices_nonempty hs
  rw [firstLeft, dite_eq_left hn]
  exact Finset.min'_le (leftIndices s) i (Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩)

open SimplexFacePairing in
private theorem twistedPivot_ne_last {n : ℕ} (s : Lower (twistedPairing.{u} n))
    (h : firstLeft s.val ≠ 0) : pivotIndex s ≠ Fin.last (lowerDim s + 1) := by
  intro he
  have hs := (twistedMissing_iff s.val).1 s.property.1
  have hright : right (0 : Fin (n + 1)) ∈ s.val := (hs.2.2 0).resolve_left
    (fun hleft ↦ h (Fin.le_zero_iff.mp (firstLeft_le_of_mem hs hleft)))
  have hmem : right (0 : Fin (n + 1)) ∈ support (upperSimplex s) := by
    rw [support_upper]
    exact Finset.mem_insert_of_mem hright
  obtain ⟨j, hj⟩ := (support_iff (upperSimplex s) _).1 hmem
  have hj' : j ≤ pivotIndex s := he.symm ▸ Fin.le_last j
  have hle : (upperSimplex s).val j ≤ (upperSimplex s).val (pivotIndex s) :=
    stdSimplex.monotone_apply (upperSimplex s).val hj'
  erw [upper_at_pivotIndex s, hj] at hle
  have hn := hle
  change (right (0 : Fin (n + 1))).val ≤ (right (firstLeft s.val)).val at hn
  simp only [right, Fin.val_zero, Nat.sub_zero] at hn
  have hp := Fin.pos_iff_ne_zero.2 h
  omega

open SimplexFacePairing in
private theorem twistedUpper_penultimate_in_rightArm {n : ℕ} (s : Lower (twistedPairing.{u} n))
    (h : pivotIndex s = Fin.last (lowerDim s + 1)) :
    middle n ≤ (upperSimplex s).val (Fin.last (lowerDim s)).castSucc := by
  have hs := (twistedMissing_iff s.val).1 s.property.1
  have hmem : middle n ∈ support (upperSimplex s) := by
    rw [support_upper]
    exact Finset.mem_insert_of_mem hs.1
  obtain ⟨j, hj⟩ := (support_iff (upperSimplex s) _).1 hmem
  have hne : j ≠ Fin.last (lowerDim s + 1) := by
    intro he
    have hp := upper_at_pivotIndex s
    have he' := congrArg (fun k ↦ (upperSimplex s).val k) (he.trans h.symm)
    exact (middle_lt_right (firstLeft s.val)).ne (hj.symm.trans (he'.trans hp))
  have hle : j ≤ (Fin.last (lowerDim s)).castSucc := by
    have hj' := (Fin.lt_last_iff_ne_last.2 hne : j < Fin.last (lowerDim s + 1))
    exact Fin.le_iff_val_le_val.2 (by
      simpa only [Fin.val_castSucc, Fin.val_last] using Nat.le_of_lt_succ hj')
  have hm : (upperSimplex s).val j ≤ (upperSimplex s).val (Fin.last (lowerDim s)).castSucc :=
    stdSimplex.monotone_apply (upperSimplex s).val hle
  exact hj ▸ hm


/-- The right arm belongs to the boundary for restriction to twisted arrows. -/
theorem rightArm_le_twistedDomain (n : ℕ) : stdSimplex.face (rightArm n) ≤ twistedDomain.{u} n := by
  change _ ≤ ⨆ i : Cover n, stdSimplex.face.{u} (twistedFace n i)
  simpa only [twistedFace, ite_eq_right (show (1 : Fin 2) ≠ 0 by decide)] using
    (le_iSup (fun i ↦ stdSimplex.face.{u} (twistedFace n i)) (Sum.inl 1))

set_option backward.isDefEq.respectTransparency false in
private theorem lastCell_hasLift {n d : ℕ} {X : SSet.{u}} [X.Quasicategory]
    (y : X _⦋0⦌) (boundaryMap : (twistedDomain.{u} n : SSet.{u}) ⟶ X)
    (hRight : Subcomplex.homOfLE (rightArm_le_twistedDomain n) ≫ boundaryMap = SSet.const y)
    (upper : (Δ[n + 1 + n + 1] : SSet.{u}) _⦋0 + d + 2⦌)
    (hPenultimate : middle n ≤ upper (Fin.last (0 + d + 1)).castSucc)
    (f : (Λ[0 + d + 2, Fin.last (0 + d + 2)] : SSet.{u}) ⟶ X)
    (sq : CommSq f (horn (0 + d + 2) (Fin.last (0 + d + 2))).ι
      (terminal.from X) (SSet.yonedaEquiv.symm upper ≫ terminal.from _))
    (compat : ∀ (k : ℕ) (z : (Λ[0 + d + 2, Fin.last (0 + d + 2)] : SSet.{u}) _⦋k⦌)
      (hz : (SSet.yonedaEquiv.symm upper).app (op ⦋k⦌) z.val ∈ (twistedDomain.{u} n).obj _),
      f.app _ z = boundaryMap.app _ ⟨_, hz⟩) :
    sq.HasLift := by
  let e := SSet.yonedaEquiv (lastOuterHornFinalEdge.{u} d)
  let edgeOrdinal := SimplexCategory.mkOfLe (Fin.last (0 + d + 1)).castSucc
    (Fin.last (0 + d + 2)) (Fin.le_last _)
  have he : e.val = stdSimplex.objEquiv.symm edgeOrdinal := by
    have h := congrArg SSet.yonedaEquiv (lastOuterHornFinalEdge_comp_inclusion.{u} d)
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_map] at h
    exact h
  let edge := (SSet.yonedaEquiv.symm upper).app (op ⦋1⦌) e.val
  have hEdge : edge ∈ (stdSimplex.face (rightArm n)).obj (op ⦋1⦌) := by
    rw [stdSimplex.mem_face_iff]
    intro i
    simp only [rightArm, Finset.mem_filter, Finset.mem_univ, true_and]
    change middle n ≤ (SSet.yonedaEquiv.symm upper).app (op ⦋1⦌) e.val i
    rw [he, SSet.yonedaEquiv_symm_app_objEquiv_symm, stdSimplex.map_apply]
    fin_cases i
    · exact hPenultimate
    · exact hPenultimate.trans (stdSimplex.monotone_apply upper (Fin.le_last _))
  have hm := rightArm_le_twistedDomain n _ hEdge
  have hvalue := (compat 1 e hm).trans
    (ConcreteCategory.congr_hom (NatTrans.congr_app hRight (op ⦋1⦌)) ⟨edge, hEdge⟩)
  have heq : SSet.yonedaEquiv (lastOuterHornFinalEdge d ≫ f) =
      SSet.yonedaEquiv (SSet.const y : (Δ[1] : SSet.{u}) ⟶ X) := by
    rw [SSet.yonedaEquiv_comp]
    exact hvalue
  have hInv : Nonempty (Edge.mk' (SSet.yonedaEquiv (lastOuterHornFinalEdge d ≫ f))).InvStruct := by
    rw [heq]
    refine ⟨(Edge.InvStruct.invStructId y).ofEq ?_⟩
    rw [Edge.mk'_edge, Edge.id_edge, ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)) y,
      stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]
  obtain ⟨g, hg⟩ := exists_lastOuterHornExtension_of_invStruct d f hInv
  exact ⟨⟨⟨g, hg, terminal.hom_ext _ _⟩⟩⟩


private theorem lastPositiveCell_hasLift {n d : ℕ} {X : SSet.{u}} [X.Quasicategory]
    (y : X _⦋0⦌) (a : (twistedDomain.{u} n : SSet.{u}) ⟶ X)
    (ha : Subcomplex.homOfLE (rightArm_le_twistedDomain n) ≫ a = SSet.const y)
    (hd : 0 < d) :
    ∀ (upper : (Δ[n + 1 + n + 1] : SSet.{u}) _⦋d + 1⦌)
      (_ : middle n ≤ upper (Fin.last d).castSucc)
      (f : (Λ[d + 1, Fin.last (d + 1)] : SSet.{u}) ⟶ X)
      (sq : CommSq f (horn (d + 1) (Fin.last (d + 1))).ι
        (terminal.from X) (SSet.yonedaEquiv.symm upper ≫ terminal.from _)),
      (∀ (k : ℕ) (z : (Λ[d + 1, Fin.last (d + 1)] : SSet.{u}) _⦋k⦌)
        (hz : (SSet.yonedaEquiv.symm upper).app (op ⦋k⦌) z.val ∈ (twistedDomain.{u} n).obj _),
        f.app _ z = a.app _ ⟨_, hz⟩) → sq.HasLift := by
  cases d with
  | zero => exact (Nat.not_lt_zero _ hd).elim
  | succ k =>
    rw [← Nat.zero_add k]
    exact lastCell_hasLift (d := k) y a ha

set_option backward.isDefEq.respectTransparency false in
open SimplexFacePairing in
/-- Extend from the boundary for restriction to twisted arrows, when the
right arm already takes its prescribed constant value. -/
theorem exists_extension_twistedDomain {n : ℕ} {X : SSet.{u}} [X.Quasicategory]
    (y : X _⦋0⦌) (a : (twistedDomain.{u} n : SSet.{u}) ⟶ X)
    (ha : Subcomplex.homOfLE (rightArm_le_twistedDomain n) ≫ a = SSet.const y) :
    ∃ b : (Δ[n + 1 + n + 1] : SSet.{u}) ⟶ X, (twistedDomain n).ι ≫ b = a := by
  let P := twistedPairing.{u} n
  let e := pairingCore P
  let : e.IsRegular := regular P lowerRank (fun s t hs ht ↦
    twisted_rank_decreases s t ((twistedMissing_iff s).1 hs) ((twistedMissing_iff t).1 ht))
  let b := terminal.from (Δ[n + 1 + n + 1] : SSet.{u})
  let sq : CommSq a (twistedDomain n).ι (terminal.from X) b :=
    ⟨terminal.hom_ext _ _⟩
  have hLift : sq.HasLift := by
    refine hasLift_of_regularPairing e.pairing sq fun x ↦ ?_
    obtain ⟨s, rfl⟩ := e.equivII.surjective x
    have hUpper : ((e.pairing.p (e.equivII s)).val.cast
        (e.pairing.isUniquelyCodimOneFace (e.equivII s)).dim_eq).simplex =
          (upperSimplex s).val := by
      have hCast (v : (twistedDomain n).N) (hv : v.dim = lowerDim s + 1)
          (he : v = e.type₁ s) :
          (v.cast hv).simplex = (upperSimplex s).val := by
        subst v
        rfl
      exact hCast _ _ (e.type₁_pairing s).symm
    have hIndex : (e.pairing.isUniquelyCodimOneFace (e.equivII s)).index rfl = pivotIndex s := by
      have index_eq (t : (twistedDomain n).N) (ht : t = e.type₁ s)
          (hFace : S.IsUniquelyCodimOneFace (e.type₂ s).toS t.toS) :
          hFace.index rfl = pivotIndex s := by
        subst t
        exact e.isUniquelyCodimOneFace_index s
      exact index_eq _ (e.type₁_pairing s).symm _
    rw [hUpper, hIndex]
    by_cases h : pivotIndex s = Fin.last (lowerDim s + 1)
    · rw [h]
      exact lastPositiveCell_hasLift y a ha (twistedLowerDim_pos s) _
        (twistedUpper_penultimate_in_rightArm s h)
    · intro f cellSq _
      have hPos := Fin.pos_iff_ne_zero.2 (twistedPivot_ne_zero s)
      have : NeZero (lowerDim s) := ⟨Nat.ne_of_gt (twistedLowerDim_pos s)⟩
      exact (mem_innerFibrations (terminal.from X) _
        (horn_ι_mem_innerHornInclusions hPos (Fin.lt_last_iff_ne_last.2 h))).sq_hasLift cellSq
  obtain ⟨l⟩ := hLift.exists_lift
  exact ⟨l.l, l.fac_left⟩

end TwistedArrowCenteredBoundary

end LeanFormalizations.Quasicategories
