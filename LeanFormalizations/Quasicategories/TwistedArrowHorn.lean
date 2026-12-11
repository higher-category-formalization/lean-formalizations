module

public import LeanFormalizations.Quasicategories.TwistedArrow
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.Basic

/-!
# The right fibration of twisted arrows

A relative right horn in the edgewise subdivision prescribes both endpoint
blocks and the faces omitting the two copies of each allowed index. The
remaining faces admit a regular inner pairing in the doubled simplex.
A map on the horn and its endpoint blocks glues on the resulting subcomplex:
overlaps factor through the joined copy of the common range in the original
ordinal. An inner lift in the quasicategory then gives the required simplex.
See Lurie, *Higher Algebra*, Proposition 5.2.1.3.
-/

public section

open CategoryTheory Limits Opposite
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

open SSet AugmentedSimplexCategory

namespace TwistedArrowHorn

private abbrev Vertices (n : ℕ) := Fin (n + n + 2)

private def leftVertex {n : ℕ} (j : Fin (n + 1)) : Vertices n :=
  ⟨j.val, by omega⟩

private def rightVertex {n : ℕ} (j : Fin (n + 1)) : Vertices n :=
  ⟨n + n + 1 - j.val, by omega⟩

private theorem leftVertex_le {n : ℕ} (j : Fin (n + 1)) : (leftVertex j).val ≤ n := by
  simpa only [leftVertex] using Nat.le_of_lt_succ j.isLt

private theorem lt_rightVertex {n : ℕ} (j : Fin (n + 1)) : n < (rightVertex j).val := by
  have := j.isLt
  simp only [rightVertex]
  omega

private theorem leftVertex_injective (n : ℕ) : Function.Injective (@leftVertex n) :=
  fun _ _ eq ↦ Fin.ext (congrArg (fun x : Vertices n ↦ x.val) eq)

private theorem rightVertex_injective (n : ℕ) : Function.Injective (@rightVertex n) := by
  intro a b eq
  have h := congrArg (fun x : Vertices n ↦ x.val) eq
  simp only [rightVertex] at h
  have ha := a.isLt
  have hb := b.isLt
  exact Fin.ext (by omega)

private theorem leftVertex_ne_rightVertex {n : ℕ} (i j : Fin (n + 1)) :
    leftVertex i ≠ rightVertex j := by
  intro h
  exact (Nat.not_le_of_gt (lt_rightVertex j)) (h ▸ leftVertex_le i)

private def leftBlock (n : ℕ) : Finset (Vertices n) := Finset.univ.filter (fun j ↦ j.val ≤ n)

private def rightBlock (n : ℕ) : Finset (Vertices n) := Finset.univ.filter (fun j ↦ n < j.val)

private def omittedPair {n : ℕ} (j : Fin (n + 1)) : Finset (Vertices n) :=
  (Finset.univ.erase (leftVertex j)).erase (rightVertex j)

/-- The two blocks and the doubled faces of the prescribed horn. -/
def domain {n : ℕ} (i : Fin (n + 1)) : (Δ[n + n + 1] : SSet.{u}).Subcomplex :=
  stdSimplex.face (leftBlock n) ⊔ stdSimplex.face (rightBlock n) ⊔
    ⨆ (j : Fin (n + 1)) (_ : j ≠ i), stdSimplex.face (omittedPair j)

private structure Crosses {n : ℕ} (S : Finset (Vertices n)) : Prop where
  left : ∃ x ∈ S, x.val ≤ n
  right : ∃ x ∈ S, n < x.val

private def Missing {n : ℕ} (i : Fin (n + 1)) (S : Finset (Vertices n)) : Prop :=
  Crosses S ∧ ∀ j : Fin (n + 1), j ≠ i → leftVertex j ∈ S ∨ rightVertex j ∈ S

private def Secondary {n : ℕ} (i : Fin (n + 1)) (S : Finset (Vertices n)) : Prop :=
  ∃ x ∈ S, x.val < i.val

private theorem Secondary.mono {n : ℕ} {i : Fin (n + 1)} {S T : Finset (Vertices n)}
    (h : Secondary i S) (hST : S ⊆ T) : Secondary i T := by
  obtain ⟨x, hx, hxi⟩ := h
  exact ⟨x, hST hx, hxi⟩

-- Inside a fixed class, insertion and deletion toggle the same missing vertex.
-- A secondary face uses the left copy; a primary face uses the right copy.
open Classical in
private noncomputable def pivot {n : ℕ} (i : Fin (n + 1)) (S : Finset (Vertices n)) : Vertices n :=
  if Secondary i S then leftVertex i else rightVertex i

private theorem pivot_ge {n : ℕ} (i : Fin (n + 1)) (S : Finset (Vertices n)) :
    i.val ≤ (pivot i S).val := by
  classical
  unfold pivot
  split
  · rfl
  · exact (Nat.le_of_lt_succ i.isLt).trans (Nat.le_of_lt (lt_rightVertex i))

private theorem secondary_insert_pivot {n : ℕ} (i : Fin (n + 1)) (S : Finset (Vertices n)) :
    Secondary i (insert (pivot i S) S) ↔ Secondary i S := by
  constructor
  · rintro ⟨x, hx, hxi⟩
    rcases Finset.mem_insert.1 hx with rfl | hxS
    · exact (Nat.not_lt_of_ge (pivot_ge i S) hxi).elim
    · exact ⟨x, hxS, hxi⟩
  · exact fun h ↦ h.mono (Finset.subset_insert _ _)

private theorem secondary_erase_pivot {n : ℕ} (i : Fin (n + 1)) (S : Finset (Vertices n)) :
    Secondary i (S.erase (pivot i S)) ↔ Secondary i S := by
  constructor
  · exact fun h ↦ h.mono (Finset.erase_subset _ _)
  · rintro ⟨x, hx, hxi⟩
    exact ⟨x, Finset.mem_erase.2 ⟨fun he ↦ Nat.not_lt_of_ge (pivot_ge i S) (he ▸ hxi), hx⟩, hxi⟩

private theorem pivot_insert_pivot {n : ℕ} (i : Fin (n + 1)) (S : Finset (Vertices n)) :
    pivot i (insert (pivot i S) S) = pivot i S := by
  classical
  change (if Secondary i (insert (pivot i S) S) then leftVertex i else rightVertex i) = pivot i S
  rw [secondary_insert_pivot]
  rfl

private theorem pivot_erase_pivot {n : ℕ} (i : Fin (n + 1)) (S : Finset (Vertices n)) :
    pivot i (S.erase (pivot i S)) = pivot i S := by
  classical
  change (if Secondary i (S.erase (pivot i S)) then leftVertex i else rightVertex i) = pivot i S
  rw [secondary_erase_pivot]
  rfl

private theorem pivot_ne_left {n : ℕ} {i j : Fin (n + 1)} (h : j ≠ i)
    (S : Finset (Vertices n)) : pivot i S ≠ leftVertex j := by
  classical
  unfold pivot
  split
  · exact fun he ↦ h ((leftVertex_injective n he).symm)
  · exact (leftVertex_ne_rightVertex j i).symm

private theorem pivot_ne_right {n : ℕ} {i j : Fin (n + 1)} (h : j ≠ i)
    (S : Finset (Vertices n)) : pivot i S ≠ rightVertex j := by
  classical
  unfold pivot
  split
  · exact leftVertex_ne_rightVertex i j
  · exact fun he ↦ h ((rightVertex_injective n he).symm)

private theorem pivot_interior {n : ℕ} {i : Fin (n + 1)} (hi : i ≠ 0)
    {S : Finset (Vertices n)} (h : Missing i S) :
    (∃ l ∈ S, l < pivot i S) ∧ (∃ r ∈ S, pivot i S < r) := by
  classical
  unfold pivot
  split
  next hs =>
    obtain ⟨x, hx, hxi⟩ := hs
    obtain ⟨y, hy, hy'⟩ := h.1.right
    exact ⟨⟨x, hx, hxi⟩, ⟨y, hy, (leftVertex_le i).trans_lt hy'⟩⟩
  next hs =>
    obtain ⟨x, hx, hx'⟩ := h.1.left
    have hz : leftVertex (0 : Fin (n + 1)) ∉ S := by
      intro hmem
      apply hs
      exact ⟨_, hmem, Fin.pos_iff_ne_zero.2 hi⟩
    have hm := (h.2 0 (Ne.symm hi)).resolve_left hz
    refine ⟨⟨x, hx, hx'.trans_lt (lt_rightVertex i)⟩, ⟨rightVertex 0, hm, ?_⟩⟩
    change n + n + 1 - i.val < n + n + 1 - (0 : Fin (n + 1)).val
    have hp := Fin.pos_iff_ne_zero.2 hi
    have hib := i.isLt
    omega

private theorem missing_insert {n : ℕ} {i : Fin (n + 1)} {S : Finset (Vertices n)}
    (h : Missing i S) : Missing i (insert (pivot i S) S) := by
  have incl := Finset.subset_insert (pivot i S) S
  obtain ⟨⟨l, hl, hl'⟩, ⟨r, hr, hr'⟩⟩ := h.1
  exact ⟨⟨⟨l, incl hl, hl'⟩, ⟨r, incl hr, hr'⟩⟩,
    fun j hj ↦ (h.2 j hj).imp (fun x ↦ incl x) (fun x ↦ incl x)⟩

private theorem missing_erase {n : ℕ} {i : Fin (n + 1)} (hi : i ≠ 0)
    {S : Finset (Vertices n)} (h : Missing i S) : Missing i (S.erase (pivot i S)) := by
  have hsmall : ∃ x ∈ S, x ≠ pivot i S ∧ x.val ≤ n := by
    classical
    by_cases hs : Secondary i S
    · obtain ⟨x, hx, hxi⟩ := hs
      have h₁ : x ≠ pivot i S := fun e ↦ Nat.not_lt_of_ge (pivot_ge i S) (e ▸ hxi)
      exact ⟨x, hx, h₁, hxi.le.trans (Nat.le_of_lt_succ i.isLt)⟩
    · obtain ⟨x, hx, hx'⟩ := h.1.left
      refine ⟨x, hx, ?_, hx'⟩
      rw [pivot, ite_eq_right hs]
      exact fun e ↦ Nat.not_lt_of_ge hx' (e ▸ lt_rightVertex i)
  have hlarge : ∃ x ∈ S, x ≠ pivot i S ∧ n < x.val := by
    classical
    by_cases hs : Secondary i S
    · obtain ⟨x, hx, hx'⟩ := h.1.right
      refine ⟨x, hx, ?_, hx'⟩
      rw [pivot, ite_eq_left hs]
      exact fun e ↦ Nat.not_lt_of_ge (leftVertex_le i) (e ▸ hx')
    · have hz : leftVertex (0 : Fin (n + 1)) ∉ S :=
        fun hmem ↦ hs ⟨_, hmem, Fin.pos_iff_ne_zero.2 hi⟩
      refine ⟨rightVertex 0, (h.2 0 hi.symm).resolve_left hz, ?_, lt_rightVertex 0⟩
      rw [pivot, ite_eq_right hs]
      exact fun e ↦ hi ((rightVertex_injective n e).symm)
  obtain ⟨l, hl, hlne, hl'⟩ := hsmall
  obtain ⟨r, hr, hrne, hr'⟩ := hlarge
  refine ⟨⟨⟨l, Finset.mem_erase.2 ⟨hlne, hl⟩, hl'⟩,
    ⟨r, Finset.mem_erase.2 ⟨hrne, hr⟩, hr'⟩⟩, ?_⟩
  intro j hj
  exact (h.2 j hj).imp
    (fun hmem ↦ Finset.mem_erase.2 ⟨(pivot_ne_left hj S).symm, hmem⟩)
    (fun hmem ↦ Finset.mem_erase.2 ⟨(pivot_ne_right hj S).symm, hmem⟩)

private theorem crosses_nonempty {n : ℕ} {S : Finset (Vertices n)} (h : Crosses S) :
    S.Nonempty := by
  obtain ⟨x, hx, _⟩ := h.left
  exact ⟨x, hx⟩

private noncomputable def support {n d : ℕ}
    (a : (Δ[n + n + 1] : SSet.{u}).nonDegenerate d) : Finset (Vertices n) :=
  (stdSimplex.nonDegenerateEquiv' a).val

private theorem support_iff {n d : ℕ} (a : (Δ[n + n + 1] : SSet.{u}).nonDegenerate d)
    (z : Vertices n) : z ∈ support a ↔ ∃ j : Fin (d + 1), a.val j = z :=
  stdSimplex.nonDegenerateEquiv'_iff a z

private theorem notMem_domain_iff {n d : ℕ} (i : Fin (n + 1))
    (a : (Δ[n + n + 1] : SSet.{u}).nonDegenerate d) :
    a.val ∉ (domain i).obj (op ⦋d⦌) ↔ Missing i (support a) := by
  classical
  simp only [domain, CategoryTheory.Subfunctor.max_obj, CategoryTheory.Subfunctor.iSup_obj,
    Set.mem_union, Set.mem_iUnion, not_or, not_exists,
    stdSimplex.mem_face_iff, leftBlock, rightBlock, omittedPair,
    Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
  constructor
  · rintro ⟨⟨hl, hr⟩, hm⟩
    push Not at hl hr
    obtain ⟨j, hj⟩ := hl
    obtain ⟨k, hk⟩ := hr
    refine ⟨⟨⟨_, (support_iff a _).2 ⟨k, rfl⟩, hk⟩,
      ⟨_, (support_iff a _).2 ⟨j, rfl⟩, hj⟩⟩, ?_⟩
    intro l hli
    by_contra! h
    apply hm l hli
    intro m
    exact ⟨fun e ↦ h.2 ((support_iff a _).2 ⟨m, e⟩),
      fun e ↦ h.1 ((support_iff a _).2 ⟨m, e⟩)⟩
  · rintro ⟨⟨⟨l, hl, hl'⟩, ⟨r, hr, hr'⟩⟩, hm⟩
    obtain ⟨l', rfl⟩ := (support_iff a l).1 hl
    obtain ⟨r', rfl⟩ := (support_iff a r).1 hr
    refine ⟨⟨fun h ↦ Nat.not_lt_of_ge (h r') hr',
      fun h ↦ Nat.not_lt_of_ge hl' (h l')⟩, ?_⟩
    intro j hj h
    rcases hm j hj with hleft | hright
    · obtain ⟨k, hk⟩ := (support_iff a _).1 hleft
      exact (h k).2 hk
    · obtain ⟨k, hk⟩ := (support_iff a _).1 hright
      exact (h k).1 hk

private abbrev Lower {n : ℕ} (i : Fin (n + 1)) :=
  {S : Finset (Vertices n) // Missing i S ∧ pivot i S ∉ S}

private theorem lower_card_pos {n : ℕ} {i : Fin (n + 1)} (S : Lower i) : 0 < S.val.card :=
  Finset.card_pos.2 (crosses_nonempty S.property.1.1)

private abbrev lowerDim {n : ℕ} {i : Fin (n + 1)} (S : Lower i) := S.val.card - 1

private noncomputable def upperSimplex {n : ℕ} {i : Fin (n + 1)} (S : Lower i) :
    (Δ[n + n + 1] : SSet.{u}).nonDegenerate (lowerDim S + 1) :=
  stdSimplex.nonDegenerateEquiv'.symm
    ⟨insert (pivot i S.val) S.val, by
      change (insert (pivot i S.val) S.val).card = lowerDim S + 1 + 1
      rw [Finset.card_insert_of_notMem S.property.2]
      have := lower_card_pos S
      dsimp [lowerDim]
      omega⟩

private theorem support_upper {n : ℕ} {i : Fin (n + 1)} (S : Lower i) :
    support (upperSimplex.{u} S) = insert (pivot i S.val) S.val :=
  congrArg Subtype.val (Equiv.apply_symm_apply stdSimplex.nonDegenerateEquiv' _)


private noncomputable def pivotIndex {n : ℕ} {i : Fin (n + 1)} (S : Lower i) :
    Fin (lowerDim S + 2) :=
  let h := (support_iff (upperSimplex.{u} S) (pivot i S.val)).1
    (by rw [support_upper]; exact Finset.mem_insert_self _ _)
  Classical.choose h

private theorem upper_at_pivotIndex {n : ℕ} {i : Fin (n + 1)} (S : Lower i) :
    (upperSimplex.{u} S).val (pivotIndex.{u} S) = pivot i S.val :=
  Classical.choose_spec ((support_iff (upperSimplex.{u} S) (pivot i S.val)).1
    (by rw [support_upper]; exact Finset.mem_insert_self _ _))

private noncomputable def lowerSimplex {n : ℕ} {i : Fin (n + 1)} (S : Lower i) :
    (Δ[n + n + 1] : SSet.{u}).nonDegenerate (lowerDim S) :=
  ⟨Δ[n + n + 1].δ (pivotIndex.{u} S) (upperSimplex S).val, by
    rw [stdSimplex.mem_nonDegenerate_iff_strictMono]
    exact ((stdSimplex.mem_nonDegenerate_iff_strictMono _).1 (upperSimplex S).property).comp
      (Fin.strictMono_succAbove _)⟩

private theorem support_lower {n : ℕ} {i : Fin (n + 1)} (S : Lower i) :
    support (lowerSimplex.{u} S) = S.val := by
  ext z
  rw [support_iff]
  change (∃ j, (Δ[n + n + 1] : SSet.{u}).δ (pivotIndex.{u} S) (upperSimplex S).val j = z) ↔ _
  simp only [stdSimplex.δ_apply]
  have hn := stdSimplex.mem_nonDegenerate_iff_strictMono _ |>.1 (upperSimplex.{u} S).property
  constructor
  · rintro ⟨j, rfl⟩
    have hm := (support_iff (upperSimplex.{u} S) _).2 ⟨(pivotIndex.{u} S).succAbove j, rfl⟩
    rw [support_upper, Finset.mem_insert] at hm
    refine hm.resolve_left (fun e ↦ ?_)
    exact Fin.succAbove_ne _ _ (hn.injective (e.trans (upper_at_pivotIndex S).symm))
  · intro hz
    have hm : z ∈ support (upperSimplex.{u} S) := by
      rw [support_upper]
      exact Finset.mem_insert_of_mem hz
    obtain ⟨j, hj⟩ := (support_iff (upperSimplex.{u} S) z).1 hm
    have hj' : j ≠ pivotIndex.{u} S := fun e ↦
      S.property.2 (((e ▸ upper_at_pivotIndex S).symm.trans hj) ▸ hz)
    obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hj'
    exact ⟨k, hk ▸ hj⟩

private theorem face_support {n d : ℕ}
    (a : (Δ[n + n + 1] : SSet.{u}).nonDegenerate d) :
    stdSimplex.face (support a) = Subcomplex.ofSimplex a.val :=
  stdSimplex.face_nonDegenerateEquiv' a

private theorem eq_simplex_iff_support {n d e : ℕ}
    (a : (Δ[n + n + 1] : SSet.{u}).nonDegenerate d)
    (b : (Δ[n + n + 1] : SSet.{u}).nonDegenerate e) :
    SSet.S.mk a.val = SSet.S.mk b.val ↔ support a = support b := by
  rw [SSet.S.eq_iff_ofSimplex_eq a.val b.val a.property b.property, ← face_support, ← face_support]
  exact ⟨fun h ↦ Finset.Subset.antisymm
    ((stdSimplex.face_le_face_iff _ _).1 h.le) ((stdSimplex.face_le_face_iff _ _).1 h.ge),
    congrArg stdSimplex.face⟩

private theorem upperPivot_mem {n : ℕ} {i : Fin (n + 1)} (S : Lower i) :
    pivot i (support (upperSimplex.{u} S)) ∈ support (upperSimplex.{u} S) := by
  rw [support_upper, pivot_insert_pivot]
  exact Finset.mem_insert_self _ _

private theorem lowerPivot_notMem {n : ℕ} {i : Fin (n + 1)} (S : Lower i) :
    pivot i (support (lowerSimplex.{u} S)) ∉ support (lowerSimplex.{u} S) := by
  rw [support_lower]
  exact S.property.2

@[implicit_reducible]
private noncomputable def pairingCore {n : ℕ} {i : Fin (n + 1)} (hi : i ≠ 0) :
    (domain.{u} i).PairingCore where
  ι := Lower i
  dim := lowerDim
  simplex S := (upperSimplex S).val
  index := pivotIndex.{u}
  nonDegenerate₁ S := (upperSimplex S).property
  nonDegenerate₂ S := (lowerSimplex S).property
  notMem₁ S := (notMem_domain_iff i (upperSimplex S)).2
    (by rw [support_upper]; exact missing_insert S.property.1)
  notMem₂ S := (notMem_domain_iff i (lowerSimplex S)).2
    (by rw [support_lower]; exact S.property.1)
  injective_type₁' {S T} h := by
    have he := (eq_simplex_iff_support (upperSimplex S) (upperSimplex T)).1 h
    apply Subtype.ext
    have erase (U : Lower i) :
        (support (upperSimplex.{u} U)).erase (pivot i (support (upperSimplex.{u} U))) = U.val := by
      rw [support_upper, pivot_insert_pivot, Finset.erase_insert U.property.2]
    rw [← erase S, ← erase T, he]
  injective_type₂' {S T} h := by
    apply Subtype.ext
    simpa only [support_lower] using (eq_simplex_iff_support (lowerSimplex S) (lowerSimplex T)).1 h
  type₁_ne_type₂' S T h := by
    have he := (eq_simplex_iff_support (upperSimplex S) (lowerSimplex T)).1 h
    exact lowerPivot_notMem T (he ▸ upperPivot_mem S)
  surjective' a := by
    let simplex := a.1
    let b : (Δ[n + n + 1] : SSet.{u}).nonDegenerate simplex.dim :=
      ⟨simplex.simplex, simplex.nonDegenerate⟩
    let R := support b
    have hR : Missing i R := (notMem_domain_iff i b).1 a.2
    by_cases hp : pivot i R ∈ R
    · let S : Lower i :=
        ⟨R.erase (pivot i R), missing_erase hi hR, by
          rw [pivot_erase_pivot]
          exact Finset.notMem_erase _ _⟩
      refine ⟨S, Or.inl ((eq_simplex_iff_support b (upperSimplex S)).2 ?_)⟩
      have hs : support (upperSimplex.{u} S) = R := by
        rw [support_upper]
        change insert (pivot i (R.erase (pivot i R))) (R.erase (pivot i R)) = R
        rw [pivot_erase_pivot, Finset.insert_erase hp]
      exact hs.symm
    · let S : Lower i := ⟨R, hR, hp⟩
      exact ⟨S, Or.inr ((eq_simplex_iff_support b (lowerSimplex S)).2 (support_lower S).symm)⟩

open Classical in
private theorem pairingRank_decreases {n : ℕ} {i : Fin (n + 1)} {S T : Lower i}
    (hne : S ≠ T) (hsub : S.val ⊂ insert (pivot i T.val) T.val) :
    (2 * S.val.card + if Secondary i S.val then 1 else 0) <
      (2 * T.val.card + if Secondary i T.val then 1 else 0) := by
  classical
  have hcard := Finset.card_lt_card hsub
  rw [Finset.card_insert_of_notMem T.property.2] at hcard
  have same_impossible (h : S.val.card = T.val.card) (hp : pivot i S.val = pivot i T.val) : False := by
    have hST : S.val ⊆ T.val := fun _ hx ↦
      (Finset.mem_insert.1 (hsub.le hx)).resolve_left
        (fun e ↦ S.property.2 (hp.symm ▸ e ▸ hx))
    exact hne (Subtype.ext (Finset.eq_of_subset_of_card_le hST h.ge))
  by_cases hS : Secondary i S.val
  · have hT := (secondary_insert_pivot i T.val).1 (hS.mono hsub.le)
    have hp : pivot i S.val = pivot i T.val := by simp [pivot, hS, hT]
    have hlt := lt_of_le_of_ne (Nat.lt_succ_iff.1 hcard) (fun e ↦ same_impossible e hp)
    simp only [hS, hT, ite_true]
    omega
  · by_cases hT : Secondary i T.val
    · simp only [hS, hT, ite_true, ite_false]
      omega
    · have hp : pivot i S.val = pivot i T.val := by simp [pivot, hS, hT]
      have hlt := lt_of_le_of_ne (Nat.lt_succ_iff.1 hcard) (fun e ↦ same_impossible e hp)
      simp only [hS, hT, ite_false, add_zero]
      omega

private theorem pairingCore_regular {n : ℕ} {i : Fin (n + 1)} (hi : i ≠ 0) :
    (pairingCore.{u} hi).IsRegular := by
  classical
  let P := pairingCore.{u} hi
  let rank : P.ι → ℕ := fun S ↦ 2 * S.val.card + if Secondary i S.val then 1 else 0
  constructor
  apply (measure rank).wf.mono
  intro S T h
  have hle : stdSimplex.face (support (lowerSimplex.{u} S)) <
      stdSimplex.face (support (upperSimplex.{u} T)) := by
    rw [face_support, face_support]
    exact h.2
  rw [support_lower, support_upper, lt_iff_le_not_ge,
    stdSimplex.face_le_face_iff, stdSimplex.face_le_face_iff] at hle
  exact pairingRank_decreases h.1 (lt_iff_le_not_ge.2 hle)

private theorem pairingCore_inner {n : ℕ} {i : Fin (n + 1)} (hi : i ≠ 0) :
    (pairingCore.{u} hi).IsInner := by
  let P := pairingCore.{u} hi
  have below (S : P.ι) : ∃ l ∈ support (upperSimplex.{u} S), l < pivot i S.val := by
    obtain ⟨l, hl, hlt⟩ := (pivot_interior hi S.property.1).1
    exact ⟨l, by rw [support_upper]; exact Finset.mem_insert_of_mem hl, hlt⟩
  have above (S : P.ι) : ∃ r ∈ support (upperSimplex.{u} S), pivot i S.val < r := by
    obtain ⟨r, hr, hlt⟩ := (pivot_interior hi S.property.1).2
    exact ⟨r, by rw [support_upper]; exact Finset.mem_insert_of_mem hr, hlt⟩
  constructor
  · intro S e
    obtain ⟨l, hl, hlt⟩ := below S
    obtain ⟨j, rfl⟩ := (support_iff (upperSimplex.{u} S) l).1 hl
    have hj : pivotIndex.{u} S ≤ j := by
      change pivotIndex.{u} S = 0 at e
      rw [e]
      exact Fin.zero_le j
    have h : (upperSimplex.{u} S).val (pivotIndex.{u} S) ≤ (upperSimplex.{u} S).val j :=
      stdSimplex.monotone_apply _ hj
    exact not_lt_of_ge ((upper_at_pivotIndex S) ▸ h) hlt
  · intro S e
    obtain ⟨r, hr, hlt⟩ := above S
    obtain ⟨j, rfl⟩ := (support_iff (upperSimplex.{u} S) r).1 hr
    have hj : j ≤ pivotIndex.{u} S := by
      change pivotIndex.{u} S = Fin.last (lowerDim S + 1) at e
      rw [e]
      exact Fin.le_last j
    have h : (upperSimplex.{u} S).val j ≤ (upperSimplex.{u} S).val (pivotIndex.{u} S) :=
      stdSimplex.monotone_apply _ hj
    exact not_lt_of_ge ((upper_at_pivotIndex S) ▸ h) hlt

/-- The doubled horn with both endpoint blocks is inner anodyne at a right horn. -/
theorem innerAnodyneExtensions_domain {n : ℕ} {i : Fin (n + 1)} (hi : i ≠ 0) :
    SSet.innerAnodyneExtensions (domain.{u} i).ι := by
  let P := pairingCore.{u} hi
  let : P.IsRegular := pairingCore_regular hi
  let : P.IsInner := pairingCore_inner hi
  exact P.pairing.innerAnodyneExtensions

private theorem inl_apply {d : SimplexCategory} (j : Fin (d.len + 1)) :
    (inl' d d).toOrderHom j = leftVertex j :=
  Fin.ext (congrArg Fin.val (inl'_eval d d j))

private theorem inr_rev_apply {d : SimplexCategory} (j : Fin (d.len + 1)) :
    (inr' d d).toOrderHom j.rev = rightVertex j := by
  apply Fin.ext
  rw [inr'_eval]
  change d.len + 1 + j.rev.val = d.len + d.len + 1 - j.val
  have := j.isLt
  rw [Fin.val_rev]
  omega

private theorem twistedArrowOrdinal_left_apply {d e : SimplexCategory} (f : d ⟶ e)
    (j : Fin (d.len + 1)) :
    (twistedArrowOrdinal.map f).toOrderHom (leftVertex j) = leftVertex (f.toOrderHom j) := by
  have h : inl' d d ≫ twistedArrowOrdinal.map f = f ≫ inl' e e :=
    inl_comp_tensorHom (x₁ := .of d) (x₂ := .of d) (y₁ := .of e) (y₂ := .of e)
      f (SimplexCategory.rev.map f)
  have hp := congrArg (fun g ↦ g.toOrderHom j) h
  change (twistedArrowOrdinal.map f).toOrderHom ((inl' d d).toOrderHom j) =
    (inl' e e).toOrderHom (f.toOrderHom j) at hp
  simpa only [inl_apply] using hp

private theorem twistedArrowOrdinal_right_apply {d e : SimplexCategory} (f : d ⟶ e)
    (j : Fin (d.len + 1)) :
    (twistedArrowOrdinal.map f).toOrderHom (rightVertex j) = rightVertex (f.toOrderHom j) := by
  have h : inr' d d ≫ twistedArrowOrdinal.map f = SimplexCategory.rev.map f ≫ inr' e e :=
    inr_comp_tensorHom (x₁ := .of d) (x₂ := .of d) (y₁ := .of e) (y₂ := .of e)
      f (SimplexCategory.rev.map f)
  have hp := congrArg (fun g ↦ g.toOrderHom j.rev) h
  change (twistedArrowOrdinal.map f).toOrderHom ((inr' d d).toOrderHom j.rev) =
    (inr' e e).toOrderHom ((SimplexCategory.rev.map f).toOrderHom j.rev) at hp
  simpa only [SimplexCategory.rev_map_apply, Fin.rev_rev, inr_rev_apply] using hp

private theorem left_or_right {n : ℕ} (z : Vertices n) :
    (∃ j : Fin (n + 1), leftVertex j = z) ∨ (∃ j : Fin (n + 1), rightVertex j = z) := by
  by_cases h : z.val ≤ n
  · exact Or.inl ⟨⟨z.val, Nat.lt_succ_of_le h⟩, Fin.ext rfl⟩
  · have hz := z.isLt
    refine Or.inr ⟨⟨n + n + 1 - z.val, by omega⟩, Fin.ext ?_⟩
    change n + n + 1 - (n + n + 1 - z.val) = z.val
    omega

private theorem twistedArrowOrdinal_range_left {d e : SimplexCategory} (f : d ⟶ e)
    (a : Fin (e.len + 1)) :
    leftVertex a ∈ Set.range (twistedArrowOrdinal.map f).toOrderHom ↔ a ∈ Set.range f.toOrderHom := by
  constructor
  · rintro ⟨k, hk⟩
    rcases left_or_right k with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [twistedArrowOrdinal_left_apply] at hk
      exact ⟨j, leftVertex_injective _ hk⟩
    · rw [twistedArrowOrdinal_right_apply] at hk
      exact ((leftVertex_ne_rightVertex _ _).symm hk).elim
  · rintro ⟨j, rfl⟩
    exact ⟨leftVertex j, twistedArrowOrdinal_left_apply f j⟩

private theorem twistedArrowOrdinal_range_right {d e : SimplexCategory} (f : d ⟶ e)
    (a : Fin (e.len + 1)) :
    rightVertex a ∈ Set.range (twistedArrowOrdinal.map f).toOrderHom ↔ a ∈ Set.range f.toOrderHom := by
  constructor
  · rintro ⟨k, hk⟩
    rcases left_or_right k with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [twistedArrowOrdinal_left_apply] at hk
      exact (leftVertex_ne_rightVertex _ _ hk).elim
    · rw [twistedArrowOrdinal_right_apply] at hk
      exact ⟨j, rightVertex_injective _ hk⟩
  · rintro ⟨j, rfl⟩
    exact ⟨rightVertex j, twistedArrowOrdinal_right_apply f j⟩

private theorem twistedArrowOrdinal_mono {d e : SimplexCategory} (f : d ⟶ e) [Mono f] :
    Mono (twistedArrowOrdinal.map f) := by
  rw [SimplexCategory.mono_iff_injective]
  intro x y h
  rcases left_or_right x with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;>
  rcases left_or_right y with ⟨b, rfl⟩ | ⟨b, rfl⟩
  · rw [twistedArrowOrdinal_left_apply, twistedArrowOrdinal_left_apply] at h
    exact congrArg leftVertex ((SimplexCategory.mono_iff_injective (f := f)).1 inferInstance
      (leftVertex_injective _ h))
  · rw [twistedArrowOrdinal_left_apply, twistedArrowOrdinal_right_apply] at h
    exact (leftVertex_ne_rightVertex _ _ h).elim
  · rw [twistedArrowOrdinal_right_apply, twistedArrowOrdinal_left_apply] at h
    exact ((leftVertex_ne_rightVertex _ _).symm h).elim
  · rw [twistedArrowOrdinal_right_apply, twistedArrowOrdinal_right_apply] at h
    exact congrArg rightVertex ((SimplexCategory.mono_iff_injective (f := f)).1 inferInstance
      (rightVertex_injective _ h))

private theorem simplex_range_comp_subset {d e k : SimplexCategory}
    (f : d ⟶ e) (g : e ⟶ k) :
    Set.range (f ≫ g).toOrderHom ⊆ Set.range g.toOrderHom :=
  fun _ ⟨j, hj⟩ ↦ ⟨f.toOrderHom j, hj⟩

private theorem simplex_factors_through_mono {d e k : SimplexCategory}
    (f : d ⟶ k) (g : e ⟶ k) [Mono g]
    (h : Set.range f.toOrderHom ⊆ Set.range g.toOrderHom) :
    ∃ a : d ⟶ e, a ≫ g = f := by
  classical
  have hgi := (SimplexCategory.mono_iff_injective (f := g)).1 inferInstance
  have hg := g.toOrderHom.monotone.strictMono_of_injective hgi
  choose q hq using fun z ↦ h (Set.mem_range_self z)
  let a : d ⟶ e := SimplexCategory.Hom.mk
    ⟨q, fun _ _ hab ↦ hg.le_iff_le.1 (by rw [hq, hq]; exact f.toOrderHom.monotone hab)⟩
  refine ⟨a, ?_⟩
  ext z : 3
  exact hq z

private theorem simplex_mono_with_range {d : SimplexCategory}
    (S : Finset (Fin (d.len + 1))) (hS : S.Nonempty) :
    ∃ e : SimplexCategory, ∃ g : e ⟶ d, Mono g ∧ Set.range g.toOrderHom = (S : Set _) := by
  have hc : S.card = S.card - 1 + 1 := by
    have := Finset.card_pos.2 hS
    omega
  let emb := S.orderEmbOfFin hc
  let g : ⦋S.card - 1⦌ ⟶ d := SimplexCategory.Hom.mk emb.toOrderHom
  refine ⟨_, g, (SimplexCategory.mono_iff_injective (f := g)).2 emb.injective, ?_⟩
  exact S.range_orderEmbOfFin hc

private theorem common_twisted_factor {d e₁ e₂ k : SimplexCategory}
    (f : e₁ ⟶ k) (g : e₂ ⟶ k) [Mono f] [Mono g]
    (a : d ⟶ twistedArrowOrdinal.obj e₁) (b : d ⟶ twistedArrowOrdinal.obj e₂)
    (h : a ≫ twistedArrowOrdinal.map f = b ≫ twistedArrowOrdinal.map g) :
    ∃ (e : SimplexCategory) (p : e ⟶ e₁) (q : e ⟶ e₂) (c : d ⟶ twistedArrowOrdinal.obj e),
      p ≫ f = q ≫ g ∧ c ≫ twistedArrowOrdinal.map p = a ∧ c ≫ twistedArrowOrdinal.map q = b := by
  classical
  let S : Finset (Fin (k.len + 1)) :=
    Finset.univ.filter fun z ↦ z ∈ Set.range f.toOrderHom ∧ z ∈ Set.range g.toOrderHom
  have ha := simplex_range_comp_subset a (twistedArrowOrdinal.map f)
  have hb := simplex_range_comp_subset b (twistedArrowOrdinal.map g)
  have hn : S.Nonempty := by
    rcases left_or_right ((a ≫ twistedArrowOrdinal.map f).toOrderHom 0) with ⟨z, hz⟩ | ⟨z, hz⟩
    · have hl : leftVertex z ∈ Set.range (a ≫ twistedArrowOrdinal.map f).toOrderHom := ⟨0, hz.symm⟩
      have hR := hl
      rw [h] at hR
      exact ⟨z, Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (twistedArrowOrdinal_range_left f z).1 (ha hl), (twistedArrowOrdinal_range_left g z).1 (hb hR)⟩⟩
    · have hl : rightVertex z ∈ Set.range (a ≫ twistedArrowOrdinal.map f).toOrderHom := ⟨0, hz.symm⟩
      have hR := hl
      rw [h] at hR
      exact ⟨z, Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (twistedArrowOrdinal_range_right f z).1 (ha hl), (twistedArrowOrdinal_range_right g z).1 (hb hR)⟩⟩
  obtain ⟨e, r, hrMono, hr⟩ := simplex_mono_with_range S hn
  let : Mono r := hrMono
  have hrf : Set.range r.toOrderHom ⊆ Set.range f.toOrderHom := by
    rw [hr]
    exact fun _ hx ↦ (Finset.mem_filter.1 hx).2.1
  have hrg : Set.range r.toOrderHom ⊆ Set.range g.toOrderHom := by
    rw [hr]
    exact fun _ hx ↦ (Finset.mem_filter.1 hx).2.2
  obtain ⟨p, hp⟩ := simplex_factors_through_mono r f hrf
  obtain ⟨q, hq⟩ := simplex_factors_through_mono r g hrg
  have hc : Set.range (a ≫ twistedArrowOrdinal.map f).toOrderHom ⊆
      Set.range (twistedArrowOrdinal.map r).toOrderHom := by
    intro z hz
    have hz' := hz
    rw [h] at hz'
    rcases left_or_right z with ⟨x, rfl⟩ | ⟨x, rfl⟩
    · apply (twistedArrowOrdinal_range_left r x).2
      rw [hr]
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (twistedArrowOrdinal_range_left f x).1 (ha hz), (twistedArrowOrdinal_range_left g x).1 (hb hz')⟩
    · apply (twistedArrowOrdinal_range_right r x).2
      rw [hr]
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _,
        (twistedArrowOrdinal_range_right f x).1 (ha hz), (twistedArrowOrdinal_range_right g x).1 (hb hz')⟩
  let : Mono (twistedArrowOrdinal.map r) := twistedArrowOrdinal_mono r
  obtain ⟨c, hcr⟩ := simplex_factors_through_mono _ (twistedArrowOrdinal.map r) hc
  let : Mono (twistedArrowOrdinal.map f) := twistedArrowOrdinal_mono f
  let : Mono (twistedArrowOrdinal.map g) := twistedArrowOrdinal_mono g
  refine ⟨e, p, q, c, hp.trans hq.symm, ?_, ?_⟩
  · apply (cancel_mono (twistedArrowOrdinal.map f)).1
    rw [Category.assoc, ← Functor.map_comp, hp, hcr]
  · apply (cancel_mono (twistedArrowOrdinal.map g)).1
    rw [Category.assoc, ← Functor.map_comp, hq, hcr, h]

private theorem inl_mono (d : SimplexCategory) : Mono (inl' d d) :=
  (SimplexCategory.mono_iff_injective (f := inl' d d)).2
    (fun a b h ↦ leftVertex_injective _ (by simpa only [inl_apply] using h))

private theorem inr_mono (d : SimplexCategory) : Mono (inr' d d) := by
  rw [SimplexCategory.mono_iff_injective]
  intro a b h
  have e : rightVertex a.rev = rightVertex b.rev := by
    rw [← inr_rev_apply, ← inr_rev_apply, Fin.rev_rev, Fin.rev_rev, h]
  exact Fin.rev_injective (rightVertex_injective _ e)

private theorem inl_range_iff {d : SimplexCategory} (z : Vertices d.len) :
    z ∈ Set.range (inl' d d).toOrderHom ↔ z.val ≤ d.len := by
  constructor
  · rintro ⟨a, rfl⟩
    rw [inl_apply]
    exact leftVertex_le a
  · intro hz
    refine ⟨⟨z.val, Nat.lt_succ_of_le hz⟩, ?_⟩
    rw [inl_apply]
    exact Fin.ext rfl

private theorem inr_range_iff {d : SimplexCategory} (z : Vertices d.len) :
    z ∈ Set.range (inr' d d).toOrderHom ↔ d.len < z.val := by
  constructor
  · rintro ⟨a, rfl⟩
    have h := lt_rightVertex a.rev
    rw [← inr_rev_apply, Fin.rev_rev] at h
    exact h
  · intro hz
    rcases left_or_right z with ⟨a, rfl⟩ | ⟨a, rfl⟩
    · exact (Nat.not_le_of_gt hz (leftVertex_le a)).elim
    · exact ⟨a.rev, inr_rev_apply a⟩

private theorem mem_domain_simp {n : ℕ} {i : Fin (n + 1)} {d : SimplexCategory}
    (a : d ⟶ twistedArrowOrdinal.obj ⦋n⦌) :
    stdSimplex.objEquiv.symm a ∈ (domain.{u} i).obj (op d) ↔
      (∀ a' : Fin (d.len + 1), (a.toOrderHom a').val ≤ n) ∨
      (∀ a' : Fin (d.len + 1), n < (a.toOrderHom a').val) ∨
      ∃ j : Fin (n + 1), j ≠ i ∧
        leftVertex j ∉ Set.range a.toOrderHom ∧ rightVertex j ∉ Set.range a.toOrderHom := by
  cases d with
  | mk k =>
    let a' : (Δ[n + n + 1] : SSet.{u}) _⦋k⦌ := stdSimplex.objEquiv.symm a
    change a' ∈ (domain.{u} i).obj (op ⦋k⦌) ↔ _
    have hface (S : Finset (Vertices n)) :
        a' ∈ (stdSimplex.face S).obj (op ⦋k⦌) ↔ ∀ j : Fin (k + 1), a.toOrderHom j ∈ S :=
      stdSimplex.mem_face_iff S a'
    simp only [domain, CategoryTheory.Subfunctor.max_obj, CategoryTheory.Subfunctor.iSup_obj,
      Set.mem_union, Set.mem_iUnion, exists_prop, hface, leftBlock, rightBlock, omittedPair,
      Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true, or_assoc,
      SimplexCategory.len_mk, Set.mem_range, not_exists, ← forall_and]
    constructor <;> rintro (hl | hr | ⟨j, hj, hab⟩)
    all_goals first | exact Or.inl hl | exact Or.inr (Or.inl hr) |
      exact Or.inr (Or.inr ⟨j, hj, fun a ↦ (hab a).symm⟩)

-- A simplex of the specified subcomplex factors through one endpoint
-- block or the doubled ordinal of a simplex of the prescribed horn.
private inductive Cover {n : ℕ} (i : Fin (n + 1)) (d : SimplexCategory)
  | left (a : d ⟶ ⦋n⦌)
  | right (a : d ⟶ ⦋n⦌)
  | horn {e : SimplexCategory} (f : e ⟶ ⦋n⦌) (hf : Mono f)
      (hh : stdSimplex.objEquiv.symm f ∈ (SSet.horn.{u} n i).obj (op e))
      (a : d ⟶ twistedArrowOrdinal.obj e)

private def Cover.simplex {n : ℕ} {i : Fin (n + 1)} {d : SimplexCategory}
    (c : Cover.{u} i d) : d ⟶ twistedArrowOrdinal.obj ⦋n⦌ :=
  match c with
  | .left a => a ≫ inl' _ _
  | .right a => a ≫ inr' _ _
  | .horn f _ _ a => a ≫ twistedArrowOrdinal.map f

private theorem cover_of_mem_domain {m : ℕ} {i : Fin (m + 2)} {d : SimplexCategory}
    (a : d ⟶ twistedArrowOrdinal.obj ⦋m + 1⦌)
    (ha : stdSimplex.objEquiv.symm a ∈ (domain.{u} i).obj (op d)) :
    ∃ c : Cover.{u} i d, c.simplex = a := by
  let : Mono (inl' ⦋m + 1⦌ ⦋m + 1⦌) := inl_mono _
  let : Mono (inr' ⦋m + 1⦌ ⦋m + 1⦌) := inr_mono _
  rcases (mem_domain_simp a).1 ha with hl | hr | ⟨j, hj, hLj, hRj⟩
  · obtain ⟨f, hf⟩ := simplex_factors_through_mono a (inl' _ _) (by
      rintro _ ⟨v, rfl⟩
      exact (inl_range_iff _).2 (hl v))
    exact ⟨.left f, hf⟩
  · obtain ⟨f, hf⟩ := simplex_factors_through_mono a (inr' _ _) (by
      rintro _ ⟨v, rfl⟩
      exact (inr_range_iff _).2 (hr v))
    exact ⟨.right f, hf⟩
  · let f : ⦋m⦌ ⟶ ⦋m + 1⦌ := SimplexCategory.δ j
    have range_f : Set.range f.toOrderHom = {j}ᶜ := by
      change Set.range j.succAbove = _
      exact Fin.range_succAbove j
    have hf : stdSimplex.objEquiv.symm f ∈ (SSet.horn.{u} (m + 1) i).obj (op ⦋m⦌) := by
      rw [SSet.mem_horn_iff_notMem_range]
      refine ⟨j, hj, ?_⟩
      change j ∉ Set.range f.toOrderHom
      rw [range_f]
      exact fun h ↦ h rfl
    let : Mono (twistedArrowOrdinal.map f) := twistedArrowOrdinal_mono f
    obtain ⟨p, hp⟩ := simplex_factors_through_mono a (twistedArrowOrdinal.map f) (by
      intro z hz
      rcases left_or_right z with ⟨v, rfl⟩ | ⟨v, rfl⟩
      · apply (twistedArrowOrdinal_range_left f v).2
        rw [range_f]
        rintro rfl
        exact hLj hz
      · apply (twistedArrowOrdinal_range_right f v).2
        rw [range_f]
        rintro rfl
        exact hRj hz)
    exact ⟨.horn f inferInstance hf p, hp⟩

private theorem horn_simplex_precomp {n : ℕ} {i : Fin (n + 1)} {d e : SimplexCategory}
    (a : d ⟶ e) (f : e ⟶ ⦋n⦌) (h : stdSimplex.objEquiv.symm f ∈ (SSet.horn.{u} n i).obj (op e)) :
    stdSimplex.objEquiv.symm (a ≫ f) ∈ (SSet.horn.{u} n i).obj (op d) := by
  have hs := (SSet.horn.{u} n i).map a.op h
  exact hs

private def Cover.precomp {n : ℕ} {i : Fin (n + 1)} {d e : SimplexCategory}
    (k : d ⟶ e) (c : Cover.{u} i e) : Cover.{u} i d :=
  match c with
  | .left a => .left (k ≫ a)
  | .right a => .right (k ≫ a)
  | .horn f hf hh a => .horn f hf hh (k ≫ a)

private theorem Cover.precomp_simplex {n : ℕ} {i : Fin (n + 1)} {d e : SimplexCategory}
    (k : d ⟶ e) (c : Cover.{u} i e) :
    (c.precomp k).simplex = k ≫ c.simplex := by
  cases c <;> exact Category.assoc _ _ _

private def Cover.value {n : ℕ} {i : Fin (n + 1)} {d : SimplexCategory}
    {X : SSet.{u}} (u : (SSet.horn.{u} n i : SSet.{u}) ⟶ twistedArrow X)
    (x y : X _⦋n⦌) (c : Cover.{u} i d) : X.obj (op d) :=
  match c with
  | .left a => X.map a.op x
  | .right a => X.map a.op y
  | .horn f _ hh a => X.map a.op (u.app _ ⟨stdSimplex.objEquiv.symm f, hh⟩)

private theorem Cover.precomp_value {n : ℕ} {i : Fin (n + 1)} {d e : SimplexCategory}
    {X : SSet.{u}} (u : (SSet.horn.{u} n i : SSet.{u}) ⟶ twistedArrow X)
    (x y : X _⦋n⦌) (k : d ⟶ e) (c : Cover.{u} i e) :
    (c.precomp k).value u x y = X.map k.op (c.value u x y) := by
  cases c <;> simp [Cover.precomp, Cover.value, op_comp, Functor.map_comp]

private abbrev hornValue {n : ℕ} {i : Fin (n + 1)}
    {X : SSet.{u}} (u : (SSet.horn.{u} n i : SSet.{u}) ⟶ twistedArrow X)
    {e : SimplexCategory} (f : e ⟶ ⦋n⦌)
    (hf : stdSimplex.objEquiv.symm f ∈ (SSet.horn.{u} n i).obj (op e)) :
    X.obj (op (twistedArrowOrdinal.obj e)) :=
  u.app _ ⟨stdSimplex.objEquiv.symm f, hf⟩

private theorem hornValue_precomp {n : ℕ} {i : Fin (n + 1)}
    {X : SSet.{u}} (u : (SSet.horn.{u} n i : SSet.{u}) ⟶ twistedArrow X)
    {d e : SimplexCategory} (a : d ⟶ e) (f : e ⟶ ⦋n⦌)
    (hf : stdSimplex.objEquiv.symm f ∈ (SSet.horn.{u} n i).obj (op e)) :
    hornValue u (a ≫ f) (horn_simplex_precomp a f hf) =
      X.map (twistedArrowOrdinal.map a).op (hornValue u f hf) := by
  exact NatTrans.naturality_apply u a.op ⟨stdSimplex.objEquiv.symm f, hf⟩

private structure BoundaryValues {n : ℕ} {i : Fin (n + 1)}
    {X : SSet.{u}} (u : (SSet.horn.{u} n i : SSet.{u}) ⟶ twistedArrow X)
    (x y : X _⦋n⦌) : Prop where
  left {e : SimplexCategory} (f : e ⟶ ⦋n⦌)
    (hf : stdSimplex.objEquiv.symm f ∈ (SSet.horn.{u} n i).obj (op e)) :
    X.map (inl' e e).op (hornValue u f hf) = X.map f.op x
  right {e : SimplexCategory} (f : e ⟶ ⦋n⦌)
    (hf : stdSimplex.objEquiv.symm f ∈ (SSet.horn.{u} n i).obj (op e)) :
    X.map (inr' e e).op (hornValue u f hf) = X.map (SimplexCategory.rev.map f).op y

private theorem left_ne_right {d e : SimplexCategory} (a b : d ⟶ e) :
    a ≫ inl' e e ≠ b ≫ inr' e e := by
  intro h
  have hp := congrArg (fun k ↦ k.toOrderHom 0) h
  change (inl' e e).toOrderHom (a.toOrderHom 0) =
    (inr' e e).toOrderHom (b.toOrderHom 0) at hp
  have hl := (inl_range_iff _).1 ⟨a.toOrderHom 0, rfl⟩
  have hr := (inr_range_iff _).1 ⟨b.toOrderHom 0, rfl⟩
  rw [hp] at hl
  exact Nat.not_le_of_gt hr hl

private theorem lands_inl_of_twisted_map {d e k : SimplexCategory}
    (a : d ⟶ twistedArrowOrdinal.obj e) (f : e ⟶ k) (b : d ⟶ k)
    (h : b ≫ inl' k k = a ≫ twistedArrowOrdinal.map f) :
    ∃ p : d ⟶ e, p ≫ inl' e e = a ∧ p ≫ f = b := by
  let : Mono (inl' e e) := inl_mono _
  let : Mono (inl' k k) := inl_mono _
  obtain ⟨p, hp⟩ := simplex_factors_through_mono a (inl' e e) (by
    rintro z ⟨l, rfl⟩
    apply (inl_range_iff _).2
    rcases left_or_right (a.toOrderHom l) with ⟨j, hj⟩ | ⟨j, hj⟩
    · rw [← hj]
      exact leftVertex_le j
    · have hl := congrArg (fun k' ↦ k'.toOrderHom l) h
      change (inl' k k).toOrderHom (b.toOrderHom l) =
        (twistedArrowOrdinal.map f).toOrderHom (a.toOrderHom l) at hl
      rw [← hj, twistedArrowOrdinal_right_apply, inl_apply] at hl
      exact (leftVertex_ne_rightVertex _ _ hl).elim)
  refine ⟨p, hp, (cancel_mono (inl' k k)).1 ?_⟩
  have he : inl' e e ≫ twistedArrowOrdinal.map f = f ≫ inl' k k :=
    inl_comp_tensorHom (x₁ := .of e) (x₂ := .of e) (y₁ := .of k) (y₂ := .of k)
      f (SimplexCategory.rev.map f)
  rw [Category.assoc, ← he, ← Category.assoc, hp, ← h]

private theorem lands_inr_of_twisted_map {d e k : SimplexCategory}
    (a : d ⟶ twistedArrowOrdinal.obj e) (f : e ⟶ k) (b : d ⟶ k)
    (h : b ≫ inr' k k = a ≫ twistedArrowOrdinal.map f) :
    ∃ p : d ⟶ e, p ≫ inr' e e = a ∧ p ≫ SimplexCategory.rev.map f = b := by
  let : Mono (inr' e e) := inr_mono _
  let : Mono (inr' k k) := inr_mono _
  obtain ⟨p, hp⟩ := simplex_factors_through_mono a (inr' e e) (by
    rintro z ⟨l, rfl⟩
    apply (inr_range_iff _).2
    rcases left_or_right (a.toOrderHom l) with ⟨j, hj⟩ | ⟨j, hj⟩
    · have hl := congrArg (fun k' ↦ k'.toOrderHom l) h
      change (inr' k k).toOrderHom (b.toOrderHom l) =
        (twistedArrowOrdinal.map f).toOrderHom (a.toOrderHom l) at hl
      rw [← hj, twistedArrowOrdinal_left_apply] at hl
      exact (Nat.not_lt_of_ge (leftVertex_le _)
        (hl ▸ (inr_range_iff _).1 ⟨b.toOrderHom l, rfl⟩)).elim
    · rw [← hj]
      exact lt_rightVertex j)
  refine ⟨p, hp, (cancel_mono (inr' k k)).1 ?_⟩
  have he : inr' e e ≫ twistedArrowOrdinal.map f = SimplexCategory.rev.map f ≫ inr' k k :=
    inr_comp_tensorHom (x₁ := .of e) (x₂ := .of e) (y₁ := .of k) (y₂ := .of k)
      f (SimplexCategory.rev.map f)
  rw [Category.assoc, ← he, ← Category.assoc, hp, ← h]

private theorem equal_horn_values {n : ℕ} {i : Fin (n + 1)}
    {X : SSet.{u}} (u : (SSet.horn.{u} n i : SSet.{u}) ⟶ twistedArrow X)
    {d e₁ e₂ : SimplexCategory} (f : e₁ ⟶ ⦋n⦌) (g : e₂ ⟶ ⦋n⦌) [Mono f] [Mono g]
    (hf : stdSimplex.objEquiv.symm f ∈ (SSet.horn.{u} n i).obj (op e₁))
    (hg : stdSimplex.objEquiv.symm g ∈ (SSet.horn.{u} n i).obj (op e₂))
    (a : d ⟶ twistedArrowOrdinal.obj e₁) (b : d ⟶ twistedArrowOrdinal.obj e₂)
    (h : a ≫ twistedArrowOrdinal.map f = b ≫ twistedArrowOrdinal.map g) :
    X.map a.op (hornValue u f hf) = X.map b.op (hornValue u g hg) := by
  obtain ⟨_, p, q, c, he, ha, hb⟩ := common_twisted_factor f g a b h
  rw [← ha, ← hb, op_comp, op_comp, Functor.map_comp, Functor.map_comp,
    ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    ← hornValue_precomp u p f hf, ← hornValue_precomp u q g hg]
  congr 1
  apply congrArg (fun t ↦ u.app _ t)
  exact Subtype.ext (congrArg stdSimplex.objEquiv.symm he)

private theorem left_horn_values {n : ℕ} {i : Fin (n + 1)}
    {X : SSet.{u}} {u : (SSet.horn.{u} n i : SSet.{u}) ⟶ twistedArrow X}
    {x y : X _⦋n⦌} (hv : BoundaryValues u x y)
    {d e : SimplexCategory} (a : d ⟶ ⦋n⦌) (f : e ⟶ ⦋n⦌)
    (hf : stdSimplex.objEquiv.symm f ∈ (SSet.horn.{u} n i).obj (op e))
    (b : d ⟶ twistedArrowOrdinal.obj e) (h : a ≫ inl' _ _ = b ≫ twistedArrowOrdinal.map f) :
    X.map a.op x = X.map b.op (hornValue u f hf) := by
  obtain ⟨p, hp, rfl⟩ := lands_inl_of_twisted_map b f a h
  rw [← hp, op_comp, op_comp, Functor.map_comp, Functor.map_comp,
    ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hv.left f hf]

private theorem right_horn_values {n : ℕ} {i : Fin (n + 1)}
    {X : SSet.{u}} {u : (SSet.horn.{u} n i : SSet.{u}) ⟶ twistedArrow X}
    {x y : X _⦋n⦌} (hv : BoundaryValues u x y)
    {d e : SimplexCategory} (a : d ⟶ ⦋n⦌) (f : e ⟶ ⦋n⦌)
    (hf : stdSimplex.objEquiv.symm f ∈ (SSet.horn.{u} n i).obj (op e))
    (b : d ⟶ twistedArrowOrdinal.obj e) (h : a ≫ inr' _ _ = b ≫ twistedArrowOrdinal.map f) :
    X.map a.op y = X.map b.op (hornValue u f hf) := by
  obtain ⟨p, hp, rfl⟩ := lands_inr_of_twisted_map b f a h
  rw [← hp, op_comp, op_comp, Functor.map_comp, Functor.map_comp,
    ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hv.right f hf]

private theorem equal_cover_values {n : ℕ} {i : Fin (n + 1)}
    {X : SSet.{u}} {u : (SSet.horn.{u} n i : SSet.{u}) ⟶ twistedArrow X}
    {x y : X _⦋n⦌} (hv : BoundaryValues u x y)
    {d : SimplexCategory} (A B : Cover.{u} i d) (h : A.simplex = B.simplex) :
    A.value u x y = B.value u x y := by
  let : Mono (inl' ⦋n⦌ ⦋n⦌) := inl_mono _
  let : Mono (inr' ⦋n⦌ ⦋n⦌) := inr_mono _
  cases A with
  | left a =>
    cases B with
    | left b => exact congrArg (fun f : d ⟶ ⦋n⦌ ↦ X.map f.op x) ((cancel_mono (inl' _ _)).1 h)
    | right b => exact (left_ne_right a b h).elim
    | horn f _ hf b => exact left_horn_values hv a f hf b h
  | right a =>
    cases B with
    | left b => exact (left_ne_right b a h.symm).elim
    | right b => exact congrArg (fun f : d ⟶ ⦋n⦌ ↦ X.map f.op y) ((cancel_mono (inr' _ _)).1 h)
    | horn f _ hf b => exact right_horn_values hv a f hf b h
  | horn f hmono hf a =>
    let : Mono f := hmono
    cases B with
    | left b => exact (left_horn_values hv b f hf a h.symm).symm
    | right b => exact (right_horn_values hv b f hf a h.symm).symm
    | horn g hmono' hg b =>
      let : Mono g := hmono'
      exact equal_horn_values u f g hf hg a b h

private noncomputable def chooseCover {m : ℕ} {i : Fin (m + 2)} {d : SimplexCategory}
    (a : (domain.{u} i : SSet.{u}).obj (op d)) : Cover.{u} i d :=
  Classical.choose (cover_of_mem_domain (stdSimplex.objEquiv a.val)
    (by simpa only [Equiv.symm_apply_apply] using a.property))

private theorem chooseCover_simplex {m : ℕ} {i : Fin (m + 2)} {d : SimplexCategory}
    (a : (domain.{u} i : SSet.{u}).obj (op d)) :
    (chooseCover a).simplex = stdSimplex.objEquiv a.val :=
  Classical.choose_spec (cover_of_mem_domain (stdSimplex.objEquiv a.val)
    (by simpa only [Equiv.symm_apply_apply] using a.property))

private noncomputable def hornDomainMap {m : ℕ} {i : Fin (m + 2)}
    {X : SSet.{u}} {u : (SSet.horn.{u} (m + 1) i : SSet.{u}) ⟶ twistedArrow X}
    {x y : X _⦋m + 1⦌} (hv : BoundaryValues u x y) :
    (domain.{u} i : SSet.{u}) ⟶ X where
  app d := ↾fun a ↦ (chooseCover a).value u x y
  naturality {d e} f := by
    apply ConcreteCategory.hom_ext
    intro a
    let a' := (domain.{u} i : SSet.{u}).map f a
    change (chooseCover a').value u x y = X.map f ((chooseCover a).value u x y)
    have h : (chooseCover a').simplex = ((chooseCover a).precomp f.unop).simplex := by
      rw [Cover.precomp_simplex, chooseCover_simplex, chooseCover_simplex]
      apply stdSimplex.objEquiv.symm.injective
      rw [Equiv.symm_apply_apply]
      change (stdSimplex.obj (twistedArrowOrdinal.obj ⦋m + 1⦌)).map f a.val = _
      rw [← stdSimplex.map_objEquiv_symm, Equiv.symm_apply_apply]
      rfl
    exact (equal_cover_values hv _ _ h).trans (Cover.precomp_value u x y f.unop (chooseCover a))

private theorem hornDomainMap_value {m : ℕ} {i : Fin (m + 2)}
    {X : SSet.{u}} {u : (SSet.horn.{u} (m + 1) i : SSet.{u}) ⟶ twistedArrow X}
    {x y : X _⦋m + 1⦌} (hv : BoundaryValues u x y)
    {d : SimplexCategory} (c : Cover.{u} i d)
    (h : stdSimplex.objEquiv.symm c.simplex ∈ (domain.{u} i).obj (op d)) :
    (hornDomainMap hv).app (op d) ⟨stdSimplex.objEquiv.symm c.simplex, h⟩ =
      c.value u x y := by
  change (chooseCover ⟨stdSimplex.objEquiv.symm c.simplex, h⟩).value u x y = _
  apply equal_cover_values hv
  rw [chooseCover_simplex, Equiv.apply_symm_apply]

private theorem boundaryValues_of_commSq {n : ℕ} {i : Fin (n + 1)}
    {X : SSet.{u}} {u : (SSet.horn.{u} n i : SSet.{u}) ⟶ twistedArrow X}
    {v : (Δ[n] : SSet.{u}) ⟶ X ⨯ X.op}
    (sq : CommSq u (SSet.horn.{u} n i).ι (twistedArrowProjection X) v) :
    BoundaryValues u (SSet.yonedaEquiv (v ≫ prod.fst))
      (SSet.opObjEquiv (SSet.yonedaEquiv (v ≫ prod.snd))) := by
  have hl : u ≫ twistedArrowSource X = (SSet.horn n i).ι ≫ (v ≫ prod.fst) := by
    simpa only [Category.assoc, twistedArrowProjection_fst] using
      congrArg (fun k ↦ k ≫ prod.fst) sq.w
  have hr : u ≫ twistedArrowTarget X = (SSet.horn n i).ι ≫ (v ≫ prod.snd) := by
    simpa only [Category.assoc, twistedArrowProjection_snd] using
      congrArg (fun k ↦ k ≫ prod.snd) sq.w
  constructor
  · intro e f hf
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app hl (op e))
      ⟨stdSimplex.objEquiv.symm f, hf⟩
    change (twistedArrowSource X).app (op e) (hornValue u f hf) =
      (v ≫ prod.fst).app (op e) (stdSimplex.objEquiv.symm f) at h
    rw [twistedArrowSource_app] at h
    rw [SSet.yonedaEquiv_naturality f (v ≫ prod.fst), SSet.yonedaEquiv_comp, SSet.yonedaEquiv_map]
    exact h
  · intro e f hf
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app hr (op e))
      ⟨stdSimplex.objEquiv.symm f, hf⟩
    change (twistedArrowTarget X).app (op e) (hornValue u f hf) =
      (v ≫ prod.snd).app (op e) (stdSimplex.objEquiv.symm f) at h
    have hv : X.op.map f.op (SSet.yonedaEquiv (v ≫ prod.snd)) =
        (v ≫ prod.snd).app (op e) (stdSimplex.objEquiv.symm f) := by
      rw [SSet.yonedaEquiv_naturality, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_map]
    have hc := congrArg SSet.opObjEquiv (h.trans hv.symm)
    rw [twistedArrowTarget_app, SSet.op_map, Equiv.apply_symm_apply] at hc
    exact hc

private theorem Cover.mem_domain {n : ℕ} {i : Fin (n + 1)} {d : SimplexCategory}
    (c : Cover.{u} i d) :
    stdSimplex.objEquiv.symm c.simplex ∈ (domain.{u} i).obj (op d) := by
  apply (mem_domain_simp c.simplex).2
  cases c with
  | left a =>
    exact Or.inl (fun k ↦ (inl_range_iff _).1 ⟨a.toOrderHom k, rfl⟩)
  | right a =>
    exact Or.inr (Or.inl (fun k ↦ (inr_range_iff _).1 ⟨a.toOrderHom k, rfl⟩))
  | @horn e f _ hf a =>
    cases e with
    | mk e =>
      rw [SSet.mem_horn_iff_notMem_range] at hf
      obtain ⟨j, hj, hmiss⟩ := hf
      have hmiss' : j ∉ Set.range f.toOrderHom := hmiss
      refine Or.inr (Or.inr ⟨j, hj, ?_, ?_⟩)
      · intro h
        exact hmiss' ((twistedArrowOrdinal_range_left f j).1
          (simplex_range_comp_subset a (twistedArrowOrdinal.map f) h))
      · intro h
        exact hmiss' ((twistedArrowOrdinal_range_right f j).1
          (simplex_range_comp_subset a (twistedArrowOrdinal.map f) h))

private theorem extend_hornDomainMap {m : ℕ} {i : Fin (m + 2)} (hi : 0 < i)
    {X : SSet.{u}} [X.Quasicategory]
    {u : (SSet.horn.{u} (m + 1) i : SSet.{u}) ⟶ twistedArrow X}
    {x y : X _⦋m + 1⦌} (hv : BoundaryValues u x y) :
    ∃ a : X.obj (op (twistedArrowOrdinal.obj ⦋m + 1⦌)),
      ∀ {d : SimplexCategory} (c : Cover.{u} i d), X.map c.simplex.op a = c.value u x y := by
  let : SSet.InnerFibration (terminal.from X) := (SSet.quasicategory_iff_innerFibration X).1 inferInstance
  have lift := (innerAnodyneExtensions_domain (Fin.ne_of_gt hi)) (terminal.from X)
    (SSet.mem_innerFibrations _)
  have sq : CommSq (hornDomainMap hv) (domain i).ι (terminal.from X) (terminal.from _) :=
    ⟨terminalIsTerminal.hom_ext _ _⟩
  obtain ⟨l⟩ := (lift.sq_hasLift sq).exists_lift
  refine ⟨SSet.yonedaEquiv l.l, fun c ↦ ?_⟩
  have hc := ConcreteCategory.congr_hom (NatTrans.congr_app l.fac_left (op _))
    ⟨stdSimplex.objEquiv.symm c.simplex, c.mem_domain⟩
  rw [SSet.yonedaEquiv_naturality, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_map]
  exact hc.trans (hornDomainMap_value hv c c.mem_domain)

end TwistedArrowHorn

open TwistedArrowHorn

private theorem twistedArrow_hasLiftingProperty_horn (X : SSet.{u}) [X.Quasicategory]
    {m : ℕ} {i : Fin (m + 2)} (hi : 0 < i) :
    HasLiftingProperty (SSet.horn.{u} (m + 1) i).ι (twistedArrowProjection X) := by
  refine ⟨?_⟩
  intro u v sq
  let x := SSet.yonedaEquiv (v ≫ prod.fst)
  let y := SSet.opObjEquiv (SSet.yonedaEquiv (v ≫ prod.snd))
  let hv : BoundaryValues u x y := boundaryValues_of_commSq sq
  obtain ⟨a, ha⟩ := extend_hornDomainMap hi hv
  let w : (Δ[m + 1] : SSet.{u}) ⟶ twistedArrow X := SSet.yonedaEquiv.symm a
  have hw : SSet.yonedaEquiv (X := twistedArrow X) w = a := Equiv.apply_symm_apply _ _
  refine ⟨⟨⟨w, ?_, ?_⟩⟩⟩
  · apply horn.hom_ext'
    intro j hj
    let f : ⦋m⦌ ⟶ ⦋m + 1⦌ := SimplexCategory.δ j
    let f₀ := SSet.yonedaEquiv (horn.ι i j hj)
    have hf₀ : f₀.val = stdSimplex.objEquiv.symm f := by
      dsimp only [f₀]
      rw [horn.yonedaEquiv_ι]
      change SSet.yonedaEquiv (stdSimplex.δ j) = _
      exact SSet.yonedaEquiv_map f
    have hf : stdSimplex.objEquiv.symm f ∈ (SSet.horn.{u} (m + 1) i).obj (op ⦋m⦌) :=
      hf₀ ▸ f₀.property
    apply SSet.yonedaEquiv.injective
    rw [horn.ι_ι_assoc]
    change SSet.yonedaEquiv (stdSimplex.map f ≫ w) =
      SSet.yonedaEquiv (horn.ι i j hj ≫ u)
    rw [← SSet.yonedaEquiv_naturality, SSet.yonedaEquiv_comp]
    change X.map (twistedArrowOrdinal.map f).op (SSet.yonedaEquiv (X := twistedArrow X) w) =
      u.app (op ⦋m⦌) f₀
    rw [hw]
    have ht := ha (.horn f inferInstance hf (𝟙 _))
    change X.map (𝟙 _ ≫ twistedArrowOrdinal.map f).op a =
      X.map (𝟙 _) (hornValue u f hf) at ht
    rw [Category.id_comp, X.map_id, ConcreteCategory.id_apply] at ht
    exact ht.trans (congrArg (fun s ↦ u.app (op ⦋m⦌) s) (Subtype.ext hf₀.symm))
  · apply prod.hom_ext
    · rw [Category.assoc, twistedArrowProjection_fst]
      apply SSet.yonedaEquiv.injective
      rw [SSet.yonedaEquiv_comp, hw,
        twistedArrowSource_app]
      have hl := ha (.left (𝟙 ⦋m + 1⦌))
      change X.map (𝟙 _ ≫ inl' ⦋m + 1⦌ ⦋m + 1⦌).op a = X.map (𝟙 _) x at hl
      rw [Category.id_comp] at hl
      change X.map (inl' ⦋m + 1⦌ ⦋m + 1⦌).op a = X.map (𝟙 (op ⦋m + 1⦌)) x at hl
      rwa [X.map_id, ConcreteCategory.id_apply] at hl
    · rw [Category.assoc, twistedArrowProjection_snd]
      apply SSet.yonedaEquiv.injective
      apply SSet.opObjEquiv.injective
      rw [SSet.yonedaEquiv_comp, hw,
        twistedArrowTarget_app]
      have hr := ha (.right (𝟙 ⦋m + 1⦌))
      change X.map (𝟙 _ ≫ inr' ⦋m + 1⦌ ⦋m + 1⦌).op a = X.map (𝟙 _) y at hr
      rw [Category.id_comp] at hr
      change X.map (inr' ⦋m + 1⦌ ⦋m + 1⦌).op a = X.map (𝟙 (op ⦋m + 1⦌)) y at hr
      rwa [X.map_id, ConcreteCategory.id_apply] at hr

/-- The actual twisted-arrow endpoint projection of any quasicategory is a right fibration
(HA Proposition 5.2.1.3). -/
theorem rightFibrations_twistedArrowProjection (X : SSet.{u}) [X.Quasicategory] :
    rightFibrations (twistedArrowProjection X) := by
  rintro _ _ _ @⟨m, i, hi⟩
  exact twistedArrow_hasLiftingProperty_horn _ hi

end LeanFormalizations.Quasicategories
