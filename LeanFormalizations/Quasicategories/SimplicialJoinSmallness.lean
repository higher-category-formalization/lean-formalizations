module

public import LeanFormalizations.Quasicategories.CardinalSmallness
public import LeanFormalizations.Quasicategories.SimplicialJoinDegeneracies

/-!
# Cardinal bounds for simplicial joins

The proof of HTT Lemma 5.3.1.21 uses smallness of the join of two small
diagram shapes. A nondegenerate join simplex determines two blocks, each
empty or carrying a nondegenerate simplex. Their sizes recover the degree
and cut, and the pair of simplices then determines the original simplex.
-/

public section

open CategoryTheory MonoidalCategory Opposite
open scoped Simplicial

universe u v

namespace LeanFormalizations.Quasicategories

open AugmentedSimplexCategory

private abbrev AugmentedNondegenerate (X : SSet.{u}) :=
  Σ A : AugmentedSimplexCategory, {x : (terminalAugmentation.obj X).obj (op A) //
    ¬ (terminalAugmentation.obj X).IsDegenerate (A := A) x}

private theorem ordinary_isDegenerate_iff (X : SSet.{u}) {n : ℕ} (x : X _⦋n⦌) :
    (terminalAugmentation.obj X).IsDegenerate (A := .of ⦋n⦌) x ↔ x ∈ X.degenerate n :=
  AugmentedSSet.isDegenerate_iff_mem_degenerate (terminalAugmentation.obj X) x

private def augmentedNondegenerateEquiv (X : SSet.{u}) :
    AugmentedNondegenerate X ≃ Option X.N where
  toFun
    | ⟨.star, _⟩ => none
    | ⟨.of ⟨n⟩, ⟨x, hx⟩⟩ =>
      some (SSet.N.mk x ((SSet.mem_nonDegenerate_iff_notMem_degenerate X x).2
        (fun hd ↦ hx ((ordinary_isDegenerate_iff X x).2 hd))))
  invFun
    | none => ⟨.star, ⟨PUnit.unit, AugmentedSSet.not_isDegenerate_at_empty _ _⟩⟩
    | some x =>
      ⟨.of ⦋x.dim⦌, ⟨x.simplex, fun hd ↦
        (SSet.mem_nonDegenerate_iff_notMem_degenerate X x.simplex).1 x.nonDegenerate
          ((ordinary_isDegenerate_iff X x.simplex).1 hd)⟩⟩
  left_inv := by
    rintro ⟨A, ⟨x, hx⟩⟩
    cases A with
    | star =>
      have hx' : x = PUnit.unit := @Subsingleton.elim PUnit inferInstance x PUnit.unit
      subst x
      rfl
    | of A => cases A; rfl
  right_inv := by
    intro x
    cases x with
    | none => rfl
    | some x =>
      obtain ⟨n, x, rfl⟩ := x.mk_surjective
      rfl

local notation "ordinal" n => (WithInitial.of ⦋n⦌ : AugmentedSimplexCategory)

private def cutBlocks (X Y : SSet.{u}) (n : ℕ)
    (q : Σ c, simplicialJoinCutTerms X Y (op ⦋n⦌) c)
    (hq : simplicialJoinDegreeEquiv X Y (op ⦋n⦌) q ∈ (simplicialJoin X Y).nonDegenerate n) :
    AugmentedNondegenerate X × AugmentedNondegenerate Y :=
  let j := joinCutObject (ordinal n) q.1
  have hq' := (SSet.mem_nonDegenerate_iff_notMem_degenerate (simplicialJoin X Y) _).1 hq
  (⟨j.left.1.unop, ⟨q.2.1, fun hx ↦
      hq' (simplicialJoinDegreeEquiv_mem_degenerate X Y q.1 q.2 (.inl hx))⟩⟩,
   ⟨j.left.2.unop, ⟨q.2.2, fun hy ↦
      hq' (simplicialJoinDegreeEquiv_mem_degenerate X Y q.1 q.2 (.inr hy))⟩⟩)

private noncomputable def joinNBlocks (X Y : SSet.{u}) (z : (simplicialJoin X Y).N) :
    AugmentedNondegenerate X × AugmentedNondegenerate Y :=
  let e := simplicialJoinDegreeEquiv X Y (op ⦋z.dim⦌)
  cutBlocks X Y z.dim (e.symm z.simplex) ((e.apply_symm_apply z.simplex).symm ▸ z.nonDegenerate)

private theorem joinNBlocks_mk (X Y : SSet.{u}) {n : ℕ}
    (q : Σ c, simplicialJoinCutTerms X Y (op ⦋n⦌) c)
    (hq : simplicialJoinDegreeEquiv X Y (op ⦋n⦌) q ∈ (simplicialJoin X Y).nonDegenerate n) :
    joinNBlocks X Y (SSet.N.mk _ hq) = cutBlocks X Y n q hq := by
  let e := simplicialJoinDegreeEquiv X Y (op ⦋n⦌)
  have compare (q' : _) (h : q' = q) (hq' : e q' ∈ (simplicialJoin X Y).nonDegenerate n) :
      cutBlocks X Y n q' hq' = cutBlocks X Y n q hq := by
    subst q'
    rfl
  exact compare (e.symm (e q)) (e.symm_apply_apply q)
    ((e.apply_symm_apply (e q)).symm ▸ hq)

private theorem exists_mk_cut (X Y : SSet.{u}) (z : (simplicialJoin X Y).N) :
    ∃ (n : ℕ) (q : Σ c, simplicialJoinCutTerms X Y (op ⦋n⦌) c)
      (hq : simplicialJoinDegreeEquiv X Y (op ⦋n⦌) q ∈ (simplicialJoin X Y).nonDegenerate n),
      z = SSet.N.mk _ hq := by
  obtain ⟨n, ⟨x, hx⟩, rfl⟩ := z.mk_surjective
  let e := simplicialJoinDegreeEquiv X Y (op ⦋n⦌)
  have hEq : e (e.symm x) = x := e.apply_symm_apply x
  refine ⟨n, e.symm x, hEq.symm ▸ hx, (SSet.N.ext_iff _ _).2 ?_⟩
  exact (SSet.S.ext_iff _ _).2 hEq.symm

private theorem cutBlocks_vertexCounts (X Y : SSet.{u}) (n : ℕ)
    (q : Σ c, simplicialJoinCutTerms X Y (op ⦋n⦌) c)
    (hq : simplicialJoinDegreeEquiv X Y (op ⦋n⦌) q ∈ (simplicialJoin X Y).nonDegenerate n) :
    let pair := cutBlocks X Y n q hq
    (vertexCount pair.1.1, vertexCount pair.2.1) = (q.1.val, n + 1 - q.1.val) := by
  change (vertexCount (joinCutObject (ordinal n) q.1).left.1.unop,
    vertexCount (joinCutObject (ordinal n) q.1).left.2.unop) = _
  have h := congrArg (fun p : AugmentedSimplexCategoryᵒᵖ × AugmentedSimplexCategoryᵒᵖ ↦
    (vertexCount p.1.unop, vertexCount p.2.unop)) (joinCutObject_left (ordinal n) q.1)
  simp only [unop_op, vertexCount_ofVertexCount] at h
  exact h

private theorem joinNBlocks_injective (X Y : SSet.{u}) : Function.Injective (joinNBlocks X Y) := by
  intro a b h
  obtain ⟨n, ⟨c, p⟩, hp, rfl⟩ := exists_mk_cut X Y a
  obtain ⟨m, ⟨d, q⟩, hq, rfl⟩ := exists_mk_cut X Y b
  rw [joinNBlocks_mk, joinNBlocks_mk] at h
  have hs := congrArg (fun pair : AugmentedNondegenerate X × AugmentedNondegenerate Y ↦
    (vertexCount pair.1.1, vertexCount pair.2.1)) h
  rw [cutBlocks_vertexCounts, cutBlocks_vertexCounts] at hs
  have hcd := congrArg Prod.fst hs
  have hrest := congrArg Prod.snd hs
  have hc : c.val ≤ n + 1 := Nat.le_of_lt_succ c.isLt
  have hd : d.val ≤ m + 1 := Nat.le_of_lt_succ d.isLt
  change c.val = d.val at hcd
  change n + 1 - c.val = m + 1 - d.val at hrest
  have hnm : n = m := by omega
  subst m
  have hcd' : c = d := Fin.ext hcd
  subst d
  have hl := congrArg Prod.fst h
  have hr := congrArg Prod.snd h
  have hpq : p = q := Prod.ext
    (congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.1 hl).2))
    (congrArg Subtype.val (eq_of_heq (Sigma.mk.inj_iff.1 hr).2))
  subst q
  rfl

/-- A nondegenerate simplex of a join determines its two nondegenerate block
simplices, using `none` for an empty block. -/
noncomputable def simplicialJoinNondegenerateEmbedding (X Y : SSet.{u}) :
    (simplicialJoin X Y).N ↪ Option X.N × Option Y.N :=
  (⟨joinNBlocks X Y, joinNBlocks_injective X Y⟩ :
    (simplicialJoin X Y).N ↪ AugmentedNondegenerate X × AugmentedNondegenerate Y).trans
      ((augmentedNondegenerateEquiv X).prodCongr (augmentedNondegenerateEquiv Y)).toEmbedding

/-- The join of two `κ`-small simplicial sets is `κ`-small for every infinite `κ`. -/
theorem IsKappaSmall.join {X Y : SSet.{u}} {κ : Cardinal.{v}}
    (hκ : Cardinal.aleph0 ≤ κ) (hX : IsKappaSmall X κ) (hY : IsKappaSmall Y κ) :
    IsKappaSmall (simplicialJoin X Y) κ :=
  (hasCardinalLT_prod hκ ((hasCardinalLT_option_iff _ _ hκ).2 hX)
    ((hasCardinalLT_option_iff _ _ hκ).2 hY)).of_injective _
    (simplicialJoinNondegenerateEmbedding X Y).injective

end LeanFormalizations.Quasicategories
