module

public import LeanFormalizations.Quasicategories.StrictSegalNerve
public import RiehlVerity.InfinityCosmos.EnrichedWalkingAdjunction
public import RiehlVerity.InfinityCosmos.WalkingWordSplice
public import RiehlVerity.InfinityCosmos.WalkingSubintervalRuns

/-!
# The homs of the walking adjunction are category nerves

Riehl–Verity, [*Homotopy coherent adjunctions*, Proposition 3.2.2, pp.824–825](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/adjunctions.pdf#page=23).
Cut the ordered alphabet at the shared line. The two compressed views
determine a unique normal word. In the view which sees the current
letter the next turn is strictly visible, while the opposite view
waits at its extreme until the string crosses the cut.

Mathlib [strict Segal core](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/StrictSegal.lean#L439-L510)
by Mario Carneiro, Emily Riehl, Joël Riou, Johan Commelin and Nick Ward
(copyright (c) 2024 Emily Riehl) and [quasicategory theorem](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/Quasicategory/StrictSegal.lean#L32-L100)
by Johan Commelin, Emily Riehl and Nick Ward (copyright (c) 2024 Nick Ward).
All rights reserved. Mathlib is licensed under Apache-2.0 (see
`LICENSES/Mathlib-Apache-2.0.txt`). Original contributions are licensed under MIT OR Apache-2.0.
-/

@[expose] public section

open CategoryTheory SimplexCategory
open scoped Simplicial

universe u

namespace LeanFormalizations.WalkingAdjunction
open Sign PairReduction Splice

namespace Join

variable {A B : Type} [DecidableEq B]

private theorem project_pair (f : A → B) (x y : A) (xs : List A) :
    project f (x :: y :: xs) =
      if f x = f y then project f (y :: xs) else f x :: project f (y :: xs) := by
  change (f y :: xs.map f).destutter' (· ≠ ·) (f x) = _
  rw [List.destutter']
  by_cases e : f x = f y
  · rw [ite_eq_right (fun h ↦ h e), ite_eq_left e, e]
    rfl
  · rw [ite_eq_left e, ite_eq_right e]
    rfl

private theorem project_id [DecidableEq A] {xs : List A} (h : Normal xs) :
    project id xs = xs := by
  match xs with
  | [] | [_] => rfl
  | x :: y :: ys =>
    rw [project_pair, id_eq, id_eq, ite_eq_right (normal_cons_iff _ _ _ |>.mp h).1, project_id h.tail]

private theorem project_last (f : A → B) (x : A) (xs : List A) :
    (project f (x :: xs)).getLast? = some (f ((x :: xs).getLast (by simp))) := by
  induction xs generalizing x with
  | nil => rfl
  | cons y ys ih =>
    rw [project_pair]
    split
    · exact ih y
    · have h := ih y
      generalize project f (y :: ys) = zs at h ⊢
      cases zs with
      | nil => contradiction
      | cons z zs => exact h

variable {n m N : ℕ} {s t : Sign}

private def encodeL (x : Fin (n + 2)) : Option (Fin (n + 1)) :=
  if h : x.val ≤ n then some ⟨x.val, by omega⟩ else none

private def encodeR (x : Fin (m + 2)) : Option (Fin (m + 1)) :=
  if h : x.val = 0 then none else some ⟨x.val - 1, by omega⟩

private def splitAt (n m : ℕ) (h : n + m = N) (x : Fin (N + 2)) :
    Fin (n + 1) ⊕ Fin (m + 1) :=
  if hx : x.val ≤ n then .inl ⟨x.val, by omega⟩ else .inr ⟨x.val - (n + 1), by omega⟩

private def joinAt (h : n + m = N) : Fin (n + 1) ⊕ Fin (m + 1) → Fin (N + 2)
  | .inl i => ⟨i.val, by omega⟩
  | .inr i => ⟨n + 1 + i.val, by omega⟩

private theorem join_split (h : n + m = N) : joinAt h ∘ splitAt n m h = id := by
  funext x
  simp only [Function.comp_apply, splitAt, id_eq]
  split <;> apply Fin.ext <;> simp only [joinAt]
  omega

private theorem split_join (h : n + m = N) : splitAt n m h ∘ joinAt h = id := by
  funext x
  cases x with
  | inl i => simp [joinAt, splitAt, show i.val ≤ n by omega]
  | inr i => simp [joinAt, splitAt, show ¬ n + 1 + i.val ≤ n by omega]

private theorem views (h : n + m = N) (xs : List (Fin (N + 2))) :
    left (project (splitAt n m h) xs) = project encodeL (project (clip 0 n) xs) ∧
    right (project (splitAt n m h) xs) = project encodeR (project (clip n m) xs) := by
  unfold left right
  simp only [project_project]
  constructor <;> congr 1 <;> funext x <;> by_cases hx : x.val ≤ n
  · simp [splitAt, hx, encodeL, clip, min_eq_left (show x.val ≤ n + 1 by omega)]
  · simp [splitAt, hx, encodeL, clip, min_eq_right (show n + 1 ≤ x.val by omega)]
  · simp [splitAt, hx, encodeR, clip, Nat.sub_eq_zero_of_le hx]
  · simp [splitAt, hx, encodeR, clip, min_eq_left (show x.val - n ≤ m + 1 by omega),
      show x.val - n ≠ 0 by omega, Nat.sub_sub]

private theorem recover {f : A → B} {g : B → A} [DecidableEq A]
    (h : g ∘ f = id) {xs ys : List A} (hx : Normal xs) (hy : Normal ys)
    (he : project f xs = project f ys) : xs = ys := by
  have := congrArg (project g) he
  rwa [project_project, project_project, h, project_id hx, project_id hy] at this

private theorem decodeL :
    (fun i : Option (Fin (n + 1)) ↦ i.elim (Fin.last (n + 1)) Fin.castSucc) ∘ encodeL = id := by
  funext x
  by_cases h : x.val ≤ n
  · simp [encodeL, h]
  · simp [encodeL, h, Fin.ext_iff]
    omega

private theorem decodeR :
    (fun i : Option (Fin (m + 1)) ↦ i.elim (0 : Fin (m + 2)) Fin.succ) ∘ encodeR = id := by
  funext x
  by_cases h : x.val = 0
  · simp [encodeR, h, Fin.ext_iff]
  · simp [encodeR, h, Fin.ext_iff]
    omega

private def side (i : Fin 2) : Bool := decide (i.val = 0)

private theorem traces (a : Arrow n s t) (b : Arrow m s t)
    (he : a.act (subinterval n 0 (by omega)) = b.act (subinterval 0 0 (by omega))) :
    trace true (project encodeL a.word) = trace false (project encodeR b.word) := by
  have e := congrArg Arrow.word he
  rw [Arrow.word_subinterval, Arrow.word_subinterval] at e
  have l : (fun i : Option (Fin (n + 1)) ↦ if i.isSome then true else !true) ∘ encodeL =
      side ∘ clip (n := n) n 0 := by
    funext x
    by_cases h : x.val ≤ n
    · simp [encodeL, side, clip, h, Nat.sub_eq_zero_of_le h]
    · simp [encodeL, side, clip, h, min_eq_right (show 1 ≤ x.val - n by omega)]
  have r : (fun i : Option (Fin (m + 1)) ↦ if i.isSome then false else !false) ∘ encodeR =
      side ∘ clip (n := m) 0 0 := by
    funext x
    by_cases h : x.val = 0
    · simp [encodeR, side, clip, h]
    · simp [encodeR, side, clip, h, min_eq_right (show 1 ≤ x.val by omega)]
  unfold trace
  rw [project_project, project_project, l, r, ← project_project, ← project_project]
  exact congrArg (project side) e

private theorem splice (h : n + m = N) (a : Arrow n s t) (b : Arrow m s t)
    (he : a.act (subinterval n 0 (by omega)) = b.act (subinterval 0 0 (by omega))) :
    ∃ w : List (Fin (N + 2)), Normal w ∧
      project (clip 0 n) w = a.word ∧ project (clip n m) w = b.word := by
  obtain ⟨z, ⟨hz, l, r⟩, _⟩ := (existsUnique_iff _ _ (normal_project _ _)
    (normal_project _ _)).mpr (traces a b he)
  let w := project (joinAt h) z
  have zw : project (splitAt n m h) w = z := by
    unfold w
    rw [project_project, split_join, project_id hz]
  have hw := views h w
  rw [zw] at hw
  exact ⟨w, normal_project _ _,
    recover decodeL (normal_project _ _) a.normal (hw.1.symm.trans l),
    recover decodeR (normal_project _ _) b.normal (hw.2.symm.trans r)⟩

private theorem unique (h : n + m = N) {w z : List (Fin (N + 2))}
    (hw : Normal w) (hz : Normal z) (hl : project (clip 0 n) w = project (clip 0 n) z)
    (hr : project (clip n m) w = project (clip n m) z) : w = z := by
  apply recover (join_split h) hw hz
  apply Splice.ext (normal_project _ _) (normal_project _ _)
  · rw [(views h w).1, (views h z).1, hl]
  · rw [(views h w).2, (views h z).2, hr]

private def Turns (s : Sign) : List (Fin (n + 2)) → Prop
  | [] => False
  | x :: xs => Alternates s x xs

private theorem see_step {f : A → Fin (n + 2)} {x y : A} {ys : List A}
    (e : f x ≠ f y) (h : Turns s (project f (x :: y :: ys))) :
    turn s (f x) (f y) ∧ Turns (flip s) (project f (y :: ys)) := by
  have head (z : Fin (n + 2)) (zs : List (Fin (n + 2))) :
      ∃ w, zs.destutter' (· ≠ ·) z = z :: w := by
    induction zs with
    | nil => exact ⟨[], rfl⟩
    | cons b bs ih =>
      rw [List.destutter']
      split
      · exact ⟨_, rfl⟩
      · exact ih
  obtain ⟨w, hw⟩ : ∃ w, project f (y :: ys) = f y :: w := head (f y) (ys.map f)
  rw [project_pair, ite_eq_right e, hw, Turns, Alternates] at h
  rw [hw]
  exact h

private theorem strict (h : n + m = N) {x : Fin (N + 2)} {xs : List (Fin (N + 2))}
    (hw : Normal (x :: xs))
    (hl : Turns (if x.val ≤ n then s else plus) (project (clip 0 n) (x :: xs)))
    (hr : Turns (if x.val ≤ n then minus else s) (project (clip n m) (x :: xs))) :
    Alternates s x xs := by
  induction xs generalizing s x with
  | nil => trivial
  | cons y ys ih =>
    have ne := ((normal_cons_iff _ _ _).mp hw).1
    rw [Alternates]
    by_cases hx : x.val ≤ n
    · rw [ite_eq_left hx] at hl hr
      obtain ⟨ht, ht'⟩ := see_step (by
        simp only [clip, ne_eq, Fin.ext_iff]
        omega) hl
      have step : turn s x y := by
        cases s <;> simp only [turn, Fin.lt_def, clip] at ht ⊢ <;> omega
      refine ⟨step, ih hw.tail ?_ ?_⟩ <;> by_cases hy : y.val ≤ n
      · rwa [ite_eq_left hy]
      · have p : s = minus := by
          cases s
          · rfl
          · change y < x at step
            omega
        rw [ite_eq_right hy]
        rw [p] at ht'
        exact ht'
      · have e : clip n m x = clip n m y := Fin.ext (by simp only [clip]; omega)
        rw [project_pair, ite_eq_left e] at hr
        rwa [ite_eq_left hy]
      · rw [ite_eq_right hy, show s = minus by
          cases s
          · rfl
          · change y < x at step
            omega]
        exact (see_step (by simp only [clip, ne_eq, Fin.ext_iff]; omega) hr).2
    · rw [ite_eq_right hx] at hl hr
      obtain ⟨ht, ht'⟩ := see_step (by
        simp only [clip, ne_eq, Fin.ext_iff]
        omega) hr
      have step : turn s x y := by
        cases s <;> simp only [turn, Fin.lt_def, clip] at ht ⊢ <;> omega
      refine ⟨step, ih hw.tail ?_ ?_⟩ <;> by_cases hy : y.val ≤ n
      · rw [ite_eq_left hy, show s = plus by
          cases s
          · change x < y at step
            omega
          · rfl]
        exact (see_step (by simp only [clip, ne_eq, Fin.ext_iff]; omega) hl).2
      · have e : clip 0 n x = clip 0 n y := Fin.ext (by simp only [clip]; omega)
        rw [project_pair, ite_eq_left e] at hl
        rwa [ite_eq_right hy]
      · have p : s = plus := by
          cases s
          · change x < y at step
            omega
          · rfl
        rw [ite_eq_left hy]
        rw [p] at ht'
        exact ht'
      · rwa [ite_eq_right hy]

private theorem endpoint (h : n + m = N) {x : Fin (N + 2)}
    (hl : clip 0 n x = level n s) (hr : clip n m x = level m s) :
    x = level N s := by
  cases s <;> simp only [Fin.ext_iff, clip, level, Fin.val_zero, Fin.val_last] at * <;> omega

private theorem start {f : A → Fin (n + 2)} {x : A} {xs : List A}
    {a : Arrow n s t} (he : project f (x :: xs) = a.word) : f x = level n t := by
  have e : (project f (x :: xs)).head? = some (f x) := by
    clear he
    induction xs with
    | nil => rfl
    | cons y ys ih =>
      change ((f y :: ys.map f).destutter' (· ≠ ·) (f x)).head? = _
      rw [List.destutter']
      split
      · rfl
      · exact ih
  rw [he] at e
  exact Option.some.inj e.symm

private theorem finish {f : A → Fin (n + 2)} {x : A} {xs : List A}
    {a : Arrow n s t} (he : project f (x :: xs) = a.word) :
    f ((x :: xs).getLast (by simp)) = level n s := by
  have e := project_last f x xs
  rw [he, List.getLast?_eq_some_getLast (show a.word ≠ [] from List.cons_ne_nil _ _)] at e
  exact (Option.some.inj e.symm).trans a.last

private theorem arrow (h : n + m = N) (a : Arrow n s t) (b : Arrow m s t)
    (he : a.act (subinterval n 0 (by omega)) = b.act (subinterval 0 0 (by omega))) :
    ∃ c : Arrow N s t, c.act (subinterval 0 n (by omega)) = a ∧
      c.act (subinterval n m (by omega)) = b := by
  obtain ⟨w, hw, l, r⟩ := splice h a b he
  cases w with
  | nil => contradiction
  | cons x xs =>
    have e := endpoint h (start l) (start r)
    subst x
    have st : Alternates t (level N t) xs := by
      apply strict h hw
      · rw [l, show (if (level N t).val ≤ n then t else plus) = t by
          cases t <;> simp [level]]
        exact a.strict
      · rw [r, show (if (level N t).val ≤ n then minus else t) = t by
          cases t <;> simp [level]
          omega]
        exact b.strict
    refine ⟨⟨xs, st, endpoint h (finish l) (finish r)⟩, ?_, ?_⟩ <;>
      apply Arrow.word_injective <;> rw [Arrow.word_subinterval]
    · exact l
    · exact r

private theorem ext (h : n + m = N) {c d : Arrow N s t}
    (hl : c.act (subinterval 0 n (by omega)) = d.act (subinterval 0 n (by omega)))
    (hr : c.act (subinterval n m (by omega)) = d.act (subinterval n m (by omega))) :
    c = d := by
  have l := congrArg Arrow.word hl
  have r := congrArg Arrow.word hr
  simp only [Arrow.word_subinterval] at l r
  exact Arrow.word_injective (unique h c.normal d.normal l r)

end Join

variable {n m N : ℕ} {x y : Adj.{u}}

/-- The two overlapping subintervals detect equality even in degree zero. -/
theorem hom_ext_subinterval (h : n + m = N) {c d : (x ⟶[SSet] y) _⦋N⦌}
    (l : (x ⟶[SSet] y).map (subinterval 0 n (by omega)).op c =
      (x ⟶[SSet] y).map (subinterval 0 n (by omega)).op d)
    (r : (x ⟶[SSet] y).map (subinterval n m (by omega)).op c =
      (x ⟶[SSet] y).map (subinterval n m (by omega)).op d) : c = d :=
  (arrows x y N).injective (Join.ext h (congrArg (arrows x y n) l) (congrArg (arrows x y m) r))

/-- Recall 3.2.1 for Adj, allowing any two degrees and a common vertex. -/
theorem hom_splice (h : n + m = N) (a : (x ⟶[SSet] y) _⦋n⦌) (b : (x ⟶[SSet] y) _⦋m⦌)
    (e : (x ⟶[SSet] y).map (subinterval n 0 (by omega)).op a =
      (x ⟶[SSet] y).map (subinterval 0 0 (by omega)).op b) :
    ∃! c : (x ⟶[SSet] y) _⦋N⦌, (x ⟶[SSet] y).map (subinterval 0 n (by omega)).op c = a ∧
      (x ⟶[SSet] y).map (subinterval n m (by omega)).op c = b := by
  obtain ⟨c, l, r⟩ := Join.arrow h (arrows x y n a) (arrows x y m b) (congrArg (arrows x y 0) e)
  have hl := (arrows x y n).injective
    (a₁ := (x ⟶[SSet] y).map (subinterval 0 n (by omega)).op ((arrows x y N).symm c))
    (a₂ := a) l
  have hr := (arrows x y m).injective
    (a₁ := (x ⟶[SSet] y).map (subinterval n m (by omega)).op ((arrows x y N).symm c))
    (a₂ := b) r
  exact ⟨_, ⟨hl, hr⟩, fun _ hd ↦ hom_ext_subinterval h (hd.1.trans hl.symm) (hd.2.trans hr.symm)⟩

private theorem first_edge (n : ℕ) :
    subinterval 0 1 (show 0 + 1 ≤ n + 1 by omega) = mkOfSucc 0 := by
  ext i
  fin_cases i <;> rfl

private theorem tail_face (n : ℕ) :
    subinterval 1 n (show 1 + n ≤ n + 1 by omega) = δ 0 := by
  ext i
  change i.succ.val = ((0 : Fin (n + 2)).succAbove i).val
  simp

theorem hom_prepend {n : ℕ} (a : (x ⟶[SSet] y) _⦋1⦌) (b : (x ⟶[SSet] y) _⦋n⦌)
    (e : (x ⟶[SSet] y).δ 0 a = (x ⟶[SSet] y).map (SimplexCategory.const _ _ 0).op b) :
    ∃! c : (x ⟶[SSet] y) _⦋n + 1⦌,
      (x ⟶[SSet] y).map (mkOfSucc 0).op c = a ∧ (x ⟶[SSet] y).δ 0 c = b := by
  have e' : (x ⟶[SSet] y).map (subinterval 1 0 (by omega)).op a =
      (x ⟶[SSet] y).map (subinterval 0 0 (by omega)).op b := by
    rw [show subinterval 1 0 (by omega : 1 + 0 ≤ 1) = δ 0 by decide,
      show subinterval 0 0 (by omega : 0 + 0 ≤ n) = SimplexCategory.const _ _ 0 by
        ext i
        fin_cases i
        rfl]
    exact e
  have he := hom_splice (Nat.add_comm 1 n) a b e'
  simp only [first_edge, tail_face] at he
  exact he

/-- The strict Segal structure of every actual hom of Adj. -/
noncomputable def homStrictSegal (x y : Adj.{u}) : (x ⟶[SSet] y).StrictSegal :=
  SSet.StrictSegal.ofCore fun n ↦ {
    concat := fun a b e ↦ (hom_prepend a b e).exists.choose
    map_mkOfSucc_zero_concat := fun a b e ↦ (hom_prepend a b e).exists.choose_spec.1
    δ₀_concat := fun a b e ↦ (hom_prepend a b e).exists.choose_spec.2
    injective := by
      intro c d hl hr
      apply hom_ext_subinterval (Nat.add_comm 1 n)
      · rwa [first_edge]
      · rw [tail_face]
        exact hr
  }

/-- Proposition 3.2.2. Every hom in the walking adjunction is the nerve
of its homotopy category. -/
noncomputable def homNerveIso (x y : Adj.{u}) :
    (x ⟶[SSet] y) ≅ nerve (x ⟶[SSet] y).HomotopyCategory :=
  (Quasicategories.StrictSegalNerve.exists_iso (homStrictSegal x y)).choose

theorem homNerveIso_truncation (x y : Adj.{u}) :
    (SSet.truncation 2).map (homNerveIso x y).hom =
      SSet.Truncated.HomotopyCategory.homToNerveMk (𝟭 (x ⟶[SSet] y).HomotopyCategory) :=
  (Quasicategories.StrictSegalNerve.exists_iso (homStrictSegal x y)).choose_spec.1

theorem homNerveIso_vertex (a : (x ⟶[SSet] y) _⦋0⦌) :
    (homNerveIso x y).hom.app _ a =
      nerveEquiv.symm (SSet.HomotopyCategory.mk a) :=
  (Quasicategories.StrictSegalNerve.exists_iso (homStrictSegal x y)).choose_spec.2.1 a

theorem homNerveIso_edge {a b : (x ⟶[SSet] y) _⦋0⦌} (e : (x ⟶[SSet] y).Edge a b) :
    (homNerveIso x y).hom.app _ e.edge =
      ComposableArrows.mk₁ (SSet.HomotopyCategory.homMk e) :=
  (Quasicategories.StrictSegalNerve.exists_iso (homStrictSegal x y)).choose_spec.2.2 e

end LeanFormalizations.WalkingAdjunction
