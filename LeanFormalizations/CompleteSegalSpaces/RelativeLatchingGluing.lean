module

public import LeanFormalizations.CompleteSegalSpaces.RelativeLatchingDomain

/-!
# Gluing on relative latching domains

A map from a relative latching stage is determined on the image of the
source and the degeneracies already attached. For a monomorphism, maps
on those pieces glue precisely when they satisfy source naturality and
the double-degeneracy equations. This supplies the source map in the
inductive construction of Riehl–Verity, *Elements of ∞-Category Theory*,
C.5.4(ii) and C.5.5–6, for the comparison in E.2.2.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped Simplicial

universe u

namespace LeanFormalizations.CompleteSegalSpaces.relativeLatchingStage

variable {A B : SimplicialObject SSet.{u}} (f : A ⟶ B) {T : SSet.{u}}

/-- The given map with codomain restricted to a latching stage. -/
def fromSource (n k : ℕ) :
    A.obj (op ⦋n⦌) ⟶ (relativeLatchingStage f n k : SSet) :=
  SSet.Subcomplex.lift (f.app (op ⦋n⦌)) (by
    cases n with
    | zero => exact le_rfl
    | succ n => exact le_sup_left)

@[reassoc (attr := simp)]
theorem fromSource_ι (n k : ℕ) :
    fromSource f n k ≫ (relativeLatchingStage f n k).ι = f.app (op ⦋n⦌) := rfl

/-- A degeneracy with codomain restricted to any stage containing its image. -/
def fromDegeneracy {n k : ℕ} (i : Fin (n + 1)) (hi : i.val < k) :
    B.obj (op ⦋n⦌) ⟶ (relativeLatchingStage f (n + 1) k : SSet) :=
  SSet.Subcomplex.lift (B.σ i) (le_sup_of_le_right (le_iSup₂_of_le i hi le_rfl))

@[reassoc (attr := simp)]
theorem fromDegeneracy_ι {n k : ℕ} (i : Fin (n + 1)) (hi : i.val < k) :
    fromDegeneracy f i hi ≫ (relativeLatchingStage f (n + 1) k).ι = B.σ i := rfl

/-- At the initial stage the map from a monic source is an isomorphism. -/
theorem isIso_fromSource_zero (n : ℕ) [Mono (f.app (op ⦋n⦌))] :
    IsIso (fromSource f n 0) := by
  suffices ∀ (S : (B.obj (op ⦋n⦌)).Subcomplex) (h : SSet.Subcomplex.range (f.app (op ⦋n⦌)) = S),
      IsIso (SSet.Subcomplex.lift (f.app (op ⦋n⦌)) h.le) from
    this _ (relativeLatchingStage_zero f n).symm
  rintro S rfl
  exact inferInstanceAs (IsIso (SSet.Subcomplex.toRange (f.app (op ⦋n⦌))))

/-- At stage zero the source map extends uniquely, including in degree zero. -/
theorem existsUnique_zero (n : ℕ) [Mono (f.app (op ⦋n⦌))] (u : A.obj (op ⦋n⦌) ⟶ T) :
    ∃! l : (relativeLatchingStage f n 0 : SSet) ⟶ T, fromSource f n 0 ≫ l = u := by
  let : IsIso (fromSource f n 0) := isIso_fromSource_zero f n
  exact ⟨inv (fromSource f n 0) ≫ u, by simp, fun l hl ↦ by rw [← hl, IsIso.inv_hom_id_assoc]⟩

/-- In degree zero every stage is the source image. Agreement after
the map to this image detects equality even for a nonmonic source. -/
theorem hom_ext_zero {k : ℕ} {g h : (relativeLatchingStage f 0 k : SSet) ⟶ T}
    (hu : fromSource f 0 k ≫ g = fromSource f 0 k ≫ h) : g = h := by
  let : Epi (fromSource f 0 k) :=
    inferInstanceAs (Epi (SSet.Subcomplex.toRange (f.app (op ⦋0⦌))))
  exact (cancel_epi _).1 hu

/-- Agreement on the source and on each attached degeneracy suffices
for equality of maps out of a stage. -/
theorem hom_ext {n k : ℕ} {g h : (relativeLatchingStage f (n + 1) k : SSet) ⟶ T}
    (hu : fromSource f (n + 1) k ≫ g = fromSource f (n + 1) k ≫ h)
    (hv : ∀ (i : Fin (n + 1)) (hi : i.val < k),
      fromDegeneracy f i hi ≫ g = fromDegeneracy f i hi ≫ h) : g = h := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  rintro ⟨x, hx⟩
  rw [relativeLatchingStage] at hx
  rcases hx with ⟨y, rfl⟩ | hx
  · exact congrArg (fun p ↦ p.app d y) hu
  · simp only [Subfunctor.iSup_obj, Set.mem_iUnion] at hx
    obtain ⟨i, hi, y, rfl⟩ := hx
    exact congrArg (fun p ↦ p.app d y) (hv i hi)

/-- The two ways to specify a double degeneracy must coincide. The
family only needs entries for the degeneracies already present. -/
def Compatible {k : ℕ} : {n : ℕ} →
    ((i : Fin (n + 1)) → i.val < k → (B.obj (op ⦋n⦌) ⟶ T)) → Prop
  | 0, _ => True
  | n + 1, v => ∀ (j r : Fin (n + 1)) (h : j ≤ r) (hr : r.succ.val < k),
      B.σ r ≫ v j.castSucc (Nat.lt_trans (Nat.lt_succ_of_le h) hr) =
        B.σ j ≫ v r.succ hr

variable {n k : ℕ}

private theorem source_relation (i : Fin (n + 1)) (hi : i.val < k) :
    A.σ i ≫ fromSource f (n + 1) k =
      f.app (op ⦋n⦌) ≫ fromDegeneracy f i hi := by
  apply (cancel_mono (relativeLatchingStage f (n + 1) k).ι).1
  simp only [Category.assoc, fromSource_ι, fromDegeneracy_ι, SimplicialObject.σ_naturality]

private theorem degeneracy_relation (j r : Fin (n + 1)) (h : j ≤ r) (hr : r.succ.val < k) :
    B.σ r ≫ fromDegeneracy f j.castSucc (Nat.lt_trans (Nat.lt_succ_of_le h) hr) =
      B.σ j ≫ fromDegeneracy f r.succ hr := by
  apply (cancel_mono (relativeLatchingStage f (n + 2) k).ι).1
  simp only [Category.assoc, fromDegeneracy_ι, B.σ_comp_σ h]

private theorem agree (i : Fin (n + 1))
    (v : (j : Fin (n + 1)) → j.val < i.val + 1 → (B.obj (op ⦋n⦌) ⟶ T))
    (hv : Compatible v)
    (g : (relativeLatchingStage f (n + 1) i.val : SSet) ⟶ T)
    (hsrc : A.σ i ≫ fromSource f (n + 1) i.val ≫ g =
      f.app (op ⦋n⦌) ≫ v i (Nat.lt_succ_self _))
    (hg : ∀ (j : Fin (n + 1)) (hj : j.val < i.val),
      fromDegeneracy f j hj ≫ g = v j (Nat.lt_succ_of_lt hj)) :
    restrictσ f i ≫ g = (relativeLatchingStage f n i.val).ι ≫ v i (Nat.lt_succ_self _) := by
  have eq : fromSource f n i.val ≫ restrictσ f i = A.σ i ≫ fromSource f (n + 1) i.val := by
    apply (cancel_mono (relativeLatchingStage f (n + 1) i.val).ι).1
    simp only [Category.assoc, restrictσ_ι, fromSource_ι, fromSource_ι_assoc,
      SimplicialObject.σ_naturality]
  have hs : fromSource f n i.val ≫ restrictσ f i ≫ g =
      fromSource f n i.val ≫ (relativeLatchingStage f n i.val).ι ≫ v i (Nat.lt_succ_self _) := by
    rw [reassoc_of% eq, hsrc, fromSource_ι_assoc]
  cases n with
  | zero => exact hom_ext_zero f hs
  | succ n =>
    apply hom_ext f hs
    intro j hj
    cases i using Fin.cases with
    | zero => simp at hj
    | succ r =>
      have h : j ≤ r := Nat.le_of_lt_succ hj
      have e : fromDegeneracy f j hj ≫ restrictσ f r.succ =
          B.σ r ≫ fromDegeneracy f j.castSucc hj := by
        apply (cancel_mono (relativeLatchingStage f (n + 2) r.succ.val).ι).1
        simp only [Category.assoc, restrictσ_ι, fromDegeneracy_ι, fromDegeneracy_ι_assoc,
          B.σ_comp_σ h]
      rw [reassoc_of% e, hg, fromDegeneracy_ι_assoc]
      exact hv j r h (Nat.lt_succ_self _)

private theorem exists_gluing [Mono (f.app (op ⦋n + 1⦌))]
    (hk : k ≤ n + 1) (u : A.obj (op ⦋n + 1⦌) ⟶ T)
    (v : (i : Fin (n + 1)) → i.val < k → (B.obj (op ⦋n⦌) ⟶ T))
    (hu : ∀ (i : Fin (n + 1)) (hi : i.val < k),
      A.σ i ≫ u = f.app (op ⦋n⦌) ≫ v i hi)
    (hv : Compatible v) :
    ∃ l : (relativeLatchingStage f (n + 1) k : SSet) ⟶ T,
      fromSource f (n + 1) k ≫ l = u ∧
        ∀ (i : Fin (n + 1)) (hi : i.val < k), fromDegeneracy f i hi ≫ l = v i hi := by
  induction k with
  | zero =>
    obtain ⟨g, hg, _⟩ := existsUnique_zero f _ u
    exact ⟨g, hg, fun i hi ↦ (Nat.not_lt_zero _ hi).elim⟩
  | succ k ih =>
    let i : Fin (n + 1) := ⟨k, hk⟩
    have hrest : Compatible (k := k) (fun j hj ↦ v j (Nat.lt_succ_of_lt hj)) := by
      cases n with
      | zero => trivial
      | succ n => exact fun j r h hr ↦ hv j r h (Nat.lt_succ_of_lt hr)
    obtain ⟨g, hgu, hgv⟩ := ih (Nat.le_of_succ_le hk)
      (fun j hj ↦ v j (Nat.lt_succ_of_lt hj))
      (fun j hj ↦ hu j (Nat.lt_succ_of_lt hj)) hrest
    have e := agree f i v hv g (by rw [hgu]; exact hu _ _) hgv
    obtain ⟨l, hl, ha⟩ := (isPushout f i).exists_desc g _ e
    refine ⟨l, ?_, ?_⟩
    · have eq : fromSource f (n + 1) k ≫ step f i = fromSource f (n + 1) (k + 1) := rfl
      rw [← eq, Category.assoc, hl, hgu]
    · intro j hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | h
      · have eq : fromDegeneracy f j h ≫ step f i = fromDegeneracy f j hj := rfl
        rw [← eq, Category.assoc, hl, hgv]
      · have hji : j = i := Fin.ext h
        subst j
        exact ha

/-- A source map and maps on just the first `k` degeneracies glue
uniquely exactly under the source and double-degeneracy equations. -/
theorem existsUnique_iff [Mono (f.app (op ⦋n + 1⦌))]
    (hk : k ≤ n + 1) (u : A.obj (op ⦋n + 1⦌) ⟶ T)
    (v : (i : Fin (n + 1)) → i.val < k → (B.obj (op ⦋n⦌) ⟶ T)) :
    (∃! l : (relativeLatchingStage f (n + 1) k : SSet) ⟶ T,
      fromSource f (n + 1) k ≫ l = u ∧
        ∀ (i : Fin (n + 1)) (hi : i.val < k), fromDegeneracy f i hi ≫ l = v i hi) ↔
      (∀ (i : Fin (n + 1)) (hi : i.val < k), A.σ i ≫ u = f.app (op ⦋n⦌) ≫ v i hi) ∧
        Compatible v := by
  constructor
  · rintro ⟨l, ⟨hl, hdeg⟩, _⟩
    constructor
    · intro i hi
      rw [← hl, ← hdeg i hi, reassoc_of% source_relation f i hi]
    · cases n with
      | zero => trivial
      | succ n =>
        intro j r h hr
        rw [← hdeg, ← hdeg r.succ hr, reassoc_of% degeneracy_relation f j r h hr]
  · rintro ⟨hu, hv⟩
    obtain ⟨l, hl, hd⟩ := exists_gluing f hk u v hu hv
    refine ⟨l, ⟨hl, hd⟩, ?_⟩
    rintro g ⟨hg, he⟩
    exact hom_ext f (hg.trans hl.symm) (fun i hi ↦ (he i hi).trans (hd i hi).symm)

/-- A lower-degree lift supplies the map from the full relative latching
domain in the next degree. Only its source equation in the last lower
degree and naturality at lower degeneracies are used. -/
theorem existsUnique_of_lower {Z : SimplicialObject SSet.{u}} [Mono (f.app (op ⦋n + 1⦌))]
    (a : A ⟶ Z)
    (l : (m : ℕ) → m < n + 1 → (B.obj (op ⦋m⦌) ⟶ Z.obj (op ⦋m⦌)))
    (ha : f.app (op ⦋n⦌) ≫ l n (Nat.lt_succ_self n) = a.app (op ⦋n⦌))
    (hl : ∀ (m : ℕ) (hm : m + 1 < n + 1) (i : Fin (m + 1)),
      B.σ i ≫ l (m + 1) hm = l m (Nat.lt_of_succ_lt hm) ≫ Z.σ i) :
    ∃! g : (relativeLatchingDomain f (n + 1) : SSet) ⟶ Z.obj (op ⦋n + 1⦌),
      fromSource f (n + 1) (n + 1) ≫ g = a.app (op ⦋n + 1⦌) ∧
        ∀ i : Fin (n + 1),
          fromDegeneracy f i i.isLt ≫ g = l n (Nat.lt_succ_self n) ≫ Z.σ i := by
  let v (i : Fin (n + 1)) (_ : i.val < n + 1) := l n (Nat.lt_succ_self n) ≫ Z.σ i
  have hv : Compatible v := by
    cases n with
    | zero => trivial
    | succ n =>
      intro j r h _
      dsimp only [v]
      rw [← Category.assoc, hl, ← Category.assoc (B.σ j), hl,
        Category.assoc, Category.assoc, Z.σ_comp_σ h]
  have hu (i : Fin (n + 1)) (hi : i.val < n + 1) :
      A.σ i ≫ a.app (op ⦋n + 1⦌) = f.app (op ⦋n⦌) ≫ v i hi := by
    rw [SimplicialObject.σ_naturality, ← ha, Category.assoc]
  obtain ⟨g, ⟨hg, hd⟩, uniq⟩ := (existsUnique_iff f le_rfl _ v).2 ⟨hu, hv⟩
  refine ⟨g, ⟨hg, fun i ↦ hd i i.isLt⟩, ?_⟩
  rintro g' ⟨hg', hd'⟩
  exact uniq g' ⟨hg', fun i _ ↦ hd' i⟩

-- Relative to vertex zero of the interval, these prescriptions agree
-- on the source. On the doubly degenerate vertex one, the first
-- prescription returns zero and the second returns one.
example :
    let A := verticallyDiscrete.obj (Δ[0] : SSet.{0})
    let B := verticallyDiscrete.obj (Δ[1] : SSet.{0})
    let z := SSet.stdSimplex.obj₀Equiv.{0}.symm (0 : Fin 2)
    let f := verticallyDiscrete.map (SSet.const (X := Δ[0]) z)
    let T := B.obj (op ⦋0⦌)
    let u : A.obj (op ⦋2⦌) ⟶ T := SSet.const (Y := T) z
    let v (i : Fin 2) : B.obj (op ⦋1⦌) ⟶ T :=
      if i = 0 then SSet.const (Y := T) z else B.δ 0
    (∀ i, A.σ i ≫ u = f.app (op ⦋1⦌) ≫ v i) ∧
      ¬ ∃ g : (relativeLatchingDomain f 2 : SSet) ⟶ T,
        ∀ i : Fin 2, fromDegeneracy f i i.isLt ≫ g = v i := by
  intro A B z f T u v
  constructor
  · intro i
    fin_cases i <;> rfl
  · rintro ⟨g, hg⟩
    have h : B.σ (0 : Fin 1) ≫ v 0 = B.σ (0 : Fin 1) ≫ v 1 := by
      rw [← hg 0, ← hg 1]
      exact (reassoc_of% degeneracy_relation f (0 : Fin 1) 0 le_rfl (k := 2) (by decide)) g
    let w := SSet.stdSimplex.obj₀Equiv.{0}.symm (1 : Fin 2)
    have he : z = w := congrArg (fun p ↦ p.app (op ⦋0⦌) w) h
    exact (by decide : (0 : Fin 2) ≠ 1) (SSet.stdSimplex.obj₀Equiv.symm.injective he)

end LeanFormalizations.CompleteSegalSpaces.relativeLatchingStage
