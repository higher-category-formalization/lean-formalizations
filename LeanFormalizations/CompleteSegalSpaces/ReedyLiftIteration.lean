module

public import LeanFormalizations.CompleteSegalSpaces.ReedyDegreeSquare

/-!
# Iterating relative Reedy lifts

A diagonal on lower degrees extends by the lift of the relative
latching-to-matching square. Naturality in the new degree follows from the
boundary and elementary degeneracy equations. The resulting compatible
family of diagonals gives a lift of the original square of simplicial spaces.

See Riehl–Verity, *Elements of ∞-Category Theory*, C.5.4(ii) and C.5.5–6,
for the inductive construction used toward E.2.2.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped Simplicial

universe u

namespace LeanFormalizations.CompleteSegalSpaces

variable {A B Z W : SimplicialObject SSet.{u}} {a : A ⟶ Z} {f : A ⟶ B}
  {p : Z ⟶ W} {b : B ⟶ W} {n : ℕ}

/-- A diagonal for a square of simplicial spaces in all degrees strictly
below `n`, natural for every operator between these degrees. -/
structure LowerDegreeLift (sq : CommSq a f p b) (n : ℕ) extends LowerDegreeMap B Z n where
  /-- The source triangle below the cutoff. -/
  source (k : SimplexCategory) (hk : k.len < n) : f.app (op k) ≫ app k hk = a.app (op k)
  /-- The target triangle below the cutoff. -/
  target (k : SimplexCategory) (hk : k.len < n) : app k hk ≫ p.app (op k) = b.app (op k)

namespace LowerDegreeLift

section Extension

variable {sq : CommSq a f p b} (l : LowerDegreeLift sq n)
  [Mono (f.app (op ⦋n⦌))]
  [HasLiftingProperty (relativeLatchingDomain f n).ι (relativeMatchingMap p n)]

private theorem eq_cutoff {k : SimplexCategory} (hk : k.len < n + 1) (h : ¬ k.len < n) :
    k = ⦋n⦌ :=
  SimplexCategory.ext (Nat.le_antisymm (Nat.le_of_lt_succ hk) (Nat.le_of_not_lt h))

private noncomputable def nextApp (k : SimplexCategory) (hk : k.len < n + 1) :
    B.obj (op k) ⟶ Z.obj (op k) :=
  if h : k.len < n then l.app k h else by
    obtain rfl := eq_cutoff hk h
    exact l.toLowerDegreeMap.degreeLift sq l.source l.target

private theorem nextApp_of_lt {k : SimplexCategory} (hk : k.len < n + 1) (h : k.len < n) :
    l.nextApp k hk = l.app k h := by
  rw [nextApp, dite_eq_left h]

private theorem nextApp_self :
    l.nextApp ⦋n⦌ (Nat.lt_succ_self n) = l.toLowerDegreeMap.degreeLift sq l.source l.target := by
  rw [nextApp, dite_eq_right (Nat.lt_irrefl n)]

-- The incoming equation covers all maps with lower domain, including
-- those whose codomain also lies below the cutoff.
private theorem nextApp_lower {k j : SimplexCategory} (hk : k.len < n)
    (hj : j.len < n + 1) (θ : k ⟶ j) :
    B.map θ.op ≫ l.app k hk = l.nextApp j hj ≫ Z.map θ.op := by
  by_cases h : j.len < n
  · rw [nextApp_of_lt _ _ h]
    exact l.naturality hk h θ
  · obtain rfl := eq_cutoff hj h
    rw [nextApp_self]
    exact (l.toLowerDegreeMap.degreeLift_boundary sq l.source l.target hk θ).symm

private theorem nextApp_naturality {k j : SimplexCategory} (hk : k.len < n + 1)
    (hj : j.len < n + 1) (θ : k ⟶ j) :
    B.map θ.op ≫ l.nextApp k hk = l.nextApp j hj ≫ Z.map θ.op := by
  by_cases h : k.len < n
  · rw [nextApp_of_lt _ _ h]
    exact l.nextApp_lower h hj θ
  obtain rfl := eq_cutoff hk h
  by_cases hm : Mono θ
  · have hle : n ≤ j.len := SimplexCategory.len_le_of_mono θ
    obtain rfl := eq_cutoff hj (Nat.not_lt_of_le hle)
    rw [SimplexCategory.eq_id_of_mono θ, op_id, B.map_id, Z.map_id, Category.id_comp,
      Category.comp_id]
  -- Both maps to lower ordinals and nonidentity endomorphisms factor
  -- through an elementary degeneracy, followed by a map with lower domain.
  rw [SimplexCategory.mono_iff_injective] at hm
  cases n with
  | zero => exact (hm (fun (u v : Fin 1) _ ↦ Subsingleton.elim u v)).elim
  | succ n =>
    obtain ⟨i, ψ, rfl⟩ := SimplexCategory.eq_σ_comp_of_not_injective θ hm
    rw [nextApp_self, op_comp, Functor.map_comp, Functor.map_comp, Category.assoc]
    change B.map ψ.op ≫ B.σ i ≫ _ = _ ≫ Z.map ψ.op ≫ Z.σ i
    rw [LowerDegreeMap.degreeLift_degeneracy, ← Category.assoc,
      l.nextApp_lower (Nat.lt_succ_self n) hj ψ, Category.assoc]

/-- Extend a partial diagonal by the chosen lift of the actual degree-`n`
square. All old components are retained. -/
@[no_expose] noncomputable def extend : LowerDegreeLift sq (n + 1) where
  app := l.nextApp
  naturality := l.nextApp_naturality
  source k hk := by
    by_cases h : k.len < n
    · rw [nextApp_of_lt _ _ h]
      exact l.source k h
    · obtain rfl := eq_cutoff hk h
      rw [nextApp_self, LowerDegreeMap.degreeLift_source]
  target k hk := by
    by_cases h : k.len < n
    · rw [nextApp_of_lt _ _ h]
      exact l.target k h
    · obtain rfl := eq_cutoff hk h
      rw [nextApp_self, LowerDegreeMap.degreeLift_target]

/-- Restriction to a lower degree recovers the original component. -/
theorem extend_app_of_lt {k : SimplexCategory} (hk : k.len < n) :
    l.extend.app k (Nat.lt_succ_of_lt hk) = l.app k hk :=
  l.nextApp_of_lt _ hk

/-- The new component is the chosen diagonal in the relative Reedy square. -/
theorem extend_app_self :
    l.extend.app ⦋n⦌ (Nat.lt_succ_self n) = l.toLowerDegreeMap.degreeLift sq l.source l.target :=
  l.nextApp_self

end Extension

variable (sq : CommSq a f p b) (hf : ∀ n : ℕ, Mono (f.app (op ⦋n⦌)))
  (hl : ∀ n : ℕ, HasLiftingProperty (relativeLatchingDomain f n).ι (relativeMatchingMap p n))

/-- The compatible family of partial diagonals, starting at the empty
truncation and choosing a lift of the relative square in each degree. -/
noncomputable def iterate : (n : ℕ) → LowerDegreeLift sq n
  | 0 =>
    { app := fun _ hk ↦ (Nat.not_lt_zero _ hk).elim
      naturality := fun hk _ _ ↦ (Nat.not_lt_zero _ hk).elim
      source := fun _ hk ↦ (Nat.not_lt_zero _ hk).elim
      target := fun _ hk ↦ (Nat.not_lt_zero _ hk).elim }
  | n + 1 =>
    let := hf n
    let := hl n
    (iterate n).extend

/-- Every stage above an object has the same component there as the
first stage containing it. -/
theorem iterate_app (k : SimplexCategory) (hk : k.len < n) :
    (iterate sq hf hl n).app k hk =
      (iterate sq hf hl (k.len + 1)).app k (Nat.lt_succ_self k.len) := by
  induction n, hk using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    let := hf n
    let := hl n
    rw [iterate]
    exact ((iterate sq hf hl n).extend_app_of_lt hn).trans ih

end LowerDegreeLift

open LowerDegreeLift

variable (sq : CommSq a f p b) (hf : ∀ n : ℕ, Mono (f.app (op ⦋n⦌)))
  (hl : ∀ n : ℕ, HasLiftingProperty (relativeLatchingDomain f n).ι (relativeMatchingMap p n))

/-- The diagonal of the original square of simplicial spaces. Compute
its components at their first stage and naturality at a common stage. -/
noncomputable def reedyLift : B ⟶ Z where
  app d := (iterate sq hf hl (d.unop.len + 1)).app d.unop (Nat.lt_succ_self _)
  naturality d e α := by
    let n := max d.unop.len e.unop.len + 1
    have hd : d.unop.len < n := Nat.lt_succ_of_le (le_max_left _ _)
    have he : e.unop.len < n := Nat.lt_succ_of_le (le_max_right _ _)
    have h := (iterate sq hf hl n).naturality he hd α.unop
    rw [iterate_app sq hf hl _ he, iterate_app sq hf hl _ hd] at h
    exact h

/-- The source triangle of the resulting simplicial diagonal. -/
theorem reedyLift_source : f ≫ reedyLift sq hf hl = a := by
  apply NatTrans.ext
  funext d
  exact (iterate sq hf hl (d.unop.len + 1)).source d.unop (Nat.lt_succ_self _)

/-- The target triangle of the resulting simplicial diagonal. -/
theorem reedyLift_target : reedyLift sq hf hl ≫ p = b := by
  apply NatTrans.ext
  funext d
  exact (iterate sq hf hl (d.unop.len + 1)).target d.unop (Nat.lt_succ_self _)

include hf hl in
/-- Lifts against the relative matching maps in every degree assemble
to give lifts of simplicial spaces when the left map is componentwise mono. -/
theorem hasLiftingProperty_of_relativeLatching_relativeMatching : HasLiftingProperty f p := by
  constructor
  intro a b sq
  exact CommSq.HasLift.mk'
    ⟨reedyLift sq hf hl, reedyLift_source sq hf hl, reedyLift_target sq hf hl⟩

/-- A componentwise categorical anodyne map lifts against any map whose
relative matching maps are categorical fibrations. -/
theorem hasLiftingProperty_of_categoricalAnodyneExtensions_relativeMatching
    (hi : ∀ n : ℕ, SSet.categoricalAnodyneExtensions (f.app (op ⦋n⦌)))
    (hp : ∀ n : ℕ, SSet.categoricalFibrations (relativeMatchingMap p n)) :
    HasLiftingProperty f p :=
  hasLiftingProperty_of_relativeLatching_relativeMatching (fun n ↦ (hi n).1)
    (fun n ↦ hasLiftingProperty_relativeLatchingDomain_relativeMatchingMap hi (hp n))

-- Collapsing the first edge of the triangle sends 012 to 001. After
-- the nonidentity endomorphism 022 the resulting simplex is 011.
example :
    let B := verticallyDiscrete.obj (Δ[2] : SSet.{0})
    let Z := verticallyDiscrete.obj (Δ[1] : SSet.{0})
    let f : B ⟶ B := 𝟙 B
    let a : B ⟶ Z := verticallyDiscrete.map (SSet.stdSimplex.σ (0 : Fin 2))
    let p : Z ⟶ B := verticallyDiscrete.map (SSet.stdSimplex.δ (1 : Fin 3))
    let θ := SimplexCategory.σ (1 : Fin 2) ≫ SimplexCategory.δ (1 : Fin 3)
    let x := SSet.stdSimplex.objEquiv.{0}.symm (𝟙 ⦋2⦌)
    ∃ t : B ⟶ Z, f ≫ t = a ∧ t ≫ p = a ≫ p ∧ θ ≠ 𝟙 ⦋2⦌ ∧
      B.map θ.op ≫ t.app (op ⦋2⦌) = t.app (op ⦋2⦌) ≫ Z.map θ.op ∧
      let y : (Δ[1] : SSet.{0}) _⦋2⦌ := (t.app (op ⦋2⦌)).app (op ⦋0⦌) x
      let z : (Δ[1] : SSet.{0}) _⦋2⦌ := (Z.map θ.op).app (op ⦋0⦌) y
      y 0 = 0 ∧ y 1 = 0 ∧ y 2 = 1 ∧ z 0 = 0 ∧ z 1 = 1 ∧ z 2 = 1 := by
  intro B Z f a p θ x
  have sq : CommSq a f p (a ≫ p) := ⟨(Category.id_comp _).symm⟩
  have hf (n : ℕ) : Mono (f.app (op ⦋n⦌)) := inferInstanceAs (Mono (𝟙 (B.obj (op ⦋n⦌))))
  have hl (n : ℕ) :
      HasLiftingProperty (relativeLatchingDomain f n).ι (relativeMatchingMap p n) := by
    let : IsSplitEpi (relativeLatchingDomain f n).ι :=
      IsSplitEpi.mk' ⟨relativeLatchingStage.fromSource f n n,
        relativeLatchingStage.fromSource_ι f n n⟩
    let : IsIso (relativeLatchingDomain f n).ι := isIso_of_mono_of_isSplitEpi _
    infer_instance
  let t := reedyLift sq hf hl
  refine ⟨t, reedyLift_source sq hf hl, reedyLift_target sq hf hl, ?_, t.naturality θ.op, ?_⟩
  · intro h
    exact (show (2 : Fin 3) ≠ 1 by decide) (congrArg (fun g : ⦋2⦌ ⟶ ⦋2⦌ ↦ g.toOrderHom 1) h)
  · have ht : t = a := (Category.id_comp t).symm.trans (reedyLift_source sq hf hl)
    rw [ht]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

end LeanFormalizations.CompleteSegalSpaces
