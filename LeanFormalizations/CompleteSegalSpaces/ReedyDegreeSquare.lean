module

public import LeanFormalizations.CompleteSegalSpaces.BoundaryMatchingLower
public import LeanFormalizations.CompleteSegalSpaces.RelativeLatchingGluing

/-!
# One step in a Reedy lifting problem

Given a lower-degree lift in a square of simplicial spaces, glue the source
and the prescribed degeneracies on the relative latching domain. Compare
with the prescribed matching boundary and target simplex. A lift of this
degreewise square supplies the next component, including its source, target,
boundary and degeneracy equations.

See Riehl–Verity, *Elements of ∞-Category Theory*, C.5.4(ii) and C.5.5–6,
for the inductive extension argument used toward E.2.2.
-/

@[expose] public section

open CategoryTheory Limits Opposite
open scoped Simplicial

universe u

namespace LeanFormalizations.CompleteSegalSpaces

open relativeLatchingStage

variable {A B Z W : SimplicialObject SSet.{u}} {n : ℕ}

namespace LowerDegreeMap

private theorem exists_fromLatching_succ (l : LowerDegreeMap B Z (n + 1))
    (f : A ⟶ B) (a : A ⟶ Z) [Mono (f.app (op ⦋n + 1⦌))]
    (ha : ∀ (k : SimplexCategory) (hk : k.len < n + 1),
      f.app (op k) ≫ l.app k hk = a.app (op k)) :
    ∃ g : (relativeLatchingDomain f (n + 1) : SSet) ⟶ Z.obj (op ⦋n + 1⦌),
      fromSource f (n + 1) (n + 1) ≫ g = a.app (op ⦋n + 1⦌) ∧
        ∀ i : Fin (n + 1), fromDegeneracy f i i.isLt ≫ g =
          l.app ⦋n⦌ (Nat.lt_succ_self n) ≫ Z.σ i :=
  (existsUnique_of_lower f a (fun m hm ↦ l.app ⦋m⦌ hm) (ha _ _)
    (fun _ hm i ↦ l.naturality hm (Nat.lt_of_succ_lt hm) (SimplexCategory.σ i))).exists

variable (l : LowerDegreeMap B Z n) (f : A ⟶ B) (a : A ⟶ Z)
  [Mono (f.app (op ⦋n⦌))] {p : Z ⟶ W} {b : B ⟶ W} (sq : CommSq a f p b)
  (ha : ∀ (k : SimplexCategory) (hk : k.len < n), f.app (op k) ≫ l.app k hk = a.app (op k))

/-- The map out of the relative latching domain prescribed by the
source transformation and the lower-degree components. -/
@[no_expose] noncomputable def fromLatching :
    (relativeLatchingDomain f n : SSet) ⟶ Z.obj (op ⦋n⦌) := by
  cases n with
  | zero => exact (existsUnique_zero f 0 (a.app (op ⦋0⦌))).exists.choose
  | succ n => exact (l.exists_fromLatching_succ f a ha).choose

/-- The source restriction, also in degree zero. -/
@[reassoc]
theorem fromSource_fromLatching :
    fromSource f n n ≫ l.fromLatching f a ha = a.app (op ⦋n⦌) := by
  cases n with
  | zero => exact (existsUnique_zero f 0 (a.app (op ⦋0⦌))).exists.choose_spec
  | succ n => exact (l.exists_fromLatching_succ f a ha).choose_spec.1

/-- The restriction on an elementary degeneracy. -/
@[reassoc]
theorem fromDegeneracy_fromLatching (l : LowerDegreeMap B Z (n + 1))
    (f : A ⟶ B) (a : A ⟶ Z) [Mono (f.app (op ⦋n + 1⦌))]
    (ha : ∀ (k : SimplexCategory) (hk : k.len < n + 1),
      f.app (op k) ≫ l.app k hk = a.app (op k)) (i : Fin (n + 1)) :
    fromDegeneracy f i i.isLt ≫ l.fromLatching f a ha =
      l.app ⦋n⦌ (Nat.lt_succ_self n) ≫ Z.σ i :=
  (l.exists_fromLatching_succ f a ha).choose_spec.2 i

/-- The boundary of the glued map agrees with the prescribed boundary.
On a degeneracy the composite operator is between two lower degrees. -/
theorem fromLatching_matchingMap :
    l.fromLatching f a ha ≫ matchingMap Z n =
      (relativeLatchingDomain f n).ι ≫ l.toMatching := by
  apply matchingObject_hom_ext
  intro k hk θ
  rw [Category.assoc, matchingMap_evaluation, Category.assoc, toMatching_evaluation_of_lt]
  change l.fromLatching f a ha ≫ Z.map θ.op =
    (relativeLatchingDomain f n).ι ≫ B.map θ.op ≫ l.app ⦋k⦌ hk
  cases n with
  | zero => omega
  | succ n =>
    apply relativeLatchingStage.hom_ext f
    · rw [fromSource_fromLatching_assoc, fromSource_ι_assoc, ← a.naturality, ← Category.assoc,
        ← f.naturality, Category.assoc, ha]
    · intro i hi
      rw [fromDegeneracy_fromLatching_assoc, fromDegeneracy_ι_assoc]
      simpa only [SimplicialObject.σ, op_comp, Functor.map_comp, Category.assoc] using
        (l.naturality hk (Nat.lt_succ_self n) (θ ≫ SimplexCategory.σ i)).symm

variable {f a}
  (hb : ∀ (k : SimplexCategory) (hk : k.len < n), l.app k hk ≫ p.app (op k) = b.app (op k))

include sq hb in
/-- The glued map lies over the given bottom transformation. -/
theorem fromLatching_target :
    l.fromLatching f a ha ≫ p.app (op ⦋n⦌) =
      (relativeLatchingDomain f n).ι ≫ b.app (op ⦋n⦌) := by
  have hs : fromSource f n n ≫ l.fromLatching f a ha ≫ p.app (op ⦋n⦌) =
      fromSource f n n ≫ (relativeLatchingDomain f n).ι ≫ b.app (op ⦋n⦌) := by
    rw [fromSource_fromLatching_assoc, fromSource_ι_assoc]
    exact NatTrans.congr_app sq.w _
  cases n with
  | zero => exact hom_ext_zero f hs
  | succ n =>
    apply relativeLatchingStage.hom_ext f hs
    intro i hi
    rw [fromDegeneracy_fromLatching_assoc, fromDegeneracy_ι_assoc, SimplicialObject.σ_naturality,
      ← Category.assoc, hb, SimplicialObject.σ_naturality]

include sq in
/-- The actual relative latching-to-matching square in degree `n`. -/
theorem degreeSquare :
    CommSq (l.fromLatching f a ha) (relativeLatchingDomain f n).ι
      (relativeMatchingMap p n) (l.toRelativeMatching p b hb) := by
  constructor
  apply pullback.hom_ext
  · rw [Category.assoc, relativeMatchingMap, pullback.lift_fst, Category.assoc,
      toRelativeMatching_fst, fromLatching_matchingMap]
  · rw [Category.assoc, relativeMatchingMap, pullback.lift_snd, Category.assoc,
      toRelativeMatching_snd]
    exact l.fromLatching_target sq ha hb

variable [HasLiftingProperty (relativeLatchingDomain f n).ι (relativeMatchingMap p n)]

/-- A choice of the next component obtained by filling the degreewise square. -/
noncomputable def degreeLift : B.obj (op ⦋n⦌) ⟶ Z.obj (op ⦋n⦌) :=
  (l.degreeSquare sq ha hb).lift

/-- The component restricts to the prescribed map on the entire latching domain. -/
theorem degreeLift_latching :
    (relativeLatchingDomain f n).ι ≫ l.degreeLift sq ha hb = l.fromLatching f a ha :=
  (l.degreeSquare sq ha hb).fac_left

/-- The component has the prescribed relative matching data. -/
theorem degreeLift_relativeMatching :
    l.degreeLift sq ha hb ≫ relativeMatchingMap p n = l.toRelativeMatching p b hb :=
  (l.degreeSquare sq ha hb).fac_right

/-- The source equation for the new component. -/
theorem degreeLift_source :
    f.app (op ⦋n⦌) ≫ l.degreeLift sq ha hb = a.app (op ⦋n⦌) := by
  rw [← fromSource_ι f n n, Category.assoc, degreeLift_latching, fromSource_fromLatching]

/-- The target equation for the new component. -/
theorem degreeLift_target :
    l.degreeLift sq ha hb ≫ p.app (op ⦋n⦌) = b.app (op ⦋n⦌) := by
  have h := congrArg (· ≫ pullback.snd (horizontalWeightedLimitMap p ∂Δ[n]) (matchingMap W n))
    (l.degreeLift_relativeMatching sq ha hb)
  rw [Category.assoc, relativeMatchingMap, pullback.lift_snd, toRelativeMatching_snd] at h
  exact h

/-- The entire boundary of the new component is the prescribed one. -/
theorem degreeLift_matching :
    l.degreeLift sq ha hb ≫ matchingMap Z n = l.toMatching := by
  have h := congrArg (· ≫ pullback.fst (horizontalWeightedLimitMap p ∂Δ[n]) (matchingMap W n))
    (l.degreeLift_relativeMatching sq ha hb)
  rw [Category.assoc, relativeMatchingMap, pullback.lift_fst, toRelativeMatching_fst] at h
  exact h

/-- The new component commutes with every operator of strictly lower domain. -/
theorem degreeLift_boundary {k : SimplexCategory} (hk : k.len < n) (θ : k ⟶ ⦋n⦌) :
    l.degreeLift sq ha hb ≫ Z.map θ.op = B.map θ.op ≫ l.app k hk := by
  have h := congrArg (· ≫ matchingEvaluation Z (boundarySimplexOfLT (m := k.len) hk θ))
    (l.degreeLift_matching sq ha hb)
  rw [Category.assoc, matchingMap_evaluation, toMatching_evaluation_of_lt] at h
  exact h

/-- The new component commutes with each elementary degeneracy. -/
theorem degreeLift_degeneracy (l : LowerDegreeMap B Z (n + 1))
    {f : A ⟶ B} {a : A ⟶ Z} [Mono (f.app (op ⦋n + 1⦌))] (sq : CommSq a f p b)
    (ha : ∀ (k : SimplexCategory) (hk : k.len < n + 1),
      f.app (op k) ≫ l.app k hk = a.app (op k))
    (hb : ∀ (k : SimplexCategory) (hk : k.len < n + 1),
      l.app k hk ≫ p.app (op k) = b.app (op k))
    [HasLiftingProperty (relativeLatchingDomain f (n + 1)).ι (relativeMatchingMap p (n + 1))]
    (i : Fin (n + 1)) :
    B.σ i ≫ l.degreeLift sq ha hb = l.app ⦋n⦌ (Nat.lt_succ_self n) ≫ Z.σ i := by
  rw [← fromDegeneracy_ι f i i.isLt, Category.assoc, degreeLift_latching,
    fromDegeneracy_fromLatching]

end LowerDegreeMap

/-- Objectwise categorical anodyneness on the left and a categorical
fibration at the indicated relative matching map supply the required lift. -/
theorem hasLiftingProperty_relativeLatchingDomain_relativeMatchingMap
    {f : A ⟶ B} {p : Z ⟶ W}
    (hf : ∀ k : ℕ, SSet.categoricalAnodyneExtensions (f.app (op ⦋k⦌)))
    (hp : SSet.categoricalFibrations (relativeMatchingMap p n)) :
    HasLiftingProperty (relativeLatchingDomain f n).ι (relativeMatchingMap p n) :=
  hp _ (categoricalAnodyneExtensions_relativeLatchingDomain f hf n)

private theorem isIso_relativeMatchingMap_id (Z : SimplicialObject SSet.{u}) (n : ℕ) :
    IsIso (relativeMatchingMap (𝟙 Z) n) := by
  have he : horizontalWeightedLimitMap (𝟙 Z) ∂Δ[n] = 𝟙 (matchingObject Z n) := by
    apply matchingObject_hom_ext
    intro k hk θ
    rw [matchingEvaluation_natural, Category.id_comp]
    exact Category.comp_id _
  let : IsIso (horizontalWeightedLimitMap (𝟙 Z) ∂Δ[n]) := by rw [he]; infer_instance
  have hf : relativeMatchingMap (𝟙 Z) n ≫
      pullback.snd (horizontalWeightedLimitMap (𝟙 Z) ∂Δ[n]) (matchingMap Z n) = 𝟙 _ := by
    rw [relativeMatchingMap, pullback.lift_snd]
    rfl
  exact IsIso.of_isIso_fac_right hf

-- Extend the two endpoints of the interval along the long edge of the
-- triangle. The two face equations on the lift prescribe distinct vertices.
example :
    let B := verticallyDiscrete.obj (Δ[1] : SSet.{0})
    let Z := verticallyDiscrete.obj (Δ[2] : SSet.{0})
    let f := verticallyDiscrete.map (SSet.boundary.{0} 1).ι
    let b : B ⟶ Z := verticallyDiscrete.map (SSet.stdSimplex.δ.{0} (1 : Fin 3))
    let p : Z ⟶ Z := 𝟙 Z
    let l : LowerDegreeMap B Z 1 :=
      { app := fun k _ ↦ b.app (op k)
        naturality := fun _ _ θ ↦ b.naturality θ.op }
    let x := SSet.stdSimplex.objEquiv.{0}.symm (𝟙 ⦋1⦌)
    ∃ t : B.obj (op ⦋1⦌) ⟶ Z.obj (op ⦋1⦌),
      f.app (op ⦋1⦌) ≫ t = (f ≫ b).app (op ⦋1⦌) ∧
      t ≫ matchingMap Z 1 = l.toMatching ∧
      t ≫ p.app (op ⦋1⦌) = b.app (op ⦋1⦌) ∧
      (∀ i : Fin 2, t ≫ Z.δ i = B.δ i ≫ l.app ⦋0⦌ (by decide)) ∧
      B.σ 0 ≫ t = l.app ⦋0⦌ (by decide) ≫ Z.σ 0 ∧
      let y : (Δ[2] : SSet.{0}) _⦋1⦌ := t.app (op ⦋0⦌) x
      y 0 = 0 ∧ y 1 = 2 := by
  intro B Z f b p l x
  have sq : CommSq (f ≫ b) f p b := ⟨Category.comp_id _⟩
  have ha (k : SimplexCategory) (hk : k.len < 1) :
      f.app (op k) ≫ l.app k hk = (f ≫ b).app (op k) := rfl
  have hb (k : SimplexCategory) (hk : k.len < 1) :
      l.app k hk ≫ p.app (op k) = b.app (op k) := Category.comp_id _
  let : Mono (f.app (op ⦋1⦌)) := by
    apply (NatTrans.mono_iff_mono_app _).2
    intro d
    exact (NatTrans.mono_iff_mono_app (SSet.boundary.{0} 1).ι).1 inferInstance (op ⦋1⦌)
  let : IsIso (relativeMatchingMap p 1) := isIso_relativeMatchingMap_id Z 1
  let t := l.degreeLift sq ha hb
  refine ⟨t, l.degreeLift_source sq ha hb, l.degreeLift_matching sq ha hb,
    l.degreeLift_target sq ha hb, fun i ↦ l.degreeLift_boundary sq ha hb
      (k := ⦋0⦌) (by decide) (SimplexCategory.δ i), l.degreeLift_degeneracy sq ha hb 0, ?_⟩
  have ht : t = b.app (op ⦋1⦌) := (Category.comp_id t).symm.trans (l.degreeLift_target sq ha hb)
  rw [ht]
  exact ⟨rfl, rfl⟩

end LeanFormalizations.CompleteSegalSpaces
