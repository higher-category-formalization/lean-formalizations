module

import LeanFormalizations.CategoryTheory.InverseTransfiniteLifting
import Mathlib.CategoryTheory.Types.Basic

open CategoryTheory Limits Opposite MorphismProperty LeanFormalizations.CategoryTheory

-- The general result gives the original cone leg for the countable tower.
example {C : Type*} [Category C] (T : MorphismProperty C)
    (F : ℕᵒᵖ ⥤ C) {c : Cone F} (hc : IsLimit c)
    (h : ∀ n : ℕ, T.rlp (F.map (homOfLE (Nat.le_succ n)).op)) :
    T.rlp (c.π.app (op 0)) :=
  rlp_inverseTower_projection T F hc (fun n _ ↦ h n)

private def cell : PEmpty.{1} ⟶ PUnit.{1} := TypeCat.ofHom PEmpty.elim

private abbrev testClass : MorphismProperty (Type) := MorphismProperty.single cell

private theorem cell_lifting_iff_surj {X Y : Type} (f : X ⟶ Y) :
    HasLiftingProperty cell f ↔ Function.Surjective f := by
  constructor
  · intro h y
    let a : PEmpty.{1} ⟶ X := TypeCat.ofHom PEmpty.elim
    let b : PUnit.{1} ⟶ Y := TypeCat.ofHom fun _ ↦ y
    let sq : CommSq a cell f b := ⟨by ext z; exact z.elim⟩
    obtain ⟨l⟩ := (h.sq_hasLift sq).exists_lift
    refine ⟨l.l PUnit.unit, ?_⟩
    exact congrArg (fun g : PUnit.{1} ⟶ Y ↦ g PUnit.unit) l.fac_right
  · intro h
    constructor
    intro a b sq
    obtain ⟨x, hx⟩ := h (b PUnit.unit)
    refine CommSq.HasLift.mk' ⟨TypeCat.ofHom (fun _ ↦ x), ?_, ?_⟩
    · ext z
      exact z.elim
    · ext z
      cases z
      exact hx

private theorem testClass_iff_surj {X Y : Type} (f : X ⟶ Y) :
    testClass.rlp f ↔ Function.Surjective f :=
  (MorphismProperty.rlp_ofHoms_iff_hasLiftingProperty Unit cell f).trans
    (cell_lifting_iff_surj f)

private def forgetFirst : Bool × Bool ⟶ Bool := TypeCat.ofHom Prod.fst
private def collapse : Bool ⟶ PUnit.{1} := TypeCat.ofHom fun _ ↦ PUnit.unit

-- Two different, noninvertible surjections, in the actual opposite direction.
example : testClass.rlp (forgetFirst ≫ collapse) := by
  have hf : testClass.rlp forgetFirst :=
    (testClass_iff_surj forgetFirst).2 (fun b ↦ ⟨(b, false), rfl⟩)
  have hg : testClass.rlp collapse :=
    (testClass_iff_surj collapse).2 (fun b ↦ by cases b; exact ⟨true, rfl⟩)
  have h : testClass.rlp.op.TransfiniteCompositionOfShape (Fin 3)
      (collapse.op ≫ forgetFirst.op) := .ofComp collapse.op forgetFirst.op hg hf
  exact rlp_of_inverseTransfiniteComposition testClass (Fin 3)
    (forgetFirst ≫ collapse) (by simpa only [op_comp] using h)

-- A limit of a tower of arrows is a different assertion. These exact
-- stage maps and transitions all belong to the right lifting class.
namespace InverseTowerCounterexample

private abbrev B (n : ℕ) := Fin (n+1)
private abbrev A (n : ℕ) := {p : B n × ℕ // p.1.val ≤ p.2}

private def dB (n : ℕ) (b : B (n+1)) : B n :=
  ⟨min b.val n, Nat.lt_succ_of_le (min_le_right _ _)⟩

private def dA (n : ℕ) (a : A (n+1)) : A n :=
  ⟨(dB n a.val.1, a.val.2), (min_le_left _ _).trans a.property⟩

private def p (n : ℕ) (a : A n) : B n := a.val.1

private theorem p_surj (n : ℕ) : Function.Surjective (p n) := by
  intro b
  exact ⟨⟨(b,b.val), le_rfl⟩, rfl⟩

private theorem dB_surj (n : ℕ) : Function.Surjective (dB n) := by
  intro b
  refine ⟨b.castSucc, Fin.ext ?_⟩
  change min b.val n = b.val
  exact min_eq_left (Nat.le_of_lt_succ b.isLt)

private theorem dA_surj (n : ℕ) : Function.Surjective (dA n) := by
  intro a
  let a' : A (n+1) := ⟨(a.val.1.castSucc,a.val.2), a.property⟩
  refine ⟨a', ?_⟩
  apply Subtype.ext
  apply Prod.ext
  · apply Fin.ext
    change min a.val.1.val n = a.val.1.val
    exact min_eq_left (Nat.le_of_lt_succ a.val.1.isLt)
  · rfl

example (n : ℕ) : testClass.rlp (TypeCat.ofHom (p n)) ∧
    testClass.rlp (TypeCat.ofHom (dA n)) ∧
    testClass.rlp (TypeCat.ofHom (dB n)) :=
  ⟨(testClass_iff_surj _).2 (p_surj n), (testClass_iff_surj _).2 (dA_surj n),
    (testClass_iff_surj _).2 (dB_surj n)⟩

example (n : ℕ) (a : A (n+1)) : p n (dA n a) = dB n (p (n+1) a) := rfl

-- The actual compatible-family presentations of the two set limits.
private abbrev LA := {a : ∀ n, A n // ∀ n, dA n (a (n+1)) = a n}
private abbrev LB := {b : ∀ n, B n // ∀ n, dB n (b (n+1)) = b n}

private def limMap (a : LA) : LB :=
  ⟨fun n ↦ p n (a.val n), fun n ↦ congrArg (p n) (a.property n)⟩

private def infinity : LB := ⟨Fin.last, by
  intro n
  apply Fin.ext
  change min (n+1) n = n
  exact min_eq_right (Nat.le_succ n)⟩

private theorem not_surj_limMap : ¬ Function.Surjective limMap := by
  intro hs
  obtain ⟨a, h⟩ := hs infinity
  have hlast (n : ℕ) : p n (a.val n) = Fin.last n :=
    congrFun (congrArg (fun z : LB ↦ z.val) h) n
  have hx : ∀ n, (a.val n).val.2 = (a.val 0).val.2 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      exact (congrArg (fun z : A n ↦ z.val.2) (a.property n)).trans ih
  let k := (a.val 0).val.2 + 1
  have hk : k ≤ (a.val k).val.2 := by
    have hh := (a.val k).property
    change (p k (a.val k)).val ≤ (a.val k).val.2 at hh
    rw [hlast k] at hh
    exact hh
  rw [hx k] at hk
  exact (Nat.not_succ_le_self _) hk

example : ¬ testClass.rlp (TypeCat.ofHom limMap) := by
  intro h
  exact not_surj_limMap ((testClass_iff_surj _).1 h)

end InverseTowerCounterexample
