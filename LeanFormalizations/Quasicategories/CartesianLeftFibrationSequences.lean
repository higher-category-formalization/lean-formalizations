module

public import LeanFormalizations.Quasicategories.LeftRightFibrations
public import Mathlib.CategoryTheory.Functor.OfSequence

import Mathlib.CategoryTheory.Comma.Over.Basic

/-!
# Coherent sequences of left-fibration extensions

Successor extensions with pullback squares build a cartesian sequence over an
arbitrary simplicial base sequence. This constructs the diagram used in the
transfinite composition step of Hebestreit–Heuts–Ruit, *A short proof of the
straightening theorem*, Proposition 5.8. The pinned Mathlib description of
inner anodyne extensions by retracts of cellular composites uses shape ℕ.
-/

open CategoryTheory CategoryTheory.Limits

universe u

private theorem isPullback_naturality_of_successor {C : Type*} [Category* C]
    {E B : ℕ ⥤ C} (π : E ⟶ B)
    (hs : ∀ n, IsPullback (E.map (homOfLE (n.le_add_right 1))) (π.app n)
      (π.app (n + 1)) (B.map (homOfLE (n.le_add_right 1))))
    {i j : ℕ} (f : i ⟶ j) : IsPullback (E.map f) (π.app i) (π.app j) (B.map f) := by
  suffices ∀ k, i ≤ k → ∀ g : i ⟶ k, IsPullback (E.map g) (π.app i) (π.app k) (B.map g) from
    this j (leOfHom f) f
  intro k hk
  induction k, hk using Nat.le_induction with
  | base =>
      intro g
      obtain rfl : g = 𝟙 i := Subsingleton.elim _ _
      rw [E.map_id, B.map_id]
      exact IsPullback.of_id_fst
  | succ n hin ih =>
      intro g
      obtain rfl : g = homOfLE hin ≫ homOfLE (n.le_add_right 1) := Subsingleton.elim _ _
      rw [E.map_comp, B.map_comp]
      exact (ih (homOfLE hin)).paste_horiz (hs n)

public section

namespace LeanFormalizations.Quasicategories

/-- Successor extensions with exact pullback squares can be chosen as a coherent
sequence of left fibrations, with the original fibration at stage zero. -/
theorem exists_cartesian_leftFibrationSequence (B : ℕ ⥤ SSet.{u})
    (extend : ∀ (n : ℕ) ⦃Z : SSet.{u}⦄ (q : Z ⟶ B.obj n), leftFibrations q →
      ∃ (Z' : SSet.{u}) (q' : Z' ⟶ B.obj (n + 1)) (e : Z ⟶ Z'),
        leftFibrations q' ∧ IsPullback e q q' (B.map (homOfLE (n.le_add_right 1))))
    {X : SSet.{u}} (p : X ⟶ B.obj 0) (hp : leftFibrations p) :
    ∃ (E : ℕ ⥤ SSet.{u}) (π : E ⟶ B) (e : X ≅ E.obj 0),
      e.hom ≫ π.app 0 = p ∧ (∀ n, leftFibrations (π.app n)) ∧
      ∀ ⦃i j : ℕ⦄ (f : i ⟶ j), IsPullback (E.map f) (π.app i) (π.app j) (B.map f) := by
  let Stage (n : ℕ) := {Y : Over (B.obj n) // leftFibrations Y.hom}
  have hex (n : ℕ) (Y : Stage n) :
      ∃ (Y' : Stage (n + 1)) (f : Y.val.left ⟶ Y'.val.left),
        IsPullback f Y.val.hom Y'.val.hom (B.map (homOfLE (n.le_add_right 1))) := by
    obtain ⟨Z', q', f, hq', hf⟩ := extend n Y.val.hom Y.property
    exact ⟨⟨Over.mk q', hq'⟩, f, hf⟩
  choose next incl hcart using hex
  let stage : ∀ n, Stage n := Nat.rec ⟨Over.mk p, hp⟩ fun n Y ↦ next n Y
  let E := Functor.ofSequence (fun n ↦ incl n (stage n))
  have hstep (n : ℕ) :
      IsPullback (E.map (homOfLE (n.le_add_right 1))) (stage n).val.hom
        (stage (n + 1)).val.hom (B.map (homOfLE (n.le_add_right 1))) := by
    rw [Functor.ofSequence_map_homOfLE_succ]
    exact hcart n (stage n)
  let π : E ⟶ B := NatTrans.ofSequence (fun n ↦ (stage n).val.hom) (fun n ↦ (hstep n).w)
  refine ⟨E, π, Iso.refl X, Category.id_comp p, fun n ↦ (stage n).property, ?_⟩
  exact fun {_ _} f ↦ isPullback_naturality_of_successor π hstep f

end LeanFormalizations.Quasicategories
