module

import LeanFormalizations.Quasicategories.EnrichedGrothendieckProjections
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import Mathlib.CategoryTheory.Limits.Types.Coproducts

/-! A nonconstant diagram on the product order. Fibre `(a,b)` has `a + 1` objects;
raising the first coordinate by one doubles every scalar Hom. Three ordered edges with
scalars `3,5,7` compose to `29`, not their unweighted sum. -/

open CategoryTheory Limits MonoidalCategory
open LeanFormalizations.Quasicategories.EnrichedGrothendieck

namespace LeanFormalizations.Quasicategories.EnrichedGrothendieckTests

noncomputable section
set_option backward.isDefEq.respectTransparency false

private abbrev Rank := ℕ × ℕ
@[ext] private structure Obj (a : Rank) where
  label : Fin (a.1 + 1)

private instance (a : Rank) : EnrichedCategory (Type 0) (Obj a) where
  Hom _ _ := ℕ
  id _ := ↾fun _ ↦ 0
  comp _ _ _ := ↾fun p ↦ p.1 + p.2
  id_comp _ _ := by apply ConcreteCategory.hom_ext; intro n; exact Nat.zero_add n
  comp_id _ _ := by apply ConcreteCategory.hom_ext; intro n; exact Nat.add_zero n
  assoc _ _ _ _ := by apply ConcreteCategory.hom_ext; intro x; exact Nat.add_assoc ..

private def push {a b : Rank} (i : a ≤ b) : EnrichedFunctor (Type 0) (Obj a) (Obj b) where
  obj x := ⟨⟨x.label.val + (b.1 - a.1), by have h := i.1; have h' := x.label.isLt; omega⟩⟩
  map _ _ := ↾fun n ↦ 2 ^ (b.1 - a.1) * n
  map_id _ := by apply ConcreteCategory.hom_ext; intro x; exact Nat.mul_zero _
  map_comp _ _ _ := by apply ConcreteCategory.hom_ext; intro x; exact Nat.mul_add _ _ _

private def P : Diagram (Type 0) Rank where
  fibre a := EnrichedCat.of (Type 0) (Obj a)
  transition := push
  transition_id a := by
    refine EnrichedFunctor.ext _ (fun x ↦ Obj.ext (Fin.ext ?_)) fun x y ↦ ?_
    · change x.label.val + (a.1 - a.1) = x.label.val
      omega
    apply ConcreteCategory.hom_ext; intro n
    change 2 ^ (a.1 - a.1) * n = n
    simp
  transition_comp {a b c} i j := by
    refine EnrichedFunctor.ext _ (fun x ↦ Obj.ext (Fin.ext ?_)) fun x y ↦ ?_
    · change x.label.val + (b.1 - a.1) + (c.1 - b.1) = x.label.val + (c.1 - a.1)
      have hab := i.1; have hbc := j.1; omega
    apply ConcreteCategory.hom_ext; intro n
    change ℕ at n
    change 2 ^ (c.1 - b.1) * (2 ^ (b.1 - a.1) * n) = 2 ^ (c.1 - a.1) * n
    rw [← Nat.mul_assoc, ← pow_add]
    have hab := i.1; have hbc := j.1
    congr 2; omega

private def point (n k : ℕ) : P.Total := ⟨(n,k), ⟨0⟩⟩

private def edge (X Y : P.Total) (i : X.rank ≤ Y.rank) (n : ℕ) : P.hom X Y :=
  (P.targetIso X Y i).inv n

private theorem edge_project (X Y : P.Total) (i : X.rank ≤ Y.rank) {b : Rank} (j : Y.rank ≤ b) (n : ℕ) :
    P.projectHom X Y (i.trans j) j (edge X Y i n) = 2 ^ (b.1 - Y.rank.1) * n := by
  rw [P.projectHom_target X Y i j]
  change 2 ^ (b.1 - Y.rank.1) * (show ℕ from (P.targetIso X Y i).hom ((P.targetIso X Y i).inv n)) = _
  exact congrArg (fun m : ℕ ↦ 2 ^ (b.1 - Y.rank.1) * m) ((P.targetIso X Y i).inv_hom_id_apply n)

private theorem compose_at (X Y Z : P.Total) {b : Rank} (i : X.rank ≤ b) (j : Y.rank ≤ b)
    (k : Z.rank ≤ b) (f : P.hom X Y) (g : P.hom Y Z) :
    P.projectHom X Z i k (P.composition X Y Z (f,g)) =
      (show ℕ from P.projectHom X Y i j f) + (show ℕ from P.projectHom Y Z j k g) :=
  congrArg (fun m : (P.hom X Y ⊗ P.hom Y Z) ⟶ (X.atRank i ⟶[Type] Z.atRank k) ↦ m (f,g))
    (P.composition_project X Y Z i j k)

private abbrev A := point 0 0
private abbrev B := point 1 0
private abbrev C := point 2 0
private abbrev D := point 3 0

-- Compute on the original total composition, and then project one rank further.
example : P.projectHom A D (c := (4,0)) (by decide) (by decide)
    (P.composition A C D (P.composition A B C
      (edge A B (by decide) 3, edge B C (by decide) 5), edge C D (by decide) 7)) = (58 : ℕ) := by
  rw [compose_at A C D _ (by decide) _, compose_at A B C _ (by decide) _]
  rw [edge_project, edge_project, edge_project]
  rfl

-- The projection on objects is not the old label in a larger fibre.
example : ((P.projection (3,0)).obj ⟨A, by decide⟩).label.val = 3 := rfl

-- A mark maps to the literal scalar identity, even beyond its birth rank.
example : (P.projection (3,0)).map ⟨A, by decide⟩ ⟨P.image A (b := (1,0)) (by decide), by decide⟩
    (P.mark A (b := (1,0)) (by decide) PUnit.unit) = (0 : ℕ) :=
  ConcreteCategory.congr_hom (P.projection_mark A (b := (1,0)) (c := (3,0)) (by decide) (by decide)) _

-- Incomparable ranks still give the actual initial object in Type.
example : IsEmpty (P.hom (point 1 0) (point 0 1)) :=
  ⟨fun x ↦ (P.initialHom _ _ (by decide)).to (ULift Empty) x |>.down.elim⟩

end
end LeanFormalizations.Quasicategories.EnrichedGrothendieckTests
