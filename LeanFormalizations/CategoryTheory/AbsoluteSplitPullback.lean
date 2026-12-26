module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Absolute pullback squares from compatible retractions

Cisinski, Higher Categories and Homotopical Algebra, 30 July 2026,
Lemma 3.1.11 (printed p. 77). The original supplied commutative square
and its three retractions give a pullback after every functor, with no
assumption of pullbacks in either category or of limits preserved by
the functor.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace LeanFormalizations.AbsoluteSplitPullback

section Generic

variable {C : Type*} [Category* C]
variable {A B X Y : C}
variable {i : A ⟶ B} {j : A ⟶ X} {l : B ⟶ Y} {k : X ⟶ Y}

/-- The original square, with the actual three retractions. -/
theorem split_square_isPullback (sq : CommSq i j l k)
    (r : X ⟶ A) (q : Y ⟶ X) (p : Y ⟶ B)
    (hr : j ≫ r = 𝟙 A) (hq : k ≫ q = 𝟙 X) (hp : l ≫ p = 𝟙 B)
    (hcompat : k ≫ p = r ≫ i) : IsPullback i j l k := by
  have hfst (s : PullbackCone l k) : (s.snd ≫ r) ≫ i = s.fst := by
    calc
      (s.snd ≫ r) ≫ i = s.snd ≫ k ≫ p := by rw [Category.assoc, ← hcompat]
      _ = s.fst ≫ l ≫ p := by
        simpa only [Category.assoc] using
          congrArg (fun z : s.pt ⟶ Y => z ≫ p) s.condition.symm
      _ = s.fst := by rw [hp, Category.comp_id]
  have hsnd (s : PullbackCone l k) : (s.snd ≫ r) ≫ j = s.snd := by
    have hh : ((s.snd ≫ r) ≫ j) ≫ k = s.snd ≫ k := by
      calc
        ((s.snd ≫ r) ≫ j) ≫ k = (s.snd ≫ r) ≫ (j ≫ k) :=
          Category.assoc _ _ _
        _ = (s.snd ≫ r) ≫ (i ≫ l) := by rw [← sq.w]
        _ = ((s.snd ≫ r) ≫ i) ≫ l := (Category.assoc _ _ _).symm
        _ = s.fst ≫ l := by rw [hfst s]
        _ = s.snd ≫ k := s.condition
    simpa only [Category.assoc, hq, Category.comp_id] using
      congrArg (fun z : s.pt ⟶ Y => z ≫ q) hh
  refine IsPullback.of_isLimit' sq
    (PullbackCone.IsLimit.mk sq.w (fun s => s.snd ≫ r) hfst hsnd ?_)
  intro s m _ hm
  calc
    m = m ≫ j ≫ r := by rw [hr, Category.comp_id]
    _ = s.snd ≫ r := by rw [← Category.assoc, hm]

/-- Absolute Cartesianity in the original sense: every functor maps the
same square and the same given retractions to a pullback. -/
theorem split_square_absolute {E : Type*} [Category* E]
    (F : C ⥤ E) (sq : CommSq i j l k)
    (r : X ⟶ A) (q : Y ⟶ X) (p : Y ⟶ B)
    (hr : j ≫ r = 𝟙 A) (hq : k ≫ q = 𝟙 X) (hp : l ≫ p = 𝟙 B)
    (hcompat : k ≫ p = r ≫ i) :
    IsPullback (F.map i) (F.map j) (F.map l) (F.map k) := by
  refine split_square_isPullback (F.map_commSq sq) (F.map r) (F.map q) (F.map p)
    ?_ ?_ ?_ ?_
  · simpa only [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] using
      congrArg (fun z : A ⟶ A => F.map z) hr
  · simpa only [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] using
      congrArg (fun z : X ⟶ X => F.map z) hq
  · simpa only [CategoryTheory.Functor.map_comp, CategoryTheory.Functor.map_id] using
      congrArg (fun z : B ⟶ B => F.map z) hp
  · simpa only [CategoryTheory.Functor.map_comp] using
      congrArg (fun z : X ⟶ B => F.map z) hcompat

end Generic

end LeanFormalizations.AbsoluteSplitPullback
