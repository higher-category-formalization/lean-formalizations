module

import LeanFormalizations.InfinityCosmos.OrdinaryCatSliceTerminalObstruction

/-!
# Ordinary-import regression for RV 1.3.6
[Riehl–Verity, Non-Example 1.3.6, printed p. 29](https://elements-book.github.io/elements.pdf#page=43).
The input is the identity terminal object of the ordinary slice over the
two-point discrete category. Its actual image admits two unequal maps from
the one-point category, so the empty-limit preservation conclusion fails.
-/

open CategoryTheory CategoryTheory.Limits

namespace LeanFormalizations.InfinityCosmos

private abbrev B : Cat := Cat.of (Discrete (Fin 2))
private abbrev one : Cat := Cat.of (Discrete PUnit)
private abbrev overId : Over B := Over.mk (𝟙 B)
private abbrev forgotten : Cat := (Over.forget B).obj overId

private def constantAt (i : Fin 2) : one ⟶ forgotten :=
  ((Functor.const (Discrete PUnit)).obj (Discrete.mk i)).toCatHom

private theorem constantAt_zero_ne_one : constantAt 0 ≠ constantAt 1 := by
  intro h
  have h01 : (0 : Fin 2) = 1 :=
    congrArg (fun f : one ⟶ forgotten =>
      (f.toFunctor.obj (Discrete.mk PUnit.unit)).as) h
  exact (by decide : (0 : Fin 2) ≠ 1) h01

noncomputable example : IsTerminal overId :=
  Over.mkIdTerminal

example : forgotten = B := rfl

-- Test the literal image without using either exported obstruction.
example : ¬ Nonempty (IsTerminal forgotten) := by
  rintro ⟨t⟩
  exact constantAt_zero_ne_one (t.hom_ext (constantAt 0) (constantAt 1))

-- Also check both expected client-facing exports via their normal import.
example : ¬ Nonempty (IsTerminal forgotten) :=
  overForget_discreteTwo_not_terminal

example : ¬ PreservesLimit (Functor.empty.{0} (Over B)) (Over.forget B) :=
  overForget_discreteTwo_not_preservesTerminal

end LeanFormalizations.InfinityCosmos
