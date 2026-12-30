module

public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Basic

/-!
# Ordinary Cat control for Riehl–Verity Non-Example 1.3.6
[Riehl–Verity, Elements, printed p. 29](https://elements-book.github.io/elements.pdf#page=43).
A two-point discrete base gives failure of the nullary product only.
This file uses Mathlib directly; it is not the enriched-slice theorem.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace LeanFormalizations.InfinityCosmos

private abbrev twoPointBase : Cat := Cat.of (Discrete (Fin 2))

/-- In the ordinary categorical test for RV 1.3.6, the slice terminal
object becomes nonterminal under the domain forgetful functor. -/
theorem overForget_discreteTwo_not_terminal :
    ¬ Nonempty (IsTerminal ((Over.forget (Cat.of (Discrete (Fin 2)))).obj
      (Over.mk (𝟙 (Cat.of (Discrete (Fin 2))))))) := by
  rintro ⟨h⟩
  let one : Cat := Cat.of (Discrete PUnit)
  let f (i : Fin 2) : one ⟶ twoPointBase :=
    ((Functor.const (Discrete PUnit)).obj (Discrete.mk i)).toCatHom
  have he := h.hom_ext (f 0) (f 1)
  have h01 : (0 : Fin 2) = 1 :=
    congrArg (fun g : one ⟶ twoPointBase =>
      (g.toFunctor.obj (Discrete.mk PUnit.unit)).as) he
  exact (by decide : (0 : Fin 2) ≠ 1) h01

/-- The actual domain-forgetful functor fails to preserve the empty limit. -/
theorem overForget_discreteTwo_not_preservesTerminal :
    ¬ PreservesLimit (Functor.empty.{0} (Over (Cat.of (Discrete (Fin 2)))))
      (Over.forget (Cat.of (Discrete (Fin 2)))) := by
  intro h
  obtain ⟨hi⟩ := h.preserves (Over.mkIdTerminal : IsTerminal (Over.mk (𝟙 twoPointBase)))
  exact overForget_discreteTwo_not_terminal ⟨(isLimitEquivIsTerminalOfIsEmpty _ _).1 hi⟩

noncomputable example : IsTerminal (Over.mk (𝟙 twoPointBase)) :=
  Over.mkIdTerminal

example : ¬ Nonempty (IsTerminal ((Over.forget (Cat.of (Discrete (Fin 2)))).obj
    (Over.mk (𝟙 (Cat.of (Discrete (Fin 2))))))) :=
  overForget_discreteTwo_not_terminal

end LeanFormalizations.InfinityCosmos

#print axioms LeanFormalizations.InfinityCosmos.overForget_discreteTwo_not_terminal
#print axioms LeanFormalizations.InfinityCosmos.overForget_discreteTwo_not_preservesTerminal
