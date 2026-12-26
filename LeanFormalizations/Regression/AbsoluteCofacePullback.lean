module

import LeanFormalizations.CategoryTheory.AbsoluteCofacePullback

open CategoryTheory Limits SimplexCategory LeanFormalizations.Cisinski312
open scoped Simplicial

universe u v w

namespace LeanFormalizations.Regression.AbsoluteCofacePullback

section Generic

example {E : Type u} [Category.{v} E]
    (F : SimplexCategory ⥤ E) {m : ℕ} (i j : Fin (m + 2)) (h : i ≤ j) :
    IsPullback (F.map (SimplexCategory.δ i)) (F.map (SimplexCategory.δ j))
      (F.map (SimplexCategory.δ j.succ))
      (F.map (SimplexCategory.δ i.castSucc)) :=
  coface_square_absolute_normalized F i j h

example {E : Type u} [Category.{v} E]
    (F : SimplexCategory ⥤ E) {m : ℕ} (a b : Fin (m + 3)) (h : a < b) :
    IsPullback
      (F.map (SimplexCategory.δ (a.castLT (show a.val < m + 2 from by
        have _ha : a.val < b.val := h
        have _hb := b.isLt
        omega))))
      (F.map (SimplexCategory.δ (b.pred h.ne_zero)))
      (F.map (SimplexCategory.δ b)) (F.map (SimplexCategory.δ a)) :=
  coface_square_absolute F a b h

example {E : Type u} [Category.{v} E]
    (F : SSet.{w} ⥤ E) {m : ℕ} (a b : Fin (m + 3)) (h : a < b) :
    IsPullback
      (F.map (SSet.stdSimplex.{w}.δ (a.castLT (show a.val < m + 2 from by
        have _ha : a.val < b.val := h
        have _hb := b.isLt
        omega))))
      (F.map (SSet.stdSimplex.{w}.δ (b.pred h.ne_zero)))
      (F.map (SSet.stdSimplex.{w}.δ b)) (F.map (SSet.stdSimplex.{w}.δ a)) :=
  stdSimplex_coface_square_absolute F a b h

end Generic

section Tests

variable {E : Type u} [Category.{v} E] (F : SimplexCategory ⥤ E)

/- The three actual pairs of omitted vertices in dimension 2. -/
example : IsPullback (F.map (SimplexCategory.δ (0 : Fin 2)))
    (F.map (SimplexCategory.δ (0 : Fin 2)))
    (F.map (SimplexCategory.δ (1 : Fin 3)))
    (F.map (SimplexCategory.δ (0 : Fin 3))) :=
  coface_square_absolute_normalized F (0 : Fin 2) 0 (by decide)

example : IsPullback (F.map (SimplexCategory.δ (0 : Fin 2)))
    (F.map (SimplexCategory.δ (1 : Fin 2)))
    (F.map (SimplexCategory.δ (2 : Fin 3)))
    (F.map (SimplexCategory.δ (0 : Fin 3))) :=
  coface_square_absolute_normalized F (0 : Fin 2) 1 (by decide)

example : IsPullback (F.map (SimplexCategory.δ (1 : Fin 2)))
    (F.map (SimplexCategory.δ (1 : Fin 2)))
    (F.map (SimplexCategory.δ (2 : Fin 3)))
    (F.map (SimplexCategory.δ (1 : Fin 3))) :=
  coface_square_absolute_normalized F (1 : Fin 2) 1 (by decide)

/- Interior and terminal cofaces in higher degrees, in literal indices. -/
example : IsPullback (F.map (SimplexCategory.δ (1 : Fin 4)))
    (F.map (SimplexCategory.δ (2 : Fin 4)))
    (F.map (SimplexCategory.δ (3 : Fin 5)))
    (F.map (SimplexCategory.δ (1 : Fin 5))) :=
  coface_square_absolute_normalized F (1 : Fin 4) 2 (by decide)

example : IsPullback (F.map (SimplexCategory.δ (0 : Fin 4)))
    (F.map (SimplexCategory.δ (3 : Fin 4)))
    (F.map (SimplexCategory.δ (4 : Fin 5)))
    (F.map (SimplexCategory.δ (0 : Fin 5))) :=
  coface_square_absolute_normalized F (0 : Fin 4) 3 (by decide)

/- The original-index wrapper, with an actual nonidentity functor into Cat. -/
example : IsPullback (SimplexCategory.toCat.map (SimplexCategory.δ (3 : Fin 4)))
    (SimplexCategory.toCat.map (SimplexCategory.δ (3 : Fin 4)))
    (SimplexCategory.toCat.map (SimplexCategory.δ (4 : Fin 5)))
    (SimplexCategory.toCat.map (SimplexCategory.δ (3 : Fin 5))) := by
  apply coface_square_absolute SimplexCategory.toCat (3 : Fin 5) (4 : Fin 5)
  decide

/- The actual simplicial-set square after an arbitrary functor, including
the adjacent last omitted pair in dimension two. -/
example (G : SSet.{w} ⥤ E) :
    IsPullback (G.map (SSet.stdSimplex.{w}.δ (1 : Fin 2)))
      (G.map (SSet.stdSimplex.{w}.δ (1 : Fin 2)))
      (G.map (SSet.stdSimplex.{w}.δ (2 : Fin 3)))
      (G.map (SSet.stdSimplex.{w}.δ (1 : Fin 3))) := by
  apply stdSimplex_coface_square_absolute G (1 : Fin 3) (2 : Fin 3)
  decide

/- A second actual moving simplicial-set square, after evaluation on
degree one (a nonidentity functor to Type), not an identity test. -/
example :
    IsPullback
      ((SSet.evaluation.{0}.obj (Opposite.op ⦋1⦌)).map (SSet.stdSimplex.{0}.δ (0 : Fin 4)))
      ((SSet.evaluation.{0}.obj (Opposite.op ⦋1⦌)).map (SSet.stdSimplex.{0}.δ (3 : Fin 4)))
      ((SSet.evaluation.{0}.obj (Opposite.op ⦋1⦌)).map (SSet.stdSimplex.{0}.δ (4 : Fin 5)))
      ((SSet.evaluation.{0}.obj (Opposite.op ⦋1⦌)).map (SSet.stdSimplex.{0}.δ (0 : Fin 5))) := by
  apply stdSimplex_coface_square_absolute (SSet.evaluation.{0}.obj (Opposite.op ⦋1⦌))
    (0 : Fin 5) (4 : Fin 5)
  decide

end Tests

end LeanFormalizations.Regression.AbsoluteCofacePullback
