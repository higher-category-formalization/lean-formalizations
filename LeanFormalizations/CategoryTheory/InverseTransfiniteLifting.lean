module

public import Mathlib.CategoryTheory.SmallObject.TransfiniteCompositionLifting
public import Mathlib.CategoryTheory.Limits.Opposites

/-!
# Inverse transfinite lifting

The opposite of a right lifting class is the left lifting class of the
opposite test maps. The actual limit projection of a continuous inverse
tower of right-class maps belongs to the same right class. This supplies
the inverse-tower clause of Riehl–Verity, Elements of ∞-Category Theory,
Lemma C.2.3 and Exercise C.2.i (author PDF p. 453), without an assumption
of arbitrary limit closure in the arrow category. Towers are interpreted as
continuous inverse transfinite composites (cf. C.1.1, footnote 2); the
projection assertion does not extend to arbitrary discontinuous towers.

The first five closure clauses are already in Mathlib's
MorphismProperty.LiftingProperty; here we use its transfinite left-class
closure and the actual right-op of a supplied limiting cone.
-/

public section

open CategoryTheory Limits Opposite MorphismProperty

universe w v u

namespace LeanFormalizations.CategoryTheory

variable {C : Type u} [Category.{v} C]

/-- Right lifting dualizes to left lifting with exactly the opposite test maps. -/
theorem rlp_op_eq_llp (T : MorphismProperty C) :
    T.rlp.op = T.op.llp := by
  apply MorphismProperty.ext
  intro X Y f
  constructor
  · intro h A B i hi
    exact (HasLiftingProperty.iff_unop f i).2 (h i.unop hi)
  · intro h A B i hi
    exact (h i.op hi).unop

/-- An actual inverse transfinite composite of right-class maps lies in
the same right class. The supplied opposite presentation includes the
continuity and colimit witnesses and the equality with the original map. -/
theorem rlp_of_inverseTransfiniteComposition
    (T : MorphismProperty C)
    (J : Type w) [LinearOrder J] [OrderBot J] [SuccOrder J] [WellFoundedLT J]
    {X Y : C} (f : X ⟶ Y)
    (h : T.rlp.op.TransfiniteCompositionOfShape J f.op) :
    T.rlp f := by
  rw [rlp_op_eq_llp T] at h
  have hf : T.op.llp f.op :=
    MorphismProperty.transfiniteCompositionsOfShape_le T.op.llp J _ ⟨h⟩
  change T.rlp.op f.op
  rwa [rlp_op_eq_llp T]

/-- The projection to the first object of an actual continuous inverse
tower of right-class maps has the right lifting property. In particular,
continuity at nonzero limit stages is not omitted. -/
theorem rlp_inverseTower_projection
    (T : MorphismProperty C)
    {J : Type w} [LinearOrder J] [OrderBot J] [SuccOrder J] [WellFoundedLT J]
    (F : Jᵒᵖ ⥤ C) [F.rightOp.IsWellOrderContinuous]
    {c : Cone F} (hc : IsLimit c)
    (hF : ∀ (j : J) (_ : ¬ IsMax j),
      T.rlp (F.map (homOfLE (Order.le_succ j)).op)) :
    T.rlp (c.π.app (op (⊥ : J))) := by
  let h : T.rlp.op.TransfiniteCompositionOfShape J (c.π.app (op (⊥ : J))).op :=
    { F := F.rightOp
      isoBot := Iso.refl _
      incl := (coconeRightOpOfCone c).ι
      isColimit := isColimitCoconeRightOpOfCone F hc
      fac := by
        change (𝟙 _) ≫ (c.π.app (op (⊥ : J))).op = _
        exact Category.id_comp _
      map_mem j hj := hF j hj }
  exact rlp_of_inverseTransfiniteComposition T J _ h

end LeanFormalizations.CategoryTheory
