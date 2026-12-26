module

public import Mathlib.CategoryTheory.SmallObject.TransfiniteCompositionLifting
public import LeanFormalizations.Quasicategories.LeftRightFibrations

/-!
# Literal horn-cell classes and their right lifting classes

Riehl–Verity, Elements of ∞-Category Theory, Definition D.2.10 (printed p. 494),
with cellular generation in Definition C.2.4 (printed p. 453).
These are the actual non-retract cellular classes, not an identification
of cells with the larger usual left classes of weak factorization systems.
-/

@[expose] public section

open CategoryTheory MorphismProperty Opposite HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.RVHornCellClasses

/-- The literal small transfinite composite of pushouts of coproducts. No
retract operation is inserted in the definition. -/
abbrev hornCells (I : MorphismProperty SSet.{u}) : MorphismProperty SSet.{u} :=
  transfiniteCompositions.{u} (coproducts.{u} I).pushouts

theorem generators_le (I : MorphismProperty SSet.{u}) : I ≤ hornCells I :=
  (le_coproducts.{u} I).trans
    ((le_pushouts (coproducts.{u} I)).trans
      (le_transfiniteCompositions.{u} (coproducts.{u} I).pushouts))

theorem cells_rlp (I : MorphismProperty SSet.{u}) :
    (hornCells I).rlp = I.rlp := by
  apply le_antisymm
  · exact antitone_rlp (generators_le I)
  · exact (le_llp_iff_le_rlp _ _).mp
      (transfiniteCompositions_pushouts_coproducts_le_llp_rlp.{u} I)

/-- All positive-dimensional horns, including both outer horns. -/
abbrev allCells : MorphismProperty SSet.{u} :=
  hornCells SSet.modelCategoryQuillen.J

/-- The zeroth horn is allowed; the last horn is excluded. -/
abbrev leftCells : MorphismProperty SSet.{u} :=
  hornCells Quasicategories.leftHornInclusions

/-- The zeroth horn is excluded; the last horn is allowed. -/
abbrev rightCells : MorphismProperty SSet.{u} :=
  hornCells Quasicategories.rightHornInclusions

/-- Only strictly inner horns, in dimensions at least two. -/
abbrev innerCells : MorphismProperty SSet.{u} :=
  hornCells SSet.innerHornInclusions

theorem allCells_rlp : allCells.{u}.rlp = fibrations SSet.{u} :=
  (cells_rlp SSet.modelCategoryQuillen.J).trans
    SSet.modelCategoryQuillen.fibrations_eq.symm

theorem leftCells_rlp : leftCells.{u}.rlp = Quasicategories.leftFibrations.{u} :=
  cells_rlp Quasicategories.leftHornInclusions

theorem rightCells_rlp : rightCells.{u}.rlp = Quasicategories.rightFibrations.{u} :=
  cells_rlp Quasicategories.rightHornInclusions

theorem innerCells_rlp : innerCells.{u}.rlp = SSet.innerFibrations.{u} :=
  cells_rlp SSet.innerHornInclusions

theorem allHorn (n : ℕ) (i : Fin (n + 2)) :
    allCells.{u} (SSet.horn (n + 1) i).ι :=
  generators_le SSet.modelCategoryQuillen.J _
    (SSet.modelCategoryQuillen.horn_ι_mem_J (n + 1) i)

theorem leftHorn (n : ℕ) (i : Fin (n + 2)) (hi : i < Fin.last (n + 1)) :
    leftCells.{u} (SSet.horn (n + 1) i).ι :=
  generators_le Quasicategories.leftHornInclusions _
    (Quasicategories.leftHornInclusions.intro i hi)

theorem rightHorn (n : ℕ) (i : Fin (n + 2)) (hi : 0 < i) :
    rightCells.{u} (SSet.horn (n + 1) i).ι :=
  generators_le Quasicategories.rightHornInclusions _
    (Quasicategories.rightHornInclusions.intro i hi)

theorem innerHorn (n : ℕ) (i : Fin (n + 3)) (h0 : 0 < i)
    (hn : i < Fin.last (n + 2)) :
    innerCells.{u} (SSet.horn (n + 2) i).ι :=
  generators_le SSet.innerHornInclusions _
    (SSet.innerHornInclusions.intro i h0 hn)

end LeanFormalizations.RVHornCellClasses
