module

public import LeanFormalizations.CompleteSegalSpaces.ModelComparison
public import LeanFormalizations.CompleteSegalSpaces.Products
public import LeanFormalizations.InfinityCosmos.QuasicategoryProducts

import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal

/-!
# Product preservation on the fibrant models

The complete Segal space and quasicategory inclusions create small products.
The ambient coherent nerve and zero-row functors preserve limits as right
adjoints. Hence their restrictions preserve products, including the
terminal object, in the comparison of Riehl–Verity, *Elements of
∞-Category Theory*, E.1.1 and E.2.2.
-/

@[expose] public section

open CategoryTheory Limits
open scoped Simplicial

universe u v

namespace LeanFormalizations.CompleteSegalSpaces

/-- The restricted coherent nerve preserves small products, including the empty product. -/
instance coherentNerveOnQCat_preservesProducts (J : Type v)
    [HasLimitsOfShape (Discrete J) (Type u)] :
    PreservesLimitsOfShape (Discrete J) coherentNerveOnQCat.{u} := by
  let I := ObjectProperty.ι IsCompleteSegalSpaceSpec.{u}
  let : PreservesLimitsOfShape (Discrete J) coherentNerve.{u} :=
    coherentNerveAdjunction.rightAdjoint_preservesLimits.preservesLimitsOfShape
  let : PreservesLimitsOfShape (Discrete J) (coherentNerveOnQCat.{u} ⋙ I) := by
    change PreservesLimitsOfShape (Discrete J)
      (ObjectProperty.ι SSet.Quasicategory ⋙ coherentNerve.{u})
    infer_instance
  exact preservesLimitsOfShape_of_reflects_of_preserves coherentNerveOnQCat I

/-- The restricted zero row preserves small products, including the empty product. -/
instance rowZeroOnCompleteSegalSpaces_preservesProducts (J : Type v)
    [HasLimitsOfShape (Discrete J) (Type u)] :
    PreservesLimitsOfShape (Discrete J) rowZeroOnCompleteSegalSpaces.{u} := by
  let I := ObjectProperty.ι SSet.Quasicategory.{u}
  let : PreservesLimitsOfShape (Discrete J) rowZero.{u} :=
    verticallyDiscreteAdjRowZero.rightAdjoint_preservesLimits.preservesLimitsOfShape
  let : PreservesLimitsOfShape (Discrete J) (rowZeroOnCompleteSegalSpaces.{u} ⋙ I) := by
    change PreservesLimitsOfShape (Discrete J)
      (ObjectProperty.ι IsCompleteSegalSpaceSpec.{u} ⋙ rowZero)
    infer_instance
  exact preservesLimitsOfShape_of_reflects_of_preserves rowZeroOnCompleteSegalSpaces I

set_option backward.isDefEq.respectTransparency false in
/-- The two canonical product comparisons recover the original quasicategory
product via the natural zero-row isomorphism. -/
theorem coherentNerveOnQCatCompRowZeroIso_prodComparison (A B : SSet.QCat.{u}) :
    let N := coherentNerveOnQCat.{u}
    let Z := rowZeroOnCompleteSegalSpaces.{u}
    let e := coherentNerveOnQCatCompRowZeroIso.{u}
    Z.map (prodComparison N A B) ≫ prodComparison Z (N.obj A) (N.obj B) ≫
      prod.map (e.hom.app A) (e.hom.app B) = e.hom.app (A ⨯ B) := by
  intro N Z e
  apply prod.hom_ext
  · erw [Category.assoc, Category.assoc, prod.map_fst, prodComparison_fst_assoc,
      ← Z.map_comp_assoc, prodComparison_fst]
    exact e.hom.naturality (prod.fst : A ⨯ B ⟶ A)
  · erw [Category.assoc, Category.assoc, prod.map_snd, prodComparison_snd_assoc,
      ← Z.map_comp_assoc, prodComparison_snd]
    exact e.hom.naturality (prod.snd : A ⨯ B ⟶ B)

example : IsIso (terminalComparison coherentNerveOnQCat.{u}) := inferInstance

example : IsIso (terminalComparison rowZeroOnCompleteSegalSpaces.{u}) := inferInstance

-- Both comparisons are invertible on a product of distinct directed nerves,
-- and each comparison commutes with the corresponding product projections.
example :
    let A : SSet.QCat.{0} := ⟨CategoryTheory.nerve (Fin 2), inferInstance⟩
    let B : SSet.QCat.{0} := ⟨CategoryTheory.nerve (Fin 3), inferInstance⟩
    let N := coherentNerveOnQCat.{0}
    let Z := rowZeroOnCompleteSegalSpaces.{0}
    IsIso (prodComparison N A B) ∧ IsIso (prodComparison Z (N.obj A) (N.obj B)) ∧
      prodComparison N A B ≫ prod.fst = N.map prod.fst ∧
      prodComparison N A B ≫ prod.snd = N.map prod.snd ∧
      prodComparison Z (N.obj A) (N.obj B) ≫ prod.fst = Z.map prod.fst ∧
      prodComparison Z (N.obj A) (N.obj B) ≫ prod.snd = Z.map prod.snd := by
  intro A B N Z
  exact ⟨inferInstance, inferInstance, prodComparison_fst N A B, prodComparison_snd N A B,
    prodComparison_fst Z (N.obj A) (N.obj B), prodComparison_snd Z (N.obj A) (N.obj B)⟩

end LeanFormalizations.CompleteSegalSpaces
