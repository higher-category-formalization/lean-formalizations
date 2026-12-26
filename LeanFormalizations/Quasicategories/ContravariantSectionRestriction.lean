module

public import LeanFormalizations.Quasicategories.CofinalComposition
public import LeanFormalizations.Quasicategories.ContravariantSliceExistence
public import LeanFormalizations.Quasicategories.SectionSpaceLimits

/-!
# Homotopy invariance of restriction in the contravariant slice

[Cisinski Proposition 4.1.14, pp. 141–142](https://cisinski.app.uni-regensburg.de/CatLR.pdf#page=157)
uses restriction of strict section spaces along a weak equivalence of shapes.
The induced map is in the contravariant direction (Hub #1908).

Replace the target shape by a right-fibrant one. The replacement map and its
composite with the original map are right cofinal, so restriction along both
is invertible in the Kan homotopy category. The section functor preserves
their factorization, which gives the comparison for the original map.
-/

public section

open CategoryTheory HomotopicalAlgebra MorphismProperty Opposite

universe u

namespace LeanFormalizations.Quasicategories.RightFibrationCategory.Contravariant

open SSet

variable {S G : SSet.{u}} {q : G ⟶ S}

private theorem isIso_sectionRestriction_of_isRightCofinal {A B : Over S}
    (f : A ⟶ B) (hf : IsRightCofinal f.left) (hq : rightFibrations q) :
    IsIso ((sectionSpaceFunctor q ⋙ toKanHomotopyCategory).map f.op) := by
  let := kanComplex_sectionSpace_right hq B.hom
  let := kanComplex_sectionSpace_right hq (f.left ≫ B.hom)
  have : IsIso (toKanHomotopyCategory.map (sectionSpaceRestriction f.left q B.hom)) :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan _).2
      (hf.hasSimplicialHomotopyInverse_restriction hq B.hom)
  change IsIso (toKanHomotopyCategory.map
    (sectionSpaceRestriction f.left q B.hom ≫ eqToHom (congrArg (sectionSpace q) (Over.w f))))
  rw [Functor.map_comp]
  infer_instance

/-- A weak equivalence of slice objects induces a homotopy equivalence on
the actual Kan complexes of sections into any right fibration over that base.
Restriction is from sections over the target to sections over the source. -/
theorem hasSimplicialHomotopyInverse_sectionSpaceFunctor_map_of_weakEquivalence
    {A B : Over S} (f : A ⟶ B) (hq : rightFibrations q)
    (hf : letI := sliceModel S; WeakEquivalence f) :
    HasSimplicialHomotopyInverse ((sectionSpaceFunctor q).map f.op) := by
  let := sliceModel S
  let spec := sliceModel_spec S
  let j := (rightReplacementUnit S).app B
  have hj : rightAnodyneExtensions j.left := rightAnodyne_rightReplacementUnit S B
  have : WeakEquivalence j := (weakEquivalence_iff _).2 (spec.rightAnodyne_le _ hj)
  have hB := ((rightReplacement S).obj B).property
  have hfj : IsRightCofinal (f ≫ j).left :=
    (spec.weakEquivalence_iff_isRightCofinal (f ≫ j) hB).1 inferInstance
  let F := sectionSpaceFunctor q ⋙ toKanHomotopyCategory
  have : IsIso (F.map j.op) :=
    isIso_sectionRestriction_of_isRightCofinal j (isRightCofinal_of_rightAnodyne hj) hq
  have : IsIso (F.map j.op ≫ F.map f.op) := by
    rw [← F.map_comp, ← op_comp]
    exact isIso_sectionRestriction_of_isRightCofinal (f ≫ j) hfj hq
  let : ((sectionSpaceFunctor q).obj (op B)).KanComplex := kanComplex_sectionSpace_right hq B.hom
  let : ((sectionSpaceFunctor q).obj (op A)).KanComplex := kanComplex_sectionSpace_right hq A.hom
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
    (IsIso.of_isIso_comp_left (F.map j.op) (F.map f.op))

end LeanFormalizations.Quasicategories.RightFibrationCategory.Contravariant
