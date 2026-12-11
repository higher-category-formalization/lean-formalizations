module

public import LeanFormalizations.Quasicategories.PointYonedaNaturality
public import LeanFormalizations.Quasicategories.OvercategoryRightFibration
public import LeanFormalizations.Quasicategories.UndercategoryLeftFibration
public import LeanFormalizations.Quasicategories.MappingSpacesKan
public import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence

/-!
# Mapping spaces of strict representable fibrations

The section space for a pair of point overcategories is the
simplicial set of maps of their representable right fibrations over
the common base. Evaluating at the identity gives the actual right
mapping simplicial set. For point undercategories, the corresponding
evaluation gives the left mapping simplicial set with the
covariant variance.

Both evaluations are trivial Kan fibrations and define
isomorphisms in the Kan homotopy category.

The section-lifting argument uses the
[right-anodyne restriction in HTT §4.1.1](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap4sec1-cofinal.tex#L51-L54).
This is the mapping-space comparison for strict representables associated
with [HTT §5.1.3](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap5sec1-presheaves.tex#L202-L222)
and Cisinski, *Higher Categories and Homotopical Algebra*, Chapter 5.
-/

public section

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.Quasicategories

/-- The simplicial set of maps between the strict representable
right fibrations, over the common base. -/
noncomputable abbrev representableRightMapSpace {C : SSet.{u}} (x y : C _⦋0⦌) : SSet.{u} :=
  sectionSpace (leftJoinExtensionsProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C))
    (leftJoinExtensionsProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C))

/-- Yoneda evaluation between strict representable right fibrations lands
in the existing actual right mapping simplicial set. -/
noncomputable abbrev representableRightMapEvaluation {C : SSet.{u}} (x y : C _⦋0⦌) :
    representableRightMapSpace x y ⟶ rightMappingSpace x y :=
  pointOvercategorySectionEvaluation (leftJoinExtensionsProjection (SSet.const y : Δ[0] ⟶ C)) x

/-- On representable right fibrations, Yoneda evaluation is a trivial Kan fibration. -/
theorem rlp_monomorphisms_representableRightMapEvaluation {C : SSet.{u}} [C.Quasicategory]
    (x y : C _⦋0⦌) : (monomorphisms SSet.{u}).rlp (representableRightMapEvaluation x y) :=
  rlp_monomorphisms_pointOvercategorySectionEvaluation _
    (rightFibrations_leftJoinExtensionsProjection _) _

/-- The equivalence on maps between strict representable right fibrations
is an isomorphism in the Kan homotopy category. -/
theorem isIso_representableRightMapEvaluation_classOf {C : SSet.{u}} [C.Quasicategory]
    (x y : C _⦋0⦌) :
    let M : KanHomotopyCategory.{u} := ⟨rightMappingSpace x y, rightMappingSpace_kanComplex x y⟩
    let e := representableRightMapEvaluation x y
    let _ : Fibration e := (fibration_iff e).2
      (fun _ _ i hi ↦
        rlp_monomorphisms_representableRightMapEvaluation x y i
          (SSet.modelCategoryQuillen.J_le_monomorphisms _ hi))
    let : M.obj.KanComplex := M.isKan
    let A : KanHomotopyCategory.{u} := ⟨representableRightMapSpace x y, isFibrant_of_fibration e⟩
    IsIso (KanHomotopyCategory.classOf (X := A) (Y := M) e) := by
  dsimp only
  exact (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse _).2
    (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ (rlp_monomorphisms_representableRightMapEvaluation x y))

/-- The simplicial set of maps from the left representable at the target
to the left representable at the source, over the common base. -/
noncomputable abbrev representableLeftMapSpace {C : SSet.{u}} (x y : C _⦋0⦌) : SSet.{u} :=
  sectionSpace (joinExtensionsProjection (SSet.const x : (Δ[0] : SSet.{u}) ⟶ C))
    (joinExtensionsProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C))

/-- The covariant representables give evaluation into the actual left mapping space. -/
noncomputable abbrev representableLeftMapEvaluation {C : SSet.{u}} (x y : C _⦋0⦌) :
    representableLeftMapSpace x y ⟶ leftMappingSpace x y :=
  pointUndercategorySectionEvaluation (joinExtensionsProjection (SSet.const x : Δ[0] ⟶ C)) y

/-- On representable left fibrations, Yoneda evaluation is a trivial Kan fibration. -/
theorem rlp_monomorphisms_representableLeftMapEvaluation {C : SSet.{u}} [C.Quasicategory]
    (x y : C _⦋0⦌) : (monomorphisms SSet.{u}).rlp (representableLeftMapEvaluation x y) :=
  rlp_monomorphisms_pointUndercategorySectionEvaluation _
    (leftFibrations_joinExtensionsProjection _) _

/-- The equivalence on maps between strict representable left fibrations
is an isomorphism in the Kan homotopy category. -/
theorem isIso_representableLeftMapEvaluation_classOf {C : SSet.{u}} [C.Quasicategory]
    (x y : C _⦋0⦌) :
    let M : KanHomotopyCategory.{u} := ⟨leftMappingSpace x y, leftMappingSpace_kanComplex x y⟩
    let e := representableLeftMapEvaluation x y
    let _ : Fibration e := (fibration_iff e).2
      (fun _ _ i hi ↦
        rlp_monomorphisms_representableLeftMapEvaluation x y i
          (SSet.modelCategoryQuillen.J_le_monomorphisms _ hi))
    let : M.obj.KanComplex := M.isKan
    let A : KanHomotopyCategory.{u} := ⟨representableLeftMapSpace x y, isFibrant_of_fibration e⟩
    IsIso (KanHomotopyCategory.classOf (X := A) (Y := M) e) := by
  dsimp only
  exact (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse _).2
    (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ (rlp_monomorphisms_representableLeftMapEvaluation x y))

end LeanFormalizations.Quasicategories
