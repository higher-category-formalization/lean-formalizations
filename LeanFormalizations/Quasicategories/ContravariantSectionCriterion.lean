module

public import LeanFormalizations.Quasicategories.ContravariantSliceExistence
public import LeanFormalizations.Quasicategories.SectionSpacePostcomposition
public import LeanFormalizations.Quasicategories.KanQuillenSliceModel
import LeanFormalizations.Quasicategories.SectionSpaceFunctorOver
import LeanFormalizations.Quasicategories.SectionSpacePostcompositionFibration
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence
import Mathlib.AlgebraicTopology.ModelCategory.BrownLemma

/-!
# The section-space criterion for contravariant weak equivalences

Cisinski, *Higher Categories and Homotopical Algebra*, Theorem 4.1.16.
The constructed contravariant model detects weak equivalences of right
fibrations both on their vertex fibers and on their actual sections over
every diagram. Brown factorization applies because postcomposition on
sections preserves trivial fibrations with right-fibrant endpoints.
-/

public section

open CategoryTheory Limits MonoidalClosed MorphismProperty HomotopicalAlgebra SSet
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories.RightFibrationCategory.Contravariant

open PostcomposeFibration

private theorem pointSectionSpaceIso_naturality {X X' C : SSet.{u}}
    (p : X ⟶ C) (q : X' ⟶ C) (f : X ⟶ X') (hf : f ≫ q = p)
    (v : (Δ[0] : SSet.{u}) ⟶ C) :
    sectionSpacePostcompose p q f hf v ≫ (pointSectionSpaceIso q v).hom =
      (pointSectionSpaceIso p v).hom ≫ vertexFiberMap p q f hf v := by
  apply pullback.hom_ext
  · simp only [Category.assoc, pointSectionSpaceIso_hom_fst, vertexFiberMap,
      pullback.lift_fst]
    simp only [← Category.assoc, pointSectionSpaceIso_hom_fst]
    change (pullback.lift _ _ _ ≫ pullback.fst _ _) ≫ _ = _
    rw [pullback.lift_fst, Category.assoc, Category.assoc]
    exact congrArg (pullback.fst ((ihom Δ[0]).map p) (functionSpaceDiagramPoint v) ≫ ·)
      (pointCotensorNatIso.hom.naturality f)
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

private theorem vertexFiberHomotopyInverse_of_pointSection {X X' C : SSet.{u}}
    (p : X ⟶ C) (q : X' ⟶ C) (f : X ⟶ X') (hf : f ≫ q = p)
    (hp : rightFibrations p) (hq : rightFibrations q)
    (v : (Δ[0] : SSet.{u}) ⟶ C)
    (h : HasSimplicialHomotopyInverse (sectionSpacePostcompose p q f hf v)) :
    HasSimplicialHomotopyInverse (vertexFiberMap p q f hf v) := by
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  let := kanComplex_sectionSpace_right hp v
  let := kanComplex_sectionSpace_right hq v
  let := kanComplex_pullback_of_rightFibrations p hp v
  let := kanComplex_pullback_of_rightFibrations q hq v
  have : IsIso (toKanHomotopyCategory.map (sectionSpacePostcompose p q f hf v)) :=
    (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 h
  apply (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
  rw [← isIso_comp_left_iff (toKanHomotopyCategory.map (pointSectionSpaceIso p v).hom),
    ← Functor.map_comp, ← pointSectionSpaceIso_naturality p q f hf v, Functor.map_comp]
  infer_instance

private theorem trivialFibration_section_map_iso {A C : SSet.{u}} (g : A ⟶ C)
    {X Y : Over C} (f : X ⟶ Y) (hX : rightFibrations X.hom)
    (hY : rightFibrations Y.hom)
    (hf : letI := sliceModel C; trivialFibrations (Over C) f) :
    IsIso ((strictSectionSpaceFunctor g ⋙ toKanHomotopyCategory).map f) := by
  let := sliceModel C
  let := kanComplex_sectionSpace_right hX g
  let := kanComplex_sectionSpace_right hY g
  change IsIso (toKanHomotopyCategory.map (sectionSpacePostcompose X.hom Y.hom f.left f.w g))
  apply (isIso_toKanHomotopyCategory_map_iff_of_kan _).2
  apply hasSimplicialHomotopyInverse_of_rlp_monomorphisms
  exact rlp_monomorphisms_sectionSpacePostcompose X.hom Y.hom f.left f.w g
    (((sliceModel_spec C).trivialFibration_iff f).1 hf)

private theorem sectionSpaceHomotopyInverse_of_weakEquivalence {A C : SSet.{u}} (g : A ⟶ C)
    {X Y : Over C} (f : X ⟶ Y) (hX : rightFibrations X.hom)
    (hY : rightFibrations Y.hom) (hf : letI := sliceModel C; WeakEquivalence f) :
    HasSimplicialHomotopyInverse (sectionSpacePostcompose X.hom Y.hom f.left f.w g) := by
  let := sliceModel C
  have : IsFibrant X := ((sliceModel_spec C).fibrant X).2 hX
  have : IsFibrant Y := ((sliceModel_spec C).fibrant Y).2 hY
  let d : FibrantBrownFactorization f := Classical.arbitrary _
  have : Fibration d.p := (fibration_iff _).2 d.hp
  have hZ : rightFibrations d.Z.hom :=
    ((sliceModel_spec C).fibrant d.Z).1 (isFibrant_of_fibration d.p)
  let F := strictSectionSpaceFunctor g ⋙ toKanHomotopyCategory
  have : IsIso (F.map d.p) :=
    trivialFibration_section_map_iso g d.p hZ hY ((mem_trivialFibrations_iff _).2 ⟨‹_›, inferInstance⟩)
  have : IsIso (F.map d.r) :=
    trivialFibration_section_map_iso g d.r hZ hX ((mem_trivialFibrations_iff _).2 ⟨inferInstance, inferInstance⟩)
  have : IsIso (F.map d.i) :=
    IsIso.of_isIso_fac_right (by rw [← F.map_comp, d.i_r, F.map_id])
  have : IsIso (F.map f) := by rw [← d.fac, F.map_comp]; infer_instance
  let := kanComplex_sectionSpace_right hX g
  let := kanComplex_sectionSpace_right hY g
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
    (show IsIso (F.map f) from inferInstance)

/-- A weak equivalence between right fibrations induces an actual simplicial
homotopy equivalence on sections over every diagram, and these maps detect it. -/
theorem weakEquivalence_iff_sectionSpaceHomotopyInverse
    {C : SSet.{u}} {X Y : RightFibrationCategory C} (f : X ⟶ Y) :
    letI := sliceModel C
    WeakEquivalence f.hom ↔ ∀ ⦃A : SSet.{u}⦄ (g : A ⟶ C),
      HasSimplicialHomotopyInverse
        (sectionSpacePostcompose X.obj.hom Y.obj.hom f.hom.left f.hom.w g) := by
  let := sliceModel C
  constructor
  · intro hf A g
    exact sectionSpaceHomotopyInverse_of_weakEquivalence g f.hom X.property Y.property hf
  · intro hs
    apply ((sliceModel_spec C).weakEquivalence_iff_pointwise f).2
    intro v
    exact vertexFiberHomotopyInverse_of_pointSection X.obj.hom Y.obj.hom f.hom.left
      f.hom.w X.property Y.property v (hs v)

/-- Cisinski 4.1.16, clause (i) iff clause (iii). The section spaces are
Kan complexes, so the right-hand condition uses weak homotopy equivalences
for the actual postcomposition maps. The equivalence with clause (ii) is
`IsContravariantModel.weakEquivalence_iff_pointwise` for the same model. -/
theorem weakEquivalence_iff_sectionSpaceWeakHomotopyEquivalences
    {C : SSet.{u}} {X Y : RightFibrationCategory C} (f : X ⟶ Y) :
    letI := sliceModel C
    WeakEquivalence f.hom ↔ ∀ ⦃A : SSet.{u}⦄ (g : A ⟶ C),
      KanQuillen.weakHomotopyEquivalences
        (sectionSpacePostcompose X.obj.hom Y.obj.hom f.hom.left f.hom.w g) := by
  rw [weakEquivalence_iff_sectionSpaceHomotopyInverse f]
  have h {A : SSet.{u}} (g : A ⟶ C) :
      KanQuillen.weakHomotopyEquivalences
        (sectionSpacePostcompose X.obj.hom Y.obj.hom f.hom.left f.hom.w g) ↔
      HasSimplicialHomotopyInverse
        (sectionSpacePostcompose X.obj.hom Y.obj.hom f.hom.left f.hom.w g) := by
    let := kanComplex_sectionSpace_right X.property g
    let := kanComplex_sectionSpace_right Y.property g
    exact isIso_toKanHomotopyCategory_map_iff_of_kan _
  exact ⟨fun hh _ g ↦ (h g).2 (hh g), fun hw _ g ↦ (h g).1 (hw g)⟩

end LeanFormalizations.Quasicategories.RightFibrationCategory.Contravariant
