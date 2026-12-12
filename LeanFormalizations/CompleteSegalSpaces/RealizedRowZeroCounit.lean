module

public import LeanFormalizations.CompleteSegalSpaces.CoherentRealizationCoreLifting
public import LeanFormalizations.CompleteSegalSpaces.ReedyLiftIteration
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.PushoutProduct

import LeanFormalizations.CompleteSegalSpaces.CoherentNerveFibrant
import LeanFormalizations.CompleteSegalSpaces.CoherentRealizationProjection
import LeanFormalizations.CompleteSegalSpaces.Products
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.CategoryTheory.LiftingProperties.PushoutProduct
import Mathlib.CategoryTheory.MorphismProperty.LiftingProperty

/-!
# Categorical equivalence of the realized row-zero counit

The vertical discretization counit of a Reedy fibrant simplicial space is
categorical anodyne on horizontal columns. Take its pushout product with
a vertically discrete simplicial monomorphism and lift into a coherent
nerve by applying the Reedy argument in the vertical index. The mapping
space comparison identifies the resulting lifting test with restriction
along the coherently realized counit.

See Riehl–Verity, *Elements of ∞-Category Theory*, C.5.5–6 and E.2.2–3.
-/

@[expose] public section

open CategoryTheory Functor Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite
open scoped Simplicial LeanFormalizations.CompleteSegalSpaces

universe u

namespace LeanFormalizations.CompleteSegalSpaces

variable {X Y K L : BisimplicialSet.{u}} {A B : SSet.{u}}

/-- The evaluation of a bisimplicial pushout product in one vertical
degree. Its structure map is the evaluation of the original structure map. -/
noncomputable def horizontalColumnPushoutObjObj {i : X ⟶ Y} {j : K ⟶ L}
    (s : (curriedTensor BisimplicialSet.{u}).PushoutObjObj i j) (n : ℕ) :
    (curriedTensor SSet).PushoutObjObj ((horizontalColumnFunctor n).map i)
      ((horizontalColumnFunctor n).map j) where
  pt := (horizontalColumnFunctor n).obj s.pt
  inl := (horizontalColumnFunctor n).map s.inl
  inr := (horizontalColumnFunctor n).map s.inr
  isPushout := (horizontalColumnFunctor.{u} n).map_isPushout s.isPushout
  ι := (horizontalColumnFunctor n).map s.ι
  inl_ι := ((horizontalColumnFunctor n).map_comp s.inl s.ι).symm.trans
    (congrArg (horizontalColumnFunctor n).map s.inl_ι)
  inr_ι := ((horizontalColumnFunctor n).map_comp s.inr s.ι).symm.trans
    (congrArg (horizontalColumnFunctor n).map s.inr_ι)

/-- A pushout product with a vertically discrete simplicial monomorphism
preserves categorical anodyneness on every horizontal column. -/
theorem categoricalAnodyneExtensions_horizontalColumn_pushoutProduct
    {i : X ⟶ Y}
    (hi : ∀ n, SSet.categoricalAnodyneExtensions ((horizontalColumnFunctor n).map i))
    (j : A ⟶ B) [Mono j] (n : ℕ) :
    SSet.categoricalAnodyneExtensions ((horizontalColumnFunctor n).map
      (Arrow.mk i □ Arrow.mk (verticallyDiscrete.map j)).hom) := by
  let s := PushoutObjObj.ofHasPushout (curriedTensor BisimplicialSet.{u}) i
    (verticallyDiscrete.map j)
  let : Mono ((horizontalColumnFunctor n).map i) := (hi n).1
  let : Mono ((horizontalColumnFunctor n).map (verticallyDiscrete.map j)) := ‹Mono j›
  exact SSet.categoricalAnodyneExtensions_pushoutObjObjι (horizontalColumnPushoutObjObj s n)
    (.inl (hi n).2)

/-- For a terminal target, the relative matching map is a categorical
fibration whenever the absolute matching map is. -/
theorem categoricalFibrations_relativeMatchingMap_of_isTerminal {T : BisimplicialSet.{u}}
    (hT : IsTerminal T) (p : X ⟶ T) (n : ℕ)
    (h : SSet.categoricalFibrations (matchingMap X n)) :
    SSet.categoricalFibrations (relativeMatchingMap p n) := by
  let : IsIso (matchingMap T n) := isIso_of_isTerminal
    (hT.isTerminalObj ((evaluation SimplexCategoryᵒᵖ SSet).obj (op ⦋n⦌)) T)
    (hT.isTerminalObj (horizontalWeightedLimitFunctor ∂Δ[n]) T) _
  let π := pullback.fst (horizontalWeightedLimitMap p ∂Δ[n]) (matchingMap T n)
  let e : Arrow.mk (relativeMatchingMap p n) ≅ Arrow.mk (matchingMap X n) :=
    Arrow.isoMk (Iso.refl _) (asIso π) (by
      change 𝟙 _ ≫ matchingMap X n = relativeMatchingMap p n ≫ π
      rw [Category.id_comp, relativeMatchingMap, pullback.lift_fst])
  exact (SSet.categoricalFibrations.arrow_mk_iso_iff e).2 h

/-- A map categorical anodyne on horizontal columns lifts into every
simplicial space with categorical fibrations as transposed matching maps. -/
theorem hasLiftingProperty_terminal_of_horizontalColumn
    {i : X ⟶ Y} {Z : BisimplicialSet.{u}}
    (hi : ∀ n, SSet.categoricalAnodyneExtensions ((horizontalColumnFunctor n).map i))
    (hZ : ∀ n, SSet.categoricalFibrations (matchingMap (transposeSimplicialSpace Z) n)) :
    HasLiftingProperty i (terminal.from Z) := by
  let F := (Functor.flipping (C := SimplexCategoryᵒᵖ) (D := SimplexCategoryᵒᵖ)
    (E := Type u)).functor
  apply (F.hasLiftingProperty_iff_of_isEquivalence _ _).1
  apply hasLiftingProperty_of_categoricalAnodyneExtensions_relativeMatching hi
  intro n
  exact categoricalFibrations_relativeMatchingMap_of_isTerminal
    (terminalIsTerminal.isTerminalObj F _) _ n (hZ n)

/-- Every map categorical anodyne on horizontal columns lifts against
the terminal projection of the coherent nerve of a quasicategory. -/
theorem hasLiftingProperty_terminal_coherentNerve_of_horizontalColumn
    {i : X ⟶ Y}
    (hi : ∀ n, SSet.categoricalAnodyneExtensions ((horizontalColumnFunctor n).map i))
    (Q : SSet.{u}) [Q.Quasicategory] :
    HasLiftingProperty i (terminal.from (coherentNerve.obj Q)) :=
  hasLiftingProperty_terminal_of_horizontalColumn hi
    (categoricalFibrations_matchingMap_transpose_coherentNerve Q)

/-- The pushout-product and vertical-discreteness adjunctions express
lifting into the zero row of restriction as a bisimplicial lifting test. -/
theorem hasLiftingProperty_pushoutProduct_verticallyDiscrete_iff_rowZero_pre
    (i : X ⟶ Y) (j : A ⟶ B) (Z : BisimplicialSet.{u}) :
    HasLiftingProperty (Arrow.mk i □ Arrow.mk (verticallyDiscrete.map j)).hom (terminal.from Z) ↔
      HasLiftingProperty j (rowZero.map ((pre i).app Z)) :=
  (MonoidalCategory.Arrow.PushoutProduct.hasLiftingProperty_mk_isTerminal_iff
    (f := i) (g := verticallyDiscrete.map j) (X := Z) terminalIsTerminal).trans
    (verticallyDiscreteAdjRowZero.hasLiftingProperty_iff j _)

/-- The two adjunctions identify the actual pushout-product lifting
problem with restriction along the realized map on full function spaces. -/
theorem hasLiftingProperty_pushoutProduct_verticallyDiscrete_iff_pre_realization
    (i : X ⟶ Y) (j : A ⟶ B) (Q : SSet.{u}) :
    HasLiftingProperty (Arrow.mk i □ Arrow.mk (verticallyDiscrete.map j)).hom
        (terminal.from (coherentNerve.obj Q)) ↔
      HasLiftingProperty j ((pre (coherentNerveRealization.map i)).app Q) := by
  let e : Arrow.mk (rowZero.map ((pre i).app (coherentNerve.obj Q))) ≅
      Arrow.mk ((pre (coherentNerveRealization.map i)).app Q) :=
    Arrow.isoMk ((coherentNerveMappingSpaceIso Y).app Q) ((coherentNerveMappingSpaceIso X).app Q)
      (NatTrans.congr_app (coherentNerveMappingSpaceIso_natural_source i) Q).symm
  exact (hasLiftingProperty_pushoutProduct_verticallyDiscrete_iff_rowZero_pre i j
    (coherentNerve.obj Q)).trans (HasLiftingProperty.iff_of_arrow_iso_right j e)

/-- If the horizontal columns are categorical anodyne, restriction along
the realized map on function spaces into a quasicategory has the right
lifting property against every simplicial monomorphism. -/
theorem rlp_monomorphisms_pre_coherentNerveRealization_of_horizontalColumn
    {i : X ⟶ Y}
    (hi : ∀ n, SSet.categoricalAnodyneExtensions ((horizontalColumnFunctor n).map i))
    (Q : SSet.{u}) [Q.Quasicategory] :
    (monomorphisms SSet).rlp ((pre (coherentNerveRealization.map i)).app Q) := by
  intro A B j hj
  let : Mono j := hj
  apply (hasLiftingProperty_pushoutProduct_verticallyDiscrete_iff_pre_realization i j Q).1
  exact hasLiftingProperty_terminal_coherentNerve_of_horizontalColumn
    (categoricalAnodyneExtensions_horizontalColumn_pushoutProduct hi j) Q

/-- For a Reedy fibrant source, restriction along the realized counit on
function spaces into a quasicategory lifts every simplicial monomorphism. -/
theorem rlp_monomorphisms_pre_realizedVerticallyDiscreteCounit
    (hX : IsReedyFibrant X) (Q : SSet.{u}) [Q.Quasicategory] :
    (monomorphisms SSet).rlp
      ((pre (coherentNerveRealization.map (verticallyDiscreteAdjRowZero.counit.app X))).app Q) :=
  rlp_monomorphisms_pre_coherentNerveRealization_of_horizontalColumn
    (categoricalAnodyneExtensions_horizontalColumn_verticallyDiscreteCounit hX) Q

/-- Coherent realization sends the vertical-discreteness counit at any
Reedy fibrant simplicial space to a categorical equivalence. -/
theorem realizedVerticallyDiscreteCounit_categoricalEquivalence (hX : IsReedyFibrant X) :
    SSet.categoricalEquivalences
      (coherentNerveRealization.map (verticallyDiscreteAdjRowZero.counit.app X)) := by
  let := mono_realizedVerticallyDiscreteCounit X
  exact (SSet.categoricalEquivalences_iff_rlp_monomorphisms_pre _).2
    (rlp_monomorphisms_pre_realizedVerticallyDiscreteCounit hX)

attribute [local instance high + 1] nativeNerveQCatEnrichedCategory

/-- Zero row induces a categorical equivalence on each native simplicial
hom from a complete Segal space to a coherent nerve. -/
theorem rowZeroNative_hom_categoricalEquivalence_into_coherentNerve
    (X : CompleteSegalSpace.{u}) (B : SSet.QCat.{u}) :
    SSet.categoricalEquivalences
      (rowZeroNativeEnrichedFunctor.map X (coherentNerveNativeEnrichedFunctor.obj B)) :=
  (realizedVerticallyDiscreteCounit_categoricalEquivalence_iff_native_homs X).1
    (realizedVerticallyDiscreteCounit_categoricalEquivalence X.property.1.1) B

-- In the coherent nerve of the two-object codiscrete groupoid the
-- vertical edge given by the second projection has distinct endpoints.
-- Test the triangle boundary and the empty boundary into the walking arrow.
set_option backward.isDefEq.respectTransparency false in
example :
    let G := ordinalGroupoidNerve.{0}.obj ⦋1⦌
    let X := coherentNerve.obj G
    let Q := nerve (Fin 2)
    let i := verticallyDiscreteAdjRowZero.counit.app X
    let j := (SSet.boundary.{0} 2).ι
    let r := (pre (coherentNerveRealization.map i)).app Q
    ¬ IsIso i ∧ SSet.categoricalEquivalences (coherentNerveRealization.map i) ∧
      HasLiftingProperty (Arrow.mk i □ Arrow.mk (verticallyDiscrete.map j)).hom
        (terminal.from (coherentNerve.obj Q)) ∧
      HasLiftingProperty j r ∧ HasLiftingProperty (SSet.boundary 0).ι r := by
  intro G X Q i j r
  let : G.Quasicategory :=
    inferInstanceAs (SSet.Quasicategory (nerve (Codiscrete (ULift.{0} (Fin 2)))))
  have hX : IsReedyFibrant X := coherentNerve_isReedyFibrant_of_quasicategory G
  have h := hasLiftingProperty_terminal_coherentNerve_of_horizontalColumn
    (categoricalAnodyneExtensions_horizontalColumn_pushoutProduct
      (categoricalAnodyneExtensions_horizontalColumn_verticallyDiscreteCounit hX) j) Q
  refine ⟨?_, realizedVerticallyDiscreteCounit_categoricalEquivalence hX, h,
    (hasLiftingProperty_pushoutProduct_verticallyDiscrete_iff_pre_realization i j Q).1 h,
    rlp_monomorphisms_pre_realizedVerticallyDiscreteCounit hX Q _ inferInstance⟩
  intro hi
  let v₀ := SimplexCategory.const ⦋0⦌ ⦋1⦌ 0
  let v₁ := SimplexCategory.const ⦋0⦌ ⦋1⦌ 1
  have hv : (transposeSimplicialSpace X).map v₀.op = (transposeSimplicialSpace X).map v₁.op :=
    (cancel_epi ((horizontalColumnFunctor 1).map i)).mp
      ((horizontalColumn_verticallyDiscreteCounit_comp_vertex X v₀).trans
        (horizontalColumn_verticallyDiscreteCounit_comp_vertex X v₁).symm)
  let x := (coherentNerveSimplexEquiv G ⦋0⦌ ⦋1⦌).symm (CartesianMonoidalCategory.snd _ _)
  have hx : (X.obj (op ⦋0⦌)).map v₀.op x = (X.obj (op ⦋0⦌)).map v₁.op x :=
    congrArg (fun g ↦ g.app (op ⦋0⦌) x) hv
  have he := congrArg (coherentNerveSimplexEquiv G ⦋0⦌ ⦋0⦌) hx
  dsimp only [X, x] at he
  rw [coherentNerveSimplexEquiv_vertical, coherentNerveSimplexEquiv_vertical,
    Equiv.apply_symm_apply] at he
  let a := SSet.stdSimplex.objEquiv.{0}.symm (𝟙 ⦋0⦌)
  let b : (ordinalGroupoidNerve.{0}.obj ⦋0⦌) _⦋0⦌ := Codiscrete.functor fun _ ↦ ULift.up 0
  have hxy := congrArg (fun f ↦ f.app (op ⦋0⦌) (a, b)) he
  exact (show (0 : Fin 2) ≠ 1 by decide)
    (congrArg (fun z : G _⦋0⦌ ↦ (z.obj 0).as.down) hxy)

end LeanFormalizations.CompleteSegalSpaces
