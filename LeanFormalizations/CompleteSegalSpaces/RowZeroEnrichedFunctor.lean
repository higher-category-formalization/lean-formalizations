module

public import LeanFormalizations.CompleteSegalSpaces.ModelEnrichedComparison

import LeanFormalizations.CompleteSegalSpaces.DiscreteExample
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.CategoryTheory.Monoidal.Closed.Functor

/-!
# The simplicially enriched zero-row functor

The ordinary zero-row functor on complete Segal spaces acts on mapping
simplicial sets by its canonical exponential comparison. The same
product comparisons define the enrichment and the exponential
comparison, so evaluation identifies their unit and composition laws.
This is the enriched zero-row comparison in Riehl–Verity,
*Elements of ∞-Category Theory*, E.2.2(i).
-/

@[expose] public section

open CategoryTheory MonoidalCategory MonoidalClosed
open Functor.LaxMonoidal (ε μ)
open CartesianMonoidalCategory (prodComparison snd)
open scoped Simplicial LeanFormalizations.CompleteSegalSpaces

universe u

namespace LeanFormalizations.CompleteSegalSpaces

local instance : Limits.PreservesLimits rowZero.{u} :=
  verticallyDiscreteAdjRowZero.rightAdjoint_preservesLimits

private theorem rowZero_tensorator (X Y : BisimplicialSet.{u}) :
    μ rowZero X Y = inv (prodComparison rowZero X Y) := by
  rw [Functor.Monoidal.μ_of_cartesianMonoidalCategory]
  exact (Iso.inv_eq_inv _ (asIso (prodComparison rowZero X Y))).2
    (CartesianMonoidalCategory.prodComparisonIso_hom rowZero X Y)

/-- The exponential comparison of the actual zero-row functor on simplicial spaces. -/
noncomputable def rowZeroSimplicialHomMap (X Y : BisimplicialSet.{u}) :
    rowZero.obj ((ihom X).obj Y) ⟶ (ihom (rowZero.obj X)).obj (rowZero.obj Y) :=
  (expComparison rowZero X).app Y

private theorem uncurry_rowZeroSimplicialHomMap (X Y : BisimplicialSet.{u}) :
    uncurry (rowZeroSimplicialHomMap X Y) =
      μ rowZero X ((ihom X).obj Y) ≫ rowZero.map ((ihom.ev X).app Y) := by
  rw [rowZeroSimplicialHomMap, uncurry_expComparison, rowZero_tensorator]

private theorem uncurry_rowZero_map {X Y W : BisimplicialSet.{u}}
    (f : W ⟶ (ihom X).obj Y) :
    uncurry (rowZero.map f ≫ rowZeroSimplicialHomMap X Y) =
      μ rowZero X W ≫ rowZero.map (uncurry f) := by
  rw [uncurry_natural_left, uncurry_rowZeroSimplicialHomMap,
    Functor.LaxMonoidal.μ_natural_right_assoc, ← rowZero.map_comp, ← uncurry_eq]

private theorem rowZeroSimplicialHomMap_curry' {X Y : BisimplicialSet.{u}} (f : X ⟶ Y) :
    ε rowZero ≫ rowZero.map (curry' f) ≫ rowZeroSimplicialHomMap X Y = curry' (rowZero.map f) := by
  apply uncurry'_injective
  rw [uncurry'_curry']
  change (ρ_ (rowZero.obj X)).inv ≫ uncurry (_ ≫ _ ≫ rowZeroSimplicialHomMap X Y) = _
  rw [uncurry_natural_left, uncurry_rowZero_map,
    Functor.LaxMonoidal.right_unitality_inv_assoc, ← rowZero.map_comp]
  change rowZero.map (uncurry' (curry' f)) = _
  rw [uncurry'_curry']

private theorem uncurry_tensorHom_comp {X Y Z P Q : SSet.{u}}
    (f : P ⟶ (ihom X).obj Y) (g : Q ⟶ (ihom Y).obj Z) :
    uncurry ((f ⊗ₘ g) ≫ MonoidalClosed.comp X Y Z) =
      (α_ X P Q).inv ≫ uncurry f ▷ Q ≫ uncurry g := by
  rw [uncurry_natural_left, comp_eq, uncurry_curry, compTranspose_eq,
    ← id_tensorHom, associator_inv_naturality_assoc, id_tensorHom, tensorHom_def_assoc,
    whisker_exchange_assoc, ← comp_whiskerRight_assoc, ← uncurry_eq]
  change (α_ X P Q).inv ≫ uncurry f ▷ Q ≫ Y ◁ g ≫ (ihom.ev Y).app Z = _
  rw [← uncurry_eq]

private theorem rowZeroSimplicialHomMap_comp (X Y Z : BisimplicialSet.{u}) :
    (μ rowZero ((ihom X).obj Y) ((ihom Y).obj Z) ≫
        rowZero.map (MonoidalClosed.comp X Y Z)) ≫ rowZeroSimplicialHomMap X Z =
      (rowZeroSimplicialHomMap X Y ⊗ₘ rowZeroSimplicialHomMap Y Z) ≫
        MonoidalClosed.comp (rowZero.obj X) (rowZero.obj Y) (rowZero.obj Z) := by
  apply uncurry_injective
  rw [Category.assoc, uncurry_natural_left, uncurry_rowZero_map, uncurry_tensorHom_comp]
  conv_lhs =>
    rw [comp_eq, uncurry_curry, compTranspose_eq]
  simp only [Functor.map_comp]
  rw [Functor.LaxMonoidal.associativity_inv_assoc, ← Functor.LaxMonoidal.μ_natural_left_assoc,
    ← comp_whiskerRight_assoc, ← uncurry_rowZeroSimplicialHomMap]
  let P := rowZero.obj ((ihom X).obj Y)
  let Q := rowZero.obj ((ihom Y).obj Z)
  change (α_ (rowZero.obj X) P Q).inv ≫ uncurry (rowZeroSimplicialHomMap X Y) ▷ Q ≫
    μ rowZero Y ((ihom Y).obj Z) ≫ rowZero.map ((ihom.ev Y).app Z) = _
  rw [← uncurry_rowZeroSimplicialHomMap]

set_option backward.isDefEq.respectTransparency false in
/-- The zero-row comparison from complete Segal spaces to quasicategories,
with its canonical action on all simplicial mapping spaces. -/
noncomputable def rowZeroOnCompleteSegalSpacesEnrichedFunctor :
    EnrichedFunctor SSet.{u} CompleteSegalSpace.{u} SSet.QCat.{u} where
  obj := rowZeroOnCompleteSegalSpaces.obj
  map X Y := rowZeroSimplicialHomMap X.obj Y.obj
  map_id X := by
    change (ε rowZero ≫ rowZero.map (MonoidalClosed.id X.obj)) ≫ rowZeroSimplicialHomMap X.obj X.obj =
      MonoidalClosed.id (rowZero.obj X.obj)
    rw [Category.assoc, ← curry'_id X.obj, rowZeroSimplicialHomMap_curry', rowZero.map_id, curry'_id]
  map_comp X Y Z := by exact rowZeroSimplicialHomMap_comp X.obj Y.obj Z.obj

set_option backward.isDefEq.respectTransparency false in
/-- The canonical enriched comparison acts on vertices by the ordinary zero-row functor. -/
theorem rowZeroOnCompleteSegalSpacesEnrichedFunctor_map_vertex
    {X Y : CompleteSegalSpace.{u}} (f : X ⟶ Y) :
    eHomEquiv SSet f ≫ rowZeroOnCompleteSegalSpacesEnrichedFunctor.map X Y =
      eHomEquiv SSet (rowZeroOnCompleteSegalSpaces.map f) := by
  change rowZeroUnitHomEquiv _ (curry' f.hom) ≫ rowZeroSimplicialHomMap X.obj Y.obj =
    curry' (rowZero.map f.hom)
  rw [rowZeroUnitHomEquiv_apply, Category.assoc, rowZeroSimplicialHomMap_curry']

-- The family that traces the walking arrow is recovered by evaluation in the
-- zero row, uniformly in the argument from the source.
set_option backward.isDefEq.respectTransparency false in
example :
    let K := (Δ[1] : SSet.{u})
    let B : SSet.QCat.{u} := ⟨nerve (ULift.{u} (Fin 2)), inferInstance⟩
    let A := coherentNerveOnQCat.obj B
    let z : K ⟶ rowZero.obj A.obj :=
      (SSet.stdSimplex.isoNerve.{u} 1).hom ≫ (coherentNerveOnQCatCompRowZeroIso.app B).inv.hom
    let d := verticallyDiscrete.obj K
    let a := verticallyDiscreteAdjRowZero.{u}
    let g : d ⟶ A.obj := (a.homEquiv K A.obj).symm z
    let v := a.homEquiv K ((ihom A.obj).obj A.obj) (curry (snd A.obj d ≫ g))
    uncurry (v ≫ rowZeroOnCompleteSegalSpacesEnrichedFunctor.map A A) =
      snd (rowZero.obj A.obj) K ≫ z := by
  intro K B A z d a g v
  change uncurry (a.homEquiv K _ (curry (snd A.obj d ≫ g)) ≫ rowZeroSimplicialHomMap A.obj A.obj) = _
  rw [Adjunction.homEquiv_unit, Category.assoc, uncurry_natural_left, uncurry_rowZero_map,
    uncurry_curry, rowZero.map_comp, rowZero_tensorator]
  rw [← Category.assoc (inv (prodComparison rowZero A.obj d)),
    CartesianMonoidalCategory.inv_prodComparison_map_snd]
  have hProjection : rowZero.obj A.obj ◁ a.unit.app K ≫ snd (rowZero.obj A.obj) (rowZero.obj d) =
      snd (rowZero.obj A.obj) K ≫ a.unit.app K :=
    CartesianMonoidalCategory.whiskerLeft_snd (rowZero.obj A.obj) (a.unit.app K)
  rw [← Category.assoc, hProjection, Category.assoc]
  change snd (rowZero.obj A.obj) K ≫
    (a.unit.app K ≫ rowZero.map ((a.homEquiv K A.obj).symm z)) = _
  rw [← Adjunction.homEquiv_unit, Equiv.apply_symm_apply]

-- A vertex represented by the nonidentity flip is sent to the ordinary
-- zero-row map of that flip.
example :
    let X : CompleteSegalSpace.{0} :=
      ⟨constantDiscrete Bool, isCompleteSegalSpaceSpec_constantDiscrete _⟩
    let f : X ⟶ X := ObjectProperty.homMk
      ((SimplicialObject.const SSet.{0}).map ((SimplicialObject.const (Type 0)).map (↾Bool.not : Bool ⟶ Bool)))
    f ≠ 𝟙 X ∧
      eHomEquiv SSet f ≫ rowZeroOnCompleteSegalSpacesEnrichedFunctor.map X X =
        eHomEquiv SSet (rowZeroOnCompleteSegalSpaces.map f) := by
  intro X f
  refine ⟨?_, rowZeroOnCompleteSegalSpacesEnrichedFunctor_map_vertex f⟩
  intro h
  exact (by decide : true ≠ false) (congrArg (fun k : X ⟶ X =>
    ((k.hom.app (Opposite.op ⦋0⦌)).app (Opposite.op ⦋0⦌)) false) h)

end LeanFormalizations.CompleteSegalSpaces
