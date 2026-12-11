module

public import LeanFormalizations.CompleteSegalSpaces.CoherentRealizationProjection
public import LeanFormalizations.CompleteSegalSpaces.ModelComparison
public import LeanFormalizations.InfinityCosmos.QuasicategoryCotensor
public import Mathlib.CategoryTheory.ObjectProperty.ClosedUnderIsomorphisms

import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# Coherent nerve cotensors on the fibrant models

The canonical ambient comparison for coherent nerve cotensors restricts to
complete Segal spaces. Transport across an ambient isomorphism preserves
the lifting properties defining these spaces. This exhibits the comparison
on the models in Riehl–Verity, *Elements of ∞-Category Theory*, E.2.2(ii).
-/

@[expose] public section

open CategoryTheory Functor HomotopicalAlgebra Limits MonoidalClosed Opposite
open CartesianMonoidalCategory (fst)
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.CompleteSegalSpaces

/-- An isomorphism of simplicial spaces induces the corresponding isomorphism
of horizontal weighted limits. -/
def horizontalWeightedLimitIso {X Y : SimplicialObject SSet.{u}} (e : X ≅ Y) (K : SSet.{u}) :
    horizontalWeightedLimit X K ≅ horizontalWeightedLimit Y K where
  hom := horizontalWeightedLimitMap e.hom K
  inv := horizontalWeightedLimitMap e.inv K
  hom_inv_id := by
    ext d a
    let E := (evaluation SimplexCategoryᵒᵖ (Type u)).obj d
    change K ⟶ horizontalColumn X d at a
    change (a ≫ whiskerRight e.hom E) ≫ whiskerRight e.inv E = a
    rw [Category.assoc, ← whiskerRight_comp, Iso.hom_inv_id, whiskerRight_id', Category.comp_id]
  inv_hom_id := by
    ext d a
    let E := (evaluation SimplexCategoryᵒᵖ (Type u)).obj d
    change K ⟶ horizontalColumn Y d at a
    change (a ≫ whiskerRight e.inv E) ≫ whiskerRight e.hom E = a
    rw [Category.assoc, ← whiskerRight_comp, Iso.inv_hom_id, whiskerRight_id', Category.comp_id]

/-- Horizontal restriction is invariant as an arrow under an isomorphism of
its simplicial-space target. -/
def horizontalRestrictionArrowIso {X Y : SimplicialObject SSet.{u}} (e : X ≅ Y)
    {K L : SSet.{u}} (i : K ⟶ L) :
    Arrow.mk (horizontalRestriction X i) ≅ Arrow.mk (horizontalRestriction Y i) :=
  Arrow.isoMk (horizontalWeightedLimitIso e L) (horizontalWeightedLimitIso e K) (by
    ext d a
    exact (Category.assoc _ _ _).symm)

/-- The public complete Segal space predicate is invariant under ambient isomorphisms. -/
instance isCompleteSegalSpaceSpec_closedUnderIsomorphisms :
    ObjectProperty.IsClosedUnderIsomorphisms (IsCompleteSegalSpaceSpec.{u}) where
  of_iso {X Y} e hX := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro n
      let m : Arrow.mk (matchingMap X n) ≅ Arrow.mk (matchingMap Y n) :=
        Arrow.isoMk (e.app (op ⦋n⦌)) (horizontalWeightedLimitIso e ∂Δ[n])
          (matchingMap_natural e.hom n).symm
      exact (fibration_iff _).2 (((fibrations SSet).arrow_mk_iso_iff m).1
        ((fibration_iff _).1 (hX.1.1 n)))
    · intro n i h0 hn
      exact ((SSet.modelCategoryQuillen.I.rlp).arrow_mk_iso_iff
        (horizontalRestrictionArrowIso e Λ[n + 2, i].ι)).1 (hX.1.2 n i h0 hn)
    · exact ((SSet.modelCategoryQuillen.I.rlp).arrow_mk_iso_iff
        (horizontalRestrictionArrowIso e SSet.coherentIso.sourceInclusion)).1 hX.2

/-- Exponentiation by a simplicial set on Mathlib quasicategories. -/
def quasicategoryCotensorFunctor (K : SSet.{u}) : SSet.QCat.{u} ⥤ SSet.QCat.{u} :=
  ObjectProperty.lift SSet.Quasicategory (ObjectProperty.ι SSet.Quasicategory ⋙ ihom K)
    (fun A => (InfinityCosmos.SimplicialCotensor.quasicategory K A).obj.property)

/-- The actual horizontal cotensors of coherent nerves take values in complete Segal spaces. -/
noncomputable def coherentNerveCotensorOnQCat (K : SSet.{u}) :
    SSet.QCat.{u} ⥤ CompleteSegalSpace.{u} :=
  ObjectProperty.lift IsCompleteSegalSpaceSpec
    (ObjectProperty.ι SSet.Quasicategory ⋙ coherentNerve ⋙ ihom (verticallyDiscrete.obj K))
    fun A => ObjectProperty.prop_of_iso IsCompleteSegalSpaceSpec
      ((coherentNerveCotensorIso K).app A.obj).symm
      (coherentNerveOnQCat.obj ((quasicategoryCotensorFunctor K).obj A)).property

/-- The canonical coherent nerve cotensor comparison is a natural isomorphism
with values in the actual complete Segal space category. -/
noncomputable def coherentNerveOnQCatCotensorIso (K : SSet.{u}) :
    coherentNerveCotensorOnQCat K ≅ quasicategoryCotensorFunctor K ⋙ coherentNerveOnQCat :=
  NatIso.ofComponents
    (fun A => ObjectProperty.isoMk IsCompleteSegalSpaceSpec ((coherentNerveCotensorIso K).app A.obj))
    (fun {A B} f => by
      apply (ObjectProperty.ι IsCompleteSegalSpaceSpec).map_injective
      exact (coherentNerveCotensorIso K).hom.naturality f.hom)

/-- The lifted cotensor comparison uses the original ambient map. -/
theorem coherentNerveOnQCatCotensorIso_hom_app_hom (K : SSet.{u}) (A : SSet.QCat.{u}) :
    ((coherentNerveOnQCatCotensorIso K).hom.app A).hom =
      (coherentNerveCotensorIso K).hom.app A.obj := rfl

-- The walking arrow is a genuine weight. Postcomposition by the middle
-- coface sends the parameterized edge to the edge from vertex zero to two.
set_option backward.isDefEq.respectTransparency false in
example :
    let K := (Δ[1] : SSet.{u})
    let P := (Δ[0] : SSet.{u})
    let A : SSet.QCat.{u} := ⟨nerve (ULift.{u} (Fin 2)), inferInstance⟩
    let B : SSet.QCat.{u} := ⟨nerve (ULift.{u} (Fin 3)), inferInstance⟩
    let a := SSet.stdSimplex.isoNerve.{u} 1
    let b := SSet.stdSimplex.isoNerve.{u} 2
    let i := SSet.stdSimplex.{u}.map (SimplexCategory.δ (1 : Fin 3))
    let f : A ⟶ B := ObjectProperty.homMk (a.inv ≫ i ≫ b.hom)
    let e := coherentNerveOnQCatCotensorIso K
    (coherentNerveCotensorOnQCat K).map f ≫ e.hom.app B =
        e.hom.app A ≫ (quasicategoryCotensorFunctor K ⋙ coherentNerveOnQCat).map f ∧
      uncurry (curry (fst K P ≫ a.hom) ≫ ((quasicategoryCotensorFunctor K).map f).hom) =
        fst K P ≫ i ≫ b.hom := by
  intro K P A B a b i f e
  refine ⟨e.hom.naturality f, ?_⟩
  change uncurry (curry (fst K P ≫ a.hom) ≫ (ihom K).map (a.inv ≫ i ≫ b.hom)) = _
  rw [uncurry_natural_right, uncurry_curry, Category.assoc, Iso.hom_inv_id_assoc]

end LeanFormalizations.CompleteSegalSpaces
