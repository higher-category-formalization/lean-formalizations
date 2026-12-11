module

public import LeanFormalizations.CompleteSegalSpaces.CoherentNerveVerticalNaturality
public import LeanFormalizations.CompleteSegalSpaces.OrdinalGroupoidHornRealization

/-!
# Weighted limits and Reedy matching maps of the coherent nerve

A horizontal weighted limit into the coherent nerve can be computed by
first forming the simplicial exponential by the weight and then taking
the ordinal-groupoid singular functor. The comparison is natural in both the
weight and the target. It transports the actual Reedy matching maps, combining
Riehl–Verity E.2.1(i) with the bidegree formula in E.2.2(ii).
-/

public section

open CategoryTheory Functor MonoidalCategory MonoidalClosed Opposite
open HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.CompleteSegalSpaces

private def weightedSimplexEquiv (K A : SSet.{u}) (n : SimplexCategoryᵒᵖ) :
    (horizontalWeightedLimit (coherentNerve.obj A) K).obj n ≃
      (ordinalGroupoidSingular.obj ((ihom K).obj A)).obj n :=
  ((Iso.refl K).homCongr ((coherentNerveHorizontalColumnsIso.app n).app A)).trans
    (((ihom.adjunction (ordinalGroupoidNerve.obj n.unop)).homEquiv K A).symm.trans
      (((β_ K (ordinalGroupoidNerve.obj n.unop)).symm.homCongr (Iso.refl A)).trans
        ((ihom.adjunction K).homEquiv _ A)))

private theorem weightedSimplexEquiv_apply (K A : SSet.{u}) (n : SimplexCategoryᵒᵖ)
    (g : (horizontalWeightedLimit (coherentNerve.obj A) K).obj n) :
    weightedSimplexEquiv K A n g =
      curry ((β_ K (ordinalGroupoidNerve.obj n.unop)).hom ≫
        uncurry (g ≫ (coherentNerveHorizontalColumnsIso.hom.app n).app A)) := rfl

set_option backward.isDefEq.respectTransparency false in
/-- The horizontal weighted limit of the coherent nerve is obtained by applying
the ordinal-groupoid singular functor to the exponential by the weight. -/
def coherentNerveWeightedLimitIso (K A : SSet.{u}) :
    horizontalWeightedLimit (coherentNerve.obj A) K ≅
      ordinalGroupoidSingular.obj ((ihom K).obj A) :=
  NatIso.ofComponents (fun n ↦ (weightedSimplexEquiv K A n).toIso) (fun {m n} f ↦ by
    apply ConcreteCategory.hom_ext
    intro g
    let restriction := whiskerLeft (coherentNerve.obj A)
      ((evaluation SimplexCategoryᵒᵖ (Type u)).map f)
    change weightedSimplexEquiv K A n (g ≫ restriction) =
      ordinalGroupoidNerve.map f.unop ≫ weightedSimplexEquiv K A m g
    have h : restriction ≫ (coherentNerveHorizontalColumnsIso.hom.app n).app A =
        (coherentNerveHorizontalColumnsIso.hom.app m).app A ≫
          (pre (ordinalGroupoidNerve.map f.unop)).app A :=
      NatTrans.congr_app (coherentNerveHorizontalColumnsIso.hom.naturality f) A
    rw [weightedSimplexEquiv_apply, weightedSimplexEquiv_apply, Category.assoc, h, ← Category.assoc,
      uncurry_pre_app, ← Category.assoc, ← BraidedCategory.braiding_naturality_right,
      Category.assoc, curry_natural_left]
    rfl)

set_option backward.isDefEq.respectTransparency false in
/-- Horizontal restriction agrees with singularization of precomposition
in the internal hom. -/
theorem coherentNerveWeightedLimitIso_natural_weight {K L : SSet.{u}} (i : K ⟶ L) (A : SSet.{u}) :
    horizontalRestriction (coherentNerve.obj A) i ≫ (coherentNerveWeightedLimitIso K A).hom =
      (coherentNerveWeightedLimitIso L A).hom ≫ ordinalGroupoidSingular.map ((pre i).app A) := by
  ext n g
  change weightedSimplexEquiv K A n (i ≫ g) =
    weightedSimplexEquiv L A n g ≫ (pre i).app A
  rw [weightedSimplexEquiv_apply, weightedSimplexEquiv_apply, Category.assoc,
    uncurry_natural_left, ← Category.assoc, ← BraidedCategory.braiding_naturality_left,
    Category.assoc, curry_pre_app]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- Postcomposition into the coherent nerve agrees with singularizing the map of
simplicial exponentials induced by the same target map. -/
theorem coherentNerveWeightedLimitIso_natural_target (K : SSet.{u}) {A B : SSet.{u}} (f : A ⟶ B) :
    horizontalWeightedLimitMap (coherentNerve.map f) K ≫ (coherentNerveWeightedLimitIso K B).hom =
      (coherentNerveWeightedLimitIso K A).hom ≫ ordinalGroupoidSingular.map ((ihom K).map f) := by
  ext n g
  let post := whiskerRight (coherentNerve.map f) ((evaluation SimplexCategoryᵒᵖ (Type u)).obj n)
  change K ⟶ horizontalColumn (coherentNerve.obj A) n at g
  change weightedSimplexEquiv K B n (g ≫ post) =
    weightedSimplexEquiv K A n g ≫ (ihom K).map f
  have h : post ≫ (coherentNerveHorizontalColumnsIso.hom.app n).app B =
      (coherentNerveHorizontalColumnsIso.hom.app n).app A ≫
        (ihom (ordinalGroupoidNerve.obj n.unop)).map f :=
    (coherentNerveHorizontalColumnsIso.hom.app n).naturality f
  rw [weightedSimplexEquiv_apply, weightedSimplexEquiv_apply, Category.assoc, h,
    ← Category.assoc g, uncurry_natural_right, ← Category.assoc, curry_natural_right]

private def coherentNerveLevelIso (A : SSet.{u}) (n : ℕ) :
    (coherentNerve.obj A).obj (op ⦋n⦌) ≅ ordinalGroupoidSingular.obj ((ihom Δ[n]).obj A) :=
  (horizontalWeightedLimitStdSimplex (coherentNerve.obj A) n).symm ≪≫ coherentNerveWeightedLimitIso Δ[n] A

private theorem coherentNerveMatchingIso_square (A : SSet.{u}) (n : ℕ) :
    (coherentNerveLevelIso A n).hom ≫ ordinalGroupoidSingular.map ((pre (SSet.boundary n).ι).app A) =
      matchingMap (coherentNerve.obj A) n ≫ (coherentNerveWeightedLimitIso (SSet.boundary n) A).hom := by
  simp only [coherentNerveLevelIso, Iso.trans_hom, Iso.symm_hom, matchingMap, Category.assoc,
    coherentNerveWeightedLimitIso_natural_weight]

/-- The actual Reedy matching map is the vertical singularization of the
simplicial exponential boundary restriction, up to an isomorphism of arrows. -/
def coherentNerveMatchingArrowIso (A : SSet.{u}) (n : ℕ) :
    Arrow.mk (matchingMap (coherentNerve.obj A) n) ≅
      Arrow.mk (ordinalGroupoidSingular.map ((pre (SSet.boundary n).ι).app A)) :=
  Arrow.isoMk (coherentNerveLevelIso A n) (coherentNerveWeightedLimitIso (SSet.boundary n) A)
    (coherentNerveMatchingIso_square A n)

/-- Reedy fibrancy of the coherent nerve is the Kan lifting condition for the
singularizations of the boundary restriction maps of simplicial exponentials. -/
theorem coherentNerve_isReedyFibrant_iff (A : SSet.{u}) :
    IsReedyFibrant (coherentNerve.obj A) ↔
      ∀ n, Fibration (ordinalGroupoidSingular.map ((pre (SSet.boundary n).ι).app A)) := by
  refine forall_congr' fun n ↦ ?_
  simp only [HomotopicalAlgebra.fibration_iff]
  exact (fibrations SSet).arrow_mk_iso_iff (coherentNerveMatchingArrowIso A n)


/-- Categorical-fibration boundary restrictions imply Reedy fibrancy of the
coherent nerve. -/
theorem coherentNerve_isReedyFibrant_of_categoricalFibrations (A : SSet.{u})
    (h : ∀ n, SSet.categoricalFibrations ((pre (SSet.boundary n).ι).app A)) :
    IsReedyFibrant (coherentNerve.obj A) :=
  (coherentNerve_isReedyFibrant_iff A).2 (fun n ↦ ordinalGroupoidSingular_fibration (h n))

-- The degree-one matching map restricts the walking arrow to its two vertices.
example :
    Arrow.mk (matchingMap (coherentNerve.obj (Δ[1] : SSet.{0})) 1) ≅
      Arrow.mk (ordinalGroupoidSingular.map ((pre (SSet.boundary 1).ι).app Δ[1])) :=
  coherentNerveMatchingArrowIso Δ[1] 1

-- Postcompose into the walking isomorphism along its forward edge, using weight Δ[2].
example :
    let f : (Δ[1] : SSet.{u}) ⟶ SSet.coherentIso.{u} := SSet.yonedaEquiv.symm SSet.coherentIso.hom.edge
    horizontalWeightedLimitMap (coherentNerve.map f) Δ[2] ≫
        (coherentNerveWeightedLimitIso Δ[2] SSet.coherentIso).hom =
      (coherentNerveWeightedLimitIso Δ[2] Δ[1]).hom ≫ ordinalGroupoidSingular.map ((ihom Δ[2]).map f) :=
  coherentNerveWeightedLimitIso_natural_target Δ[2] _

end LeanFormalizations.CompleteSegalSpaces
