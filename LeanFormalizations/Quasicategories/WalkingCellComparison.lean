module

public import LeanFormalizations.Quasicategories.WalkingCellProducts

/-!
# Kan comparison on one walking-arrow cell

Forward-hom evaluation identifies the original enriched new-cell space,
matching object and comparison with the coefficient powers and Leibniz
cotensor comparison. These local properties require no enriched colimits
and apply before taking products over supplied coproduct legs in a batch.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory MonoidalClosed EnrichedCategory SSet
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.Quasicategories.FixedFunctionMappingSpace

open RightMappingComparison SimplicialWalkingArrow
attribute [local instance] enrichedFunctorCategory

noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- Actual isomorphisms of the source and target transport the two cylinder
homotopies without requiring either space to be Kan. -/
private theorem inverse_of_coordinate_isos {A B X Y : SSet.{u}}
    (f : A ⟶ B) (g : X ⟶ Y) (e : A ≅ X) (d : B ≅ Y)
    (h : f ≫ d.hom = e.hom ≫ g)
    (hg : HasSimplicialHomotopyInverse g) : HasSimplicialHomotopyInverse f := by
  obtain ⟨t, ⟨H⟩, ⟨J⟩⟩ := hg
  have h' : g ≫ d.inv = e.inv ≫ f := by
    apply (cancel_mono d.hom).mp
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc, h, Iso.inv_hom_id_assoc]
  refine ⟨d.hom ≫ t ≫ e.inv,
    ⟨simplicialHomotopyOfCylinder (e.hom ▷ Δ[1] ≫ H.h ≫ e.inv) ?_ ?_⟩,
    ⟨simplicialHomotopyOfCylinder (d.hom ▷ Δ[1] ≫ J.h ≫ d.inv) ?_ ?_⟩⟩
  · simp only [SSet.ι₀_comp_assoc, H.h₀_assoc, Category.assoc]
    rw [← Category.assoc e.hom g, ← h, Category.assoc]
  · rw [SSet.ι₁_comp_assoc, H.h₁_assoc, Category.id_comp, Iso.hom_inv_id]
  · simp only [SSet.ι₀_comp_assoc, J.h₀_assoc, Category.assoc, h']
  · rw [SSet.ι₁_comp_assoc, J.h₁_assoc, Category.id_comp, Iso.hom_inv_id]

variable {C D C' D' : SCat.{u}} {K L : SSet.{u}}

/-- A single new walking-cell mapping space is Kan if the original target
homs are Kan, by the actual forward-hom power isomorphism. -/
theorem walkingCellNew_kan (labels : asSCat L → C)
    (hC : ∀ x y : C, (x ⟶[SSet] y).KanComplex) : (space labels).KanComplex := by
  let _ : (labels .source ⟶[SSet] labels .target).KanComplex := hC _ _
  exact isFibrant_of_fibration (walkingArrowIso labels).hom

/-- A single walking-cell matching object is Kan under the coefficient
Kan hypotheses and monicity of the attaching simplicial map. -/
theorem walkingCellMatching_kan (r : K ⟶ L) (p : C ⟶ D) (labels : asSCat L → C)
    [Mono r] (hC : ∀ x y : C, (x ⟶[SSet] y).KanComplex)
    (hD : ∀ x y : D, (x ⟶[SSet] y).KanComplex) :
    (enrichedMatching (walkingSimplicialArrow.map r) p labels).KanComplex := by
  let _ : (labels .source ⟶[SSet] labels .target).KanComplex := hC _ _
  let _ : (p.obj (labels .source) ⟶[SSet] p.obj (labels .target)).KanComplex := hD _ _
  let _ := KanGeneratorSquare.matching_kan r (cellHomMap p labels)
  exact isFibrant_of_fibration (walkingMatchingIso r p labels).hom

/-- The original single walking-cell comparison is fibrational for a
simplicial mono and a homwise fibrational target map. -/
theorem walkingCellComparison_fibration (r : K ⟶ L) (p : C ⟶ D)
    (labels : asSCat L → C) [Mono r] (hp : ∀ x y : C, Fibration (p.map x y)) :
    Fibration (enrichedComparison (walkingSimplicialArrow.map r) p labels) := by
  let _ : Fibration (cellHomMap p labels) := hp _ _
  let _ : Fibration (KanGeneratorSquare.comparison r (cellHomMap p labels)) :=
    fibration_pullbackObjObjπ _
  have h : enrichedComparison (walkingSimplicialArrow.map r) p labels =
      (walkingArrowIso labels).hom ≫ KanGeneratorSquare.comparison r (cellHomMap p labels) ≫
        (walkingMatchingIso r p labels).inv := by
    apply (cancel_mono (walkingMatchingIso r p labels).hom).mp
    rw [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    exact walkingComparison r p labels
  rw [h]
  infer_instance

/-- Postcomposition on a single new walking-cell mapping space is a
homotopy equivalence under the homwise comparison hypothesis. -/
theorem walkingCellNewTarget_inverse (labels : asSCat L → C) (u₀ : C ⟶ C')
    (hu : ∀ x y : C, HasSimplicialHomotopyInverse (u₀.map x y)) :
    HasSimplicialHomotopyInverse (post labels u₀) :=
  inverse_of_coordinate_isos (post labels u₀)
    ((ihom L).map (u₀.map (labels .source) (labels .target)))
    (walkingArrowIso labels) (walkingArrowIso (u₀.obj ∘ labels))
    (walkingArrowIso_post labels u₀) (KanGeneratorSquare.power_homotopyInverse L (hu _ _))

/-- For one walking cell, the original matching target map has a homotopy
inverse by the actual coefficient matching comparison. This property uses
the fibrational leg supplied by the coefficient target map on each side,
without requiring the attaching simplicial map to be mono. -/
theorem walkingCellMatchingTarget_inverse (r : K ⟶ L)
    {p : C ⟶ D} {p' : C' ⟶ D'} {u₀ : C ⟶ C'} {v₀ : D ⟶ D'}
    (w : CommSq p u₀ v₀ p') (labels : asSCat L → C)
    (localData : RelativeBoundaryDiagram.LocalKanComparison w) :
    HasSimplicialHomotopyInverse
      (enrichedMatchingTargetMap (walkingSimplicialArrow.map r) w labels) := by
  let x := labels .source
  let y := labels .target
  let _ : Fibration (cellHomMap p labels) := localData.sourceFibration x y
  let _ : Fibration (p'.map (u₀.obj x) (u₀.obj y)) := localData.targetFibration _ _
  let _ : (x ⟶[SSet] y).KanComplex := localData.sourceKan _ _
  let _ : (p.obj x ⟶[SSet] p.obj y).KanComplex := localData.lowerKan _ _
  let _ : (u₀.obj x ⟶[SSet] u₀.obj y).KanComplex := localData.targetKan _ _
  let _ : (p'.obj (u₀.obj x) ⟶[SSet] p'.obj (u₀.obj y)).KanComplex := localData.lowerTargetKan _ _
  exact inverse_of_coordinate_isos _ (KanGeneratorSquare.vertical r (targetHomSquare w x y))
    (walkingMatchingIso r p labels) (walkingMatchingIso r p' (u₀.obj ∘ labels))
    (walkingMatchingIso_target w r labels)
    (KanCellSuccessor.matching_inverse r (cellHomMap p labels) (targetHomSquare w x y)
      (localData.upperInverse x y) (localData.lowerInverse x y))

end
end LeanFormalizations.Quasicategories.FixedFunctionMappingSpace
