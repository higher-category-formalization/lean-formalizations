module

import RiehlVerity.InfinityCosmos.WalkingTriangleComparison
import LeanFormalizations.InfinityCosmos.QuasicategoryInfinityCosmos
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-! # Tests of the two presentations, including coincident object labels -/

open CategoryTheory SimplicialCategory SSet
open scoped Simplicial Bicategory

universe v u

namespace LeanFormalizations.WalkingTriangleComparisonTests

open InfinityCosmos HomotopyTwoCategory AdjunctionTriangles CoherentTriangles WalkingAdjunction

noncomputable section

local notation "V" => SimplicialCategory.homEquiv'

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
    (φ : Adj.{v} → C)
    (f : of (φ high) ⟶ of (φ low)) (g : of (φ low) ⟶ of (φ high))
    (η : (sHom (φ high) (φ high)).Edge
      (V (φ high) (φ high) (𝟙 (of (φ high)))) (V (φ high) (φ high) (f ≫ g)))
    (ε : (sHom (φ low) (φ low)).Edge
      (V (φ low) (φ low) (g ≫ f)) (V (φ low) (φ low) (𝟙 (of (φ low)))))

theorem forward (p : Triangles (prescribed φ f g η ε)) :
    ((fillerEquiv φ f g η ε p).1.simplex = p.left) ∧
    ((fillerEquiv φ f g η ε p).2.simplex = p.right) :=
  ⟨rfl, rfl⟩

theorem backward (l : LeftFiller f g η ε) (r : RightFiller f g η ε) :
    ((fillerEquiv φ f g η ε).symm (l, r)).left = l.simplex ∧
    ((fillerEquiv φ f g η ε).symm (l, r)).right = r.simplex :=
  ⟨rfl, rfl⟩

theorem prescribed_classes (F : EnrichedFunctor SSet.{v} Adj.{v} C)
    [Quasicategory (sHom (F.obj high) (F.obj low))]
    [Quasicategory (sHom (F.obj low) (F.obj high))]
    (f : of (F.obj high) ⟶ of (F.obj low)) (g : of (F.obj low) ⟶ of (F.obj high))
    (η : (sHom (F.obj high) (F.obj high)).Edge
      (V (F.obj high) (F.obj high) (𝟙 (of (F.obj high)))) (V (F.obj high) (F.obj high) (f ≫ g)))
    (ε : (sHom (F.obj low) (F.obj low)).Edge
      (V (F.obj low) (F.obj low) (g ≫ f)) (V (F.obj low) (F.obj low) (𝟙 (of (F.obj low)))))
    (h : boundary (reindex F) = prescribed F.obj f g η ε) :
    ∃ a : Bicategory.Adjunction f g, a.unit = edgeTwoCell η ∧ a.counit = edgeTwoCell ε := by
  apply (adjunction_iff F.obj f g η ε).mpr
  rw [← h]
  exact ⟨triangles (reindex F)⟩

private abbrev A : QCat.{0} := ⟨nerve (Fin 2), inferInstance⟩
private abbrev i : of A ⟶ of A := 𝟙 (of A)

theorem coincident :
    ∃ (e : (sHom A A).Edge (V A A i) (V A A (i ≫ i)))
      (d : (sHom A A).Edge (V A A (i ≫ i)) (V A A i)),
      Nonempty (Triangles (prescribed (labels A A) i i e d)) := by
  let : Quasicategory (sHom (labels A A high) (labels A A low)) :=
    quasicategoryInfinityCosmos.functorSpaceQuasicategory A A
  let : Quasicategory (sHom (labels A A low) (labels A A high)) :=
    quasicategoryInfinityCosmos.functorSpaceQuasicategory A A
  let := quasicategoryInfinityCosmos.functorSpaceQuasicategory A A
  let a := Bicategory.Adjunction.id (of A)
  obtain ⟨e, he⟩ := HomotopyTwoCategory.exists_edge a.unit
  obtain ⟨d, hd⟩ := HomotopyTwoCategory.exists_edge a.counit
  exact ⟨e, d, (adjunction_iff (labels A A) i i e d).mp
    ⟨a, twoCellEquiv.injective (he.symm.trans (twoCellEquiv_edgeTwoCell e).symm),
      twoCellEquiv.injective (hd.symm.trans (twoCellEquiv_edgeTwoCell d).symm)⟩⟩

end

end LeanFormalizations.WalkingTriangleComparisonTests
