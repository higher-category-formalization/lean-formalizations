module

import LeanFormalizations.InfinityCosmos.UnitFamilyRetraction
import LeanFormalizations.InfinityCosmos.IdentityAdjunctionTetrahedra
import LeanFormalizations.InfinityCosmos.QuasicategoryInfinityCosmos
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
Check the orientation for every parameter and the unit comparison for the
identity adjunction of the walking arrow. We use Mathlib’s
[nerve quasicategory](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/Quasicategory/Nerve.lean)
by Johan Commelin, Emily Riehl and Nick Ward, Apache-2.0.
-/

open CategoryTheory MonoidalCategory SimplicialCategory SSet
open scoped Simplicial

universe v u

namespace LeanFormalizations.UnitFamilyRetractionTests

open InfinityCosmos HomotopyTwoCategory AdjunctionTriangles Transpose Quasicategories

noncomputable section

local notation "V" => SimplicialCategory.homEquiv'

theorem parameters {C : Type u} [Category.{v} C] [SimplicialCategory C] {X Y : C}
    {f : of X ⟶ of Y} {g : of Y ⟶ of X}
    {η : (sHom X X).Edge (V X X (𝟙 (of X))) (V X X (f ≫ g))}
    {ε : (sHom Y Y).Edge (V Y Y (g ≫ f)) (V Y Y (𝟙 (of Y)))}
    (β : LeftFiller f g η ε) {T : SSet.{v}} (h : T ⟶ unitMappingFiber f g)
    (m : Composite (run h ≫ eHomWhiskerRight (C := C) SSet (g : Y ⟶ X) X)
      (fixed T (rightSecond f g ε)) (V Y X g) (V Y X g))
    (n : Composite (fixed T η) (run m.map ≫ eHomWhiskerRight (C := C) SSet (f : X ⟶ Y) X)
      (V X X (𝟙 (of X))) (V X X (f ≫ g)))
    (D : UnitFamily.Recovery f g η ε β h m n) {K : SSet.{v}} (k : K ⟶ T) :
    let H := k ▷ Δ[1] ≫ D.trace.homotopy.h
    SSet.ι₀ ≫ H = k ≫ n.map ∧ SSet.ι₁ ≫ H = k ≫ h ∧
    Δ[2] ◁ ι₀ ≫ D.trace.prism = stdSimplex.δ 1 ▷ T ≫ D.left ∧
    Δ[2] ◁ ι₁ ≫ D.trace.prism = stdSimplex.δ 1 ▷ T ≫ D.right ∧
    stdSimplex.δ 1 ▷ _ ≫ D.trace.prism = run D.trace.homotopy.h := by
  dsimp only
  rw [ι₀_comp_assoc, ι₁_comp_assoc, SSet.Homotopy.h₀, SSet.Homotopy.h₁]
  exact ⟨rfl, rfl, D.trace.start, D.trace.finish, D.trace.diagonal⟩

private abbrev A : QCat.{0} := ⟨nerve (Fin 2), inferInstance⟩
private abbrev i : of A ⟶ of A := 𝟙 (of A)

private instance q : (sHom A A).Quasicategory :=
  quasicategoryInfinityCosmos.functorSpaceQuasicategory A A

theorem walkingArrow :
    ∃ a : Δ[0] ⟶ unitMappingFiber i i,
      Nonempty (SSet.Homotopy a (vertex (Identity.unit A))) := by
  obtain ⟨_, β, _⟩ := Identity.diagonal A (Edge.CompStruct.idCompId _)
  let h := vertex (Identity.unit A)
  let w := eHomWhiskerRight (C := QCat.{0}) SSet (𝟙 A) A
  have hw : w = 𝟙 _ := eHomWhiskerRight_id _ _ _
  obtain ⟨m⟩ := Transpose.compose (x := V A A i) (z := V A A i)
    (run h ≫ w) (fixed Δ[0] (rightSecond i i (Identity.counit A)))
    (by rw [hw, Category.comp_id, run_vertex, fixed_start])
    (by rw [hw, Category.comp_id, run_vertex, fixed_end, fixed_start]; rfl)
    (fixed_end _ _)
  have k := (cylinderMappingFiberHomEquiv _ _ m.map).property
  have eq : run m.map ≫ w = run m.map :=
    (congrArg (run m.map ≫ ·) hw).trans (Category.comp_id _)
  obtain ⟨n⟩ := Transpose.compose (x := V A A (𝟙 (of A))) (z := V A A (i ≫ i))
    (fixed Δ[0] (Identity.unit A)) (run m.map ≫ w) (fixed_start _ _)
    (by rw [eq, fixed_end, run, k.1]; rfl)
    (by rw [eq, run, k.2]; rfl)
  exact ⟨n.map, UnitFamily.homotopy i i _ _ β h m n⟩

end

end LeanFormalizations.UnitFamilyRetractionTests
