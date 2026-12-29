module

import LeanFormalizations.InfinityCosmos.PrescribedTransposeHomotopy
import LeanFormalizations.InfinityCosmos.IdentityAdjunctionTetrahedra
import LeanFormalizations.InfinityCosmos.QuasicategoryInfinityCosmos
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
Check the prescribed path, both endpoint comparisons and the
identity adjunction of the walking arrow. We use Mathlib’s
[nerve quasicategory](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/Quasicategory/Nerve.lean)
by Johan Commelin, Emily Riehl and Nick Ward, Apache-2.0.
-/

open CategoryTheory MonoidalCategory SimplicialCategory SSet
open scoped Simplicial

universe v u

namespace LeanFormalizations.PrescribedTransposeHomotopyTests

open InfinityCosmos HomotopyTwoCategory AdjunctionTriangles Transpose Quasicategories

noncomputable section

local notation "V" => SimplicialCategory.homEquiv'

theorem parameters {C : Type u} [Category.{v} C] [SimplicialCategory C] {X Y : C}
    {f : of X ⟶ of Y} {g : of Y ⟶ of X}
    {η : (sHom X X).Edge (V X X (𝟙 (of X))) (V X X (f ≫ g))}
    {ε : (sHom Y Y).Edge (V Y Y (g ≫ f)) (V Y Y (𝟙 (of Y)))}
    (α : RightFiller f g η ε) (β : LeftFiller f g η ε)
    (m : UnitChoice f g η) (n : CounitChoice f g ε)
    (r : Prism (Δ[2] ◁ vertex (Edge.id (V Y X g)) ≫ n.triangle)
      (vertex (Edge.id (V Y X g)) ≫ n.map) (Edge.CompStruct.idComp ε))
    (p : Prism (Δ[2] ◁ vertex ε ≫ m.triangle) (vertex ε ≫ m.map) α)
    [Quasicategory (sHom Y X)] [Quasicategory (sHom Y Y)]
    {T : SSet.{v}} (u : T ⟶ L g) :
    ∃ (H : L g ⊗ Δ[1] ⟶ L g) (a : Δ[2] ⟶ L g) (b : Δ[2] ⟶ K f g),
      SSet.ι₀ ≫ u ▷ Δ[1] ≫ H = u ≫ n.map ≫ m.map ∧ SSet.ι₁ ≫ u ▷ Δ[1] ≫ H = u ∧
      stdSimplex.δ 2 ≫ a = r.path ≫ m.map ∧ stdSimplex.δ 0 ≫ a = p.path ∧
      (β_ Δ[1] Δ[0]).hom ≫ vertex (Edge.id (V Y X g)) ▷ Δ[1] ≫ H =
        CartesianMonoidalCategory.fst _ _ ≫ stdSimplex.δ 1 ≫ a ∧
      stdSimplex.δ 2 ≫ b = p.path ≫ n.map ∧ stdSimplex.δ 0 ≫ b = r.path := by
  obtain ⟨_, ρ, a, b, _, _, _, ha, ha', hi, hb, hb', _⟩ :=
    transport_with_triangles r p β
  refine ⟨ρ.h, a, b, ?_, ?_, ha, ha', ?_, hb, hb'⟩
  · rw [ι₀_comp_assoc, SSet.Homotopy.h₀]
  · rw [ι₁_comp_assoc, SSet.Homotopy.h₁, Category.comp_id]
  · rw [TransposePathTransport.point, TransposePathTransport.family,
      ← MonoidalClosed.curry_natural_left, BraidedCategory.braiding_naturality_right_assoc] at hi
    exact (MonoidalClosed.curry_injective hi).symm

private abbrev A : QCat.{0} := ⟨nerve (Fin 2), inferInstance⟩
private abbrev i : of A ⟶ of A := 𝟙 (of A)

private instance q : (sHom A A).Quasicategory :=
  quasicategoryInfinityCosmos.functorSpaceQuasicategory A A

open TransposePathTransport

theorem walkingArrow :
    ∃ (m : UnitChoice i i (Identity.unit A)) (n : CounitChoice i i (Identity.counit A))
      (r : Δ[1] ⟶ K i i) (z w : Δ[0] ⟶ overUnit m.map n.map r),
      HasSimplicialHomotopyInverse m.map ∧ HasSimplicialHomotopyInverse n.map ∧
      ∀ j : Fin 2, HasSimplicialHomotopyInverse
        (cylinderMappingFiberMap (edgeSectionEvaluation (arrowEndpoints (K i i))
          (endpoints m.map n.map r) j) (SSet.yonedaEquiv z) (SSet.yonedaEquiv w)) := by
  obtain ⟨m, n⟩ := choices i i (Identity.unit A) (Identity.counit A)
  obtain ⟨α, β, _⟩ := Identity.diagonal A (Edge.CompStruct.idCompId _)
  obtain ⟨p⟩ := alpha_prism i i _ _ m α
  obtain ⟨r⟩ := unit_prism i i _ n
  obtain ⟨_, _, _, _, z, w, _, _, _, _, _, _, _, _, _, _, ev⟩ :=
    transport_with_triangles r p β
  obtain ⟨hm, hn⟩ := transpose_inverse α β m n
  exact ⟨m, n, r.path, z, w, hm, hn, ev⟩

end

end LeanFormalizations.PrescribedTransposeHomotopyTests
