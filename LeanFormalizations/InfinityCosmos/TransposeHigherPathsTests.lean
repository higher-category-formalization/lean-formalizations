module

import LeanFormalizations.InfinityCosmos.TransposeHigherPaths
import LeanFormalizations.InfinityCosmos.IdentityAdjunctionTetrahedra
import LeanFormalizations.InfinityCosmos.QuasicategoryInfinityCosmos
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
Check both evaluations starting only with α and β, and test the
identity adjunction of the walking arrow. We use Mathlib’s
[nerve quasicategory](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/Quasicategory/Nerve.lean)
by Johan Commelin, Emily Riehl and Nick Ward, Apache-2.0.
-/

open CategoryTheory MonoidalCategory SimplicialCategory SSet
open scoped Simplicial

universe v u

namespace LeanFormalizations.TransposeHigherPathsTests

open InfinityCosmos HomotopyTwoCategory AdjunctionTriangles Transpose Quasicategories

noncomputable section

local notation "V" => SimplicialCategory.homEquiv'

open TransposePathTransport

theorem parameters {C : Type u} [Category.{v} C] [SimplicialCategory C] {X Y : C}
    {f : of X ⟶ of Y} {g : of Y ⟶ of X}
    {η : (sHom X X).Edge (V X X (𝟙 (of X))) (V X X (f ≫ g))}
    {ε : (sHom Y Y).Edge (V Y Y (g ≫ f)) (V Y Y (𝟙 (of Y)))}
    (α : RightFiller f g η ε) (β : LeftFiller f g η ε)
    [Quasicategory (sHom Y X)] [Quasicategory (sHom Y Y)] :
    ∃ (m : UnitChoice f g η) (n : CounitChoice f g ε)
      (D : CounitPasting f g η ε β m n)
      (ρ : SSet.Homotopy (n.map ≫ m.map) (𝟙 _)) (r : Δ[1] ⟶ K f g)
      (z w : Δ[0] ⟶ overUnit m.map n.map r)
      (k : tetrahedra f g η ε α β ⟶ sectionPaths m.map n.map r z w),
      stdSimplex.δ 1 ≫ r = vertex (Edge.id (V Y X g)) ≫ n.map ∧
      stdSimplex.δ 0 ≫ r = vertex ε ∧
      value m.map n.map r z 1 = vertex (Edge.id (V Y X g)) ≫ n.map ≫ family D.trace.homotopy ∧
      value m.map n.map r w 1 = vertex (Edge.id (V Y X g)) ≫ family ρ ≫ (ihom Δ[1]).map n.map ∧
      HasSimplicialHomotopyInverse k ∧
      ∀ j : Fin 2, HasSimplicialHomotopyInverse
        (k ≫ cylinderMappingFiberMap (edgeSectionEvaluation (arrowEndpoints (K f g))
          (endpoints m.map n.map r) j) (SSet.yonedaEquiv z) (SSet.yonedaEquiv w)) := by
  obtain ⟨m, n⟩ := choices f g η ε
  obtain ⟨p⟩ := alpha_prism f g η ε m α
  obtain ⟨r⟩ := unit_prism f g ε n
  obtain ⟨D⟩ := counit_pasting f g η ε β m n
  obtain ⟨_, ρ, _, _, z, w, _, _, _, _, _, _, _, _, _, hz, hw, _, _, k, hk, h⟩ :=
    higher_paths D p r
  exact ⟨m, n, D, ρ, r.path, z, w, k, r.start, r.finish, hz, hw, hk, h⟩

private abbrev A : QCat.{0} := ⟨nerve (Fin 2), inferInstance⟩
private abbrev i : of A ⟶ of A := 𝟙 (of A)

private instance q : (sHom A A).Quasicategory :=
  quasicategoryInfinityCosmos.functorSpaceQuasicategory A A

theorem walkingArrow :
    ∃ (α : RightFiller i i (Identity.unit A) (Identity.counit A))
      (β : LeftFiller i i (Identity.unit A) (Identity.counit A))
      (m : UnitChoice i i (Identity.unit A)) (n : CounitChoice i i (Identity.counit A))
      (r : Δ[1] ⟶ K i i) (z w : Δ[0] ⟶ overUnit m.map n.map r)
      (k : tetrahedra i i _ _ α β ⟶ sectionPaths m.map n.map r z w),
      HasSimplicialHomotopyInverse (k ≫ evaluatePaths m.map n.map r z w 0) ∧
      HasSimplicialHomotopyInverse (k ≫ evaluatePaths m.map n.map r z w 1) := by
  obtain ⟨α, β, _⟩ := Identity.diagonal A (Edge.CompStruct.idCompId _)
  obtain ⟨m, n, _, _, r, z, w, k, _, _, _, _, _, h⟩ := parameters α β
  exact ⟨α, β, m, n, r, z, w, k, h 0, h 1⟩

end

end LeanFormalizations.TransposeHigherPathsTests
