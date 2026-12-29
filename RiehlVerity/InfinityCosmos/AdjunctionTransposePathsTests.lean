module

import LeanFormalizations.InfinityCosmos.AdjunctionTransposePaths
import LeanFormalizations.InfinityCosmos.IdentityAdjunctionTetrahedra
import LeanFormalizations.InfinityCosmos.QuasicategoryInfinityCosmos
import LeanFormalizations.Quasicategories.CylinderMappingFiberKan
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
Check both transposes on every parameter and both prisms on an actual
identity adjunction of the walking arrow. We use Mathlib’s
[nerve quasicategory](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/Quasicategory/Nerve.lean)
by Johan Commelin, Emily Riehl and Nick Ward, Apache-2.0.
-/

open CategoryTheory MonoidalCategory SimplicialCategory SSet
open scoped Simplicial

universe v u

namespace LeanFormalizations.AdjunctionTransposePathsTests

open InfinityCosmos HomotopyTwoCategory AdjunctionTriangles Transpose Quasicategories

noncomputable section

local notation "V" => SimplicialCategory.homEquiv'

theorem parameters {C : Type u} [Category.{v} C] [SimplicialCategory C] {X Y : C}
    {f : of X ⟶ of Y} {g : of Y ⟶ of X}
    {η : (sHom X X).Edge (V X X (𝟙 (of X))) (V X X (f ≫ g))}
    {ε : (sHom Y Y).Edge (V Y Y (g ≫ f)) (V Y Y (𝟙 (of Y)))}
    (m : UnitChoice f g η) (n : CounitChoice f g ε) {T : SSet.{v}}
    (k : T ⟶ K f g) (l : T ⟶ L g) :
    let A := Δ[2] ◁ k ≫ m.triangle
    let B := Δ[2] ◁ l ≫ n.triangle
    stdSimplex.δ 2 ▷ T ≫ A = fixed T (rightFirst f g η) ∧
    stdSimplex.δ 0 ▷ T ≫ A = run k ≫ eHomWhiskerLeft SSet Y (show Y ⟶ X from g) ∧
    stdSimplex.δ 1 ▷ T ≫ A = run (k ≫ m.map) ∧
    stdSimplex.δ 2 ▷ T ≫ B = run l ≫ eHomWhiskerLeft SSet Y (show X ⟶ Y from f) ∧
    stdSimplex.δ 0 ▷ T ≫ B = fixed T ε ∧
    stdSimplex.δ 1 ▷ T ≫ B = run (l ≫ n.map) := by
  dsimp only
  simp only [← whisker_exchange_assoc, m.first, m.second, m.diagonal, n.first, n.second,
    n.diagonal, fixed, CartesianMonoidalCategory.whiskerLeft_fst_assoc, run_naturality]
  rw [← Category.assoc, ← run_naturality, Category.comp_id, ← Category.assoc,
    ← run_naturality, Category.comp_id]
  trivial

private abbrev A : QCat.{0} := ⟨nerve (Fin 2), inferInstance⟩
private abbrev i : of A ⟶ of A := 𝟙 (of A)

private instance q : (sHom A A).Quasicategory :=
  quasicategoryInfinityCosmos.functorSpaceQuasicategory A A

theorem walkingArrow :
    ∃ (m : UnitChoice i i (Identity.unit A)) (n : CounitChoice i i (Identity.counit A))
      (α : RightFiller i i (Identity.unit A) (Identity.counit A))
      (p : Prism (Δ[2] ◁ vertex (Identity.counit A) ≫ m.triangle)
        (vertex (Identity.counit A) ≫ m.map) α)
      (r : Prism (Δ[2] ◁ vertex (Edge.id (V A A i)) ≫ n.triangle)
        (vertex (Edge.id (V A A i)) ≫ n.map) (Edge.CompStruct.idComp (Identity.counit A)))
      (d : Δ[3] ⟶ K i i),
      stdSimplex.δ 2 ≫ stdSimplex.δ 3 ≫ d = r.path ≫ m.map ≫ n.map ∧
      stdSimplex.δ 0 ≫ stdSimplex.δ 3 ≫ d = p.path ≫ n.map ∧
      stdSimplex.δ 0 ≫ stdSimplex.δ 0 ≫ d = r.path := by
  obtain ⟨m, n⟩ := choices i i (Identity.unit A) (Identity.counit A)
  obtain ⟨α, _⟩ := Identity.diagonal A (Edge.CompStruct.idCompId _)
  obtain ⟨p⟩ := alpha_prism i i _ _ m α
  obtain ⟨r⟩ := unit_prism i i _ n
  obtain ⟨⟨a, ha, ha'⟩, ⟨b, hb, hb'⟩⟩ := composites p r
  let : (K i i).KanComplex := cylinderMappingFiber_kanComplex _ _
  obtain ⟨d, _, hd, hd', _⟩ := TransposePathTransport.cancel (a ≫ n.map) b
    (by rw [← Category.assoc, ha', hb])
  exact ⟨m, n, α, p, r, d, by rw [hd, ← Category.assoc, ha, Category.assoc],
    by rw [hd, ← Category.assoc, ha'], by rw [hd', hb']⟩

end

end LeanFormalizations.AdjunctionTransposePathsTests
