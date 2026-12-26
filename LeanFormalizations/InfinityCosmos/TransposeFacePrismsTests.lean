module

import LeanFormalizations.InfinityCosmos.TransposeFacePrisms
import LeanFormalizations.InfinityCosmos.IdentityAdjunctionTetrahedra
import LeanFormalizations.InfinityCosmos.QuasicategoryInfinityCosmos
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
Check the common source, both targets, literal horns and the
identity adjunction of the walking arrow. We use Mathlib’s
[nerve quasicategory](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/Quasicategory/Nerve.lean)
by Johan Commelin, Emily Riehl and Nick Ward, Apache-2.0.
-/

open CategoryTheory MonoidalCategory SimplicialCategory SSet
open scoped Simplicial

universe v u

namespace LeanFormalizations.TransposeFacePrismsTests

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
    (D : CounitPasting f g η ε β m n) :
    ∃ (O : Δ[3] ⟶ sHom Y Y) (l : Δ[1] ⟶ K f g),
      (horn 3 2).ι ≫ atVertex (vertex ε) D.right = (tau f g η ε β).diagram ∧
      (horn 3 2).ι ≫ O = (omega f g η ε α).diagram ∧
      stdSimplex.δ 1 ≫ stdSimplex.δ 2 ≫ atVertex (vertex ε) D.left =
        atVertex (vertex ε) (run (m.map ≫ n.map)) ∧
      Nonempty (FacePrism (doubleWhisker f g η) (counitDiagonal f g ε)
        (stdSimplex.δ 2 ≫ atVertex (vertex ε) D.left) (stdSimplex.δ 2 ≫ O) l) ∧
      stdSimplex.δ 1 ≫ along (vertex ε) ≫ D.trace.homotopy.h = vertex ε ≫ m.map ≫ n.map ∧
      stdSimplex.δ 0 ≫ along (vertex ε) ≫ D.trace.homotopy.h = vertex ε ∧
      stdSimplex.δ 1 ≫ l = vertex ε ≫ m.map ≫ n.map ∧ stdSimplex.δ 0 ≫ l = vertex ε := by
  obtain ⟨O, _, _, b, _, _, ht, ho, _, hl, _, _, _, hs, he, _⟩ :=
    transport_with_faces D p r
  obtain ⟨u, v⟩ := along_endpoints (vertex ε) D.trace.homotopy
  refine ⟨O, _, ht, ho, startingDiagonal D, hl, u, v.trans (Category.comp_id _), ?_, ?_⟩
  · rw [dsimp% stdSimplex.δ_comp_δ_self_assoc (n := 0) (i := 1), hs,
      ← Category.assoc, p.start, Category.assoc]
  · rw [← dsimp% stdSimplex.δ_comp_δ_self_assoc (n := 0) (i := 0), he, r.finish]

private abbrev A : QCat.{0} := ⟨nerve (Fin 2), inferInstance⟩
private abbrev i : of A ⟶ of A := 𝟙 (of A)

private instance q : (sHom A A).Quasicategory :=
  quasicategoryInfinityCosmos.functorSpaceQuasicategory A A

theorem walkingArrow :
    ∃ (α : RightFiller i i (Identity.unit A) (Identity.counit A))
      (β : LeftFiller i i (Identity.unit A) (Identity.counit A))
      (T O : Δ[3] ⟶ sHom A A) (s : Δ[2] ⟶ sHom A A) (l u : Δ[1] ⟶ K i i),
      (horn 3 2).ι ≫ T = (tau i i _ _ β).diagram ∧
      (horn 3 2).ι ≫ O = (omega i i _ _ α).diagram ∧
      Nonempty (FacePrism (doubleWhisker i i (Identity.unit A))
        (counitDiagonal i i (Identity.counit A)) s (stdSimplex.δ 2 ≫ T) l) ∧
      Nonempty (FacePrism (doubleWhisker i i (Identity.unit A))
        (counitDiagonal i i (Identity.counit A)) s (stdSimplex.δ 2 ≫ O) u) := by
  obtain ⟨m, n⟩ := choices i i (Identity.unit A) (Identity.counit A)
  obtain ⟨α, β, _⟩ := Identity.diagonal A (Edge.CompStruct.idCompId _)
  obtain ⟨p⟩ := alpha_prism i i _ _ m α
  obtain ⟨r⟩ := unit_prism i i _ n
  obtain ⟨D⟩ := counit_pasting i i _ _ β m n
  obtain ⟨O, u, ht, ho, _, hu, _⟩ := parameters α β m n r p D
  exact ⟨α, β, _, O, _, _, u, ht, ho, tauPrism D, hu⟩

end

end LeanFormalizations.TransposeFacePrismsTests
