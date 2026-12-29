module

import RiehlVerity.InfinityCosmos.ColimitAdjointSquare

/-!
# Test the colimit square on actual postcomposition and terminal powers

The external comparison starts with mere existence of the two adjoints.
The internal comparison uses the terminal power isomorphisms to supply
the two colimit functors.
-/

open CategoryTheory Limits SimplicialCategory Bicategory

universe u v

namespace LeanFormalizations.InfinityCosmos.ColimitAdjointSquareTests

open HomotopyTwoCategory

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {A B : C}
    {f : B ⟶ A} {r : A ⟶ B} (L : Bicategory.Adjunction (ofHom f) (ofHom r))

open DiagramLimits in
include L in
example (K : InfinityCosmos C) (J : SSet.{v})
    (hB : HasColimitsOfShape K J B) (hA : HasColimitsOfShape K J A) :
    ∃ (b : diagrams K J B ⟶ of B) (a : diagrams K J A ⟶ of A),
      Nonempty (Bicategory.Adjunction b (constant K J B)) ∧
      Nonempty (Bicategory.Adjunction a (constant K J A)) ∧
      Nonempty (b ≫ ofHom f ≅ ofHom ((K.cotensor J B).postcompose (K.cotensor J A) f) ≫ a) := by
  obtain ⟨b, ⟨LB⟩⟩ := hB
  obtain ⟨a, ⟨LA⟩⟩ := hA
  refine ⟨b, a, ⟨LB⟩, ⟨LA⟩, ?_⟩
  rw [← SimplicialCotensor.action_map (K.cotensor J) f]
  exact ⟨colimitComparison L LB LA⟩

open InternalDiagramRestriction InternalFullyFaithfulReflection

variable [HasBinaryProducts C] {K : InfinityCosmos C} (S : CartesianClosed K)
    {T : C} (hT : IsTerminal T)

private def evaluationAdjunction (D : C) :
    Bicategory.Adjunction (ofHom (terminalIso S hT D).hom) (constant₂ S hT T D) := by
  have h : constant S hT T D = (terminalIso S hT D).inv := by
    rw [constant, hT.hom_ext (hT.from T) (𝟙 T), restriction_id, Category.comp_id]
  let E := terminalIso S hT D
  have u : 𝟙 (of (diagrams S T D)) = ofHom E.hom ≫ constant₂ S hT T D := by
    change 𝟙 _ = E.hom ≫ constant S hT T D
    rw [h]
    exact E.hom_inv_id.symm
  have v : constant₂ S hT T D ≫ ofHom E.hom = 𝟙 (of D) := by
    change constant S hT T D ≫ E.hom = 𝟙 _
    rw [h]
    exact E.inv_hom_id
  exact (Bicategory.Equivalence.mkOfAdjointifyCounit (eqToIso u) (eqToIso v)).adj

example : ofHom (terminalIso S hT B).hom ≫ ofHom f ≅
    powerMap₂ S T f ≫ ofHom (terminalIso S hT A).hom :=
  colimitComparison S hT T L (evaluationAdjunction S hT B) (evaluationAdjunction S hT A)

end

end LeanFormalizations.InfinityCosmos.ColimitAdjointSquareTests
