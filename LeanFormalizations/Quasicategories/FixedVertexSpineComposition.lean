module

public import LeanFormalizations.Quasicategories.FixedVertexLongEdge
public import LeanFormalizations.Quasicategories.FixedVertexSpineRestriction

import LeanFormalizations.Quasicategories.TrivialFibrationIsoClasses

/-!
# Composition via a section of fixed-vertex spine restriction

Cisinski (3.7.7.5). A section followed by the literal long edge defines
composition on the fixed-endpoint cylinder mapping spaces.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed
open MorphismProperty Opposite SSet
open scoped Simplicial SSet.modelCategoryQuillen

universe u

noncomputable section

namespace LeanFormalizations.Quasicategories.SimplexCoordinate.FixedVertexCore

attribute [local instance] KanQuillen.model

/-- A section of the restriction to the actual consecutive cylinder mapping spaces. -/
abbrev SpineSection (n : ℕ) {X : SSet.{u}} [X.Quasicategory]
    (a : Fin (n + 3) → X _⦋0⦌) :=
  {s : (∏ᶜ spineFactors a) ⟶ fixedCore (liftedSimplexVertices.{u} (n + 1)) (a ∘ ULift.down) //
    s ≫ fixedVertexSpineRestriction n a = 𝟙 _}

/-- The Kan–Quillen trivial fibration of (3.7.7.3) admits a section. -/
theorem nonempty_spineSection (n : ℕ) {X : SSet.{u}} [X.Quasicategory]
    (a : Fin (n + 3) → X _⦋0⦌) : Nonempty (SpineSection n a) := by
  have h := (trivialFibrations_spineComparison n a).2.2
  rw [← cofibrations_rlp, modelCategoryQuillen.cofibrations_eq] at h
  obtain ⟨s, _, hs, _, _, _⟩ := exists_coherentSection_of_rlp_monomorphisms h
  exact ⟨⟨s, hs⟩⟩

/-- Cisinski (3.7.7.5). Compose the chosen section with restriction to the long edge. -/
def compositionOfSection (n : ℕ) {X : SSet.{u}} [X.Quasicategory]
    (a : Fin (n + 3) → X _⦋0⦌) (s : SpineSection n a) :
    (∏ᶜ spineFactors a) ⟶ cylinderMappingFiber (a 0) (a (Fin.last (n + 2))) :=
  s.val ≫ fixedVertexLongEdge n a

/-- A section recovers the original input family on the spine. -/
theorem section_recovers_input (n : ℕ) {X T : SSet.{u}} [X.Quasicategory]
    (a : Fin (n + 3) → X _⦋0⦌) (s : SpineSection n a) (g : T ⟶ ∏ᶜ spineFactors a) :
    (g ≫ s.val) ≫ fixedVertexSpineRestriction n a = g := by
  rw [Category.assoc, s.property, Category.comp_id]

/-- On any simplicial parameter, the composite restricts the actual selected cylinder. -/
theorem compositionOfSection_cylinder (n : ℕ) {X T : SSet.{u}} [X.Quasicategory]
    (a : Fin (n + 3) → X _⦋0⦌) (s : SpineSection n a) (g : T ⟶ ∏ᶜ spineFactors a) :
    (cylinderMappingFiberHomEquiv (a 0) (a (Fin.last (n + 2)))
      (g ≫ compositionOfSection n a s)).val =
      simplexLongEdge n ▷ T ≫ uncurry
        (g ≫ s.val ≫ pullback.fst (orderedCoreEval (liftedSimplexVertices.{u} (n + 1)) X)
          (orderedCorePoint (a ∘ ULift.down)) ≫
          (equivalenceCore ((ihom (Δ[n + 2] : SSet.{u})).obj X)).ι) := by
  simpa only [compositionOfSection, Category.assoc] using
    fixedVertexLongEdge_cylinder n a (g ≫ s.val)

end LeanFormalizations.Quasicategories.SimplexCoordinate.FixedVertexCore
