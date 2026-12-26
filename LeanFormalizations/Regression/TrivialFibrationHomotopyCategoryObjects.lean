module

import LeanFormalizations.Quasicategories.TrivialFibrationHomotopyCategoryObjects
import LeanFormalizations.Quasicategories.Isofibrations
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

open CategoryTheory Limits MorphismProperty
open scoped Simplicial

namespace SSet

private abbrev I := coherentIso.{0}
private noncomputable abbrev projection : (I ⨯ I) ⟶ I := prod.fst

-- The target has two vertices. Ask for the second one as an actual object,
-- rather than choosing any object in its isomorphism class.
example : ∃ z : (I ⨯ I).HomotopyCategory,
    (mapHomotopyCategory projection).obj z = HomotopyCategory.mk coherentIso.x₁ := by
  have hp : (monomorphisms SSet.{0}).rlp projection :=
    (monomorphisms SSet.{0}).rlp.of_isPullback
      (IsPullback.of_hasBinaryProduct' I I).flip coherentIso.rlp_terminal_from
  exact surjective_obj_mapHomotopyCategory_of_rlp_monomorphisms hp
    (HomotopyCategory.mk coherentIso.x₁)

universe u

-- The arbitrary boundary-lifting and categorical trivial-fibration
-- formulations have the same full conclusion on the actual induced functor.
example {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    {p : X ⟶ Y} (hp : modelCategoryQuillen.I.{u}.rlp p) :
    Function.Surjective (mapHomotopyCategory p).obj ∧
      (mapHomotopyCategory p).IsEquivalence :=
  surjective_equivalence_mapHomotopyCategory_of_boundary_rlp hp

example {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    {p : X ⟶ Y} (hp : (categoricalFibrations.{u} ⊓ categoricalEquivalences) p) :
    Function.Surjective (mapHomotopyCategory p).obj ∧
      (mapHomotopyCategory p).IsEquivalence :=
  surjective_equivalence_mapHomotopyCategory_of_categoricalTrivialFibration hp

-- The same nontrivial projection lifts both prescribed target objects
-- literally, with the full induced equivalence for this actual map.
example : ∃ z₀ z₁ : (I ⨯ I).HomotopyCategory,
    (mapHomotopyCategory projection).obj z₀ = HomotopyCategory.mk coherentIso.x₀ ∧
    (mapHomotopyCategory projection).obj z₁ = HomotopyCategory.mk coherentIso.x₁ ∧
    (mapHomotopyCategory projection).IsEquivalence := by
  have hp : (monomorphisms SSet.{0}).rlp projection :=
    (monomorphisms SSet.{0}).rlp.of_isPullback
      (IsPullback.of_hasBinaryProduct' I I).flip coherentIso.rlp_terminal_from
  let : InnerFibration (terminal.from I) :=
    ⟨fun _ _ j hj ↦ coherentIso.rlp_terminal_from j
      (innerHornInclusions_le_monomorphisms _ hj)⟩
  let : I.Quasicategory := (quasicategory_iff_innerFibration I).2 inferInstance
  let : InnerFibration projection :=
    ⟨fun _ _ j hj ↦ hp j (innerHornInclusions_le_monomorphisms _ hj)⟩
  let : (I ⨯ I).Quasicategory := quasicategory_of_innerFibration projection
  have hb : modelCategoryQuillen.I.{0}.rlp projection := by
    rw [← rlp_monomorphisms]
    exact hp
  obtain ⟨hs, he⟩ := surjective_equivalence_mapHomotopyCategory_of_boundary_rlp hb
  obtain ⟨z₀, h₀⟩ := hs (HomotopyCategory.mk coherentIso.x₀)
  obtain ⟨z₁, h₁⟩ := hs (HomotopyCategory.mk coherentIso.x₁)
  exact ⟨z₀, z₁, h₀, h₁, he⟩

#print axioms SSet.surjective_obj_mapHomotopyCategory_of_rlp_monomorphisms

end SSet
