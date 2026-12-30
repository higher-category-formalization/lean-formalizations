module

import RiehlVerity.InfinityCosmos.DiscreteRestriction
import LeanFormalizations.Quasicategories.EquivalenceCoreUniversalProperty
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# Coherent restriction distinguishes arrows from invertible arrows
-/

open CategoryTheory Limits MonoidalClosed MorphismProperty SSet
open scoped Simplicial

universe v u

namespace LeanFormalizations.InfinityCosmos.DiscreteRestrictionTests

open Quasicategories

-- The arrow 0 → 1 cannot have an inverse in the walking arrow.
example : ¬ (monomorphisms SSet.{0}).rlp ((pre coherentForwardEdge).app (nerve (Fin 2))) := by
  intro h
  let X := nerve (Fin 2)
  let : X.KanComplex := (kanComplex_iff_coherentRestriction X).mpr h
  let e := nerve.edgeMk (homOfLE (show (0 : Fin 2) ≤ 1 by decide))
  obtain ⟨t⟩ := edge_mem_equivalenceCore_iff.mp
    (range_le_equivalenceCore_of_kanComplex (𝟙 X) (Opposite.op ⦋1⦌) ⟨e.edge, rfl⟩)
  exact (show ¬ (1 : Fin 2) ≤ 0 by decide) (leOfHom (nerve.homEquiv t.inv))

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] (K : InfinityCosmos C)

example {T A : C} (hT : IsTerminal T) (x y : T ⟶ A) :
    let E := K.mappingSpace hT x y
    let r := (K.cotensor coherentIso E).restrict (K.cotensor Δ[1] E)
      (SSet.yonedaEquiv.symm coherentIso.hom.edge)
    K.isofibrations r ∧ IsRepresentableEquivalence r :=
  (K.isDiscrete_iff_trivialFibration_coherentRestriction _).mp (K.mappingSpace_isDiscrete hT x y)

example (E : C) (h : IsRepresentableEquivalence (K.coherentRestriction E)) (X : C) :
    (SimplicialCategory.sHom X E).KanComplex :=
  (K.isDiscrete_iff_trivialFibration_coherentRestriction E).mpr
    ⟨K.isofibration_coherentRestriction E, h⟩ X

end LeanFormalizations.InfinityCosmos.DiscreteRestrictionTests
