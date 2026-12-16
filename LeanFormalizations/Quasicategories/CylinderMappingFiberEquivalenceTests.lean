module

import LeanFormalizations.Quasicategories.CylinderMappingFiberEquivalence
import LeanFormalizations.Quasicategories.CylinderMappingComponents
import LeanFormalizations.Quasicategories.KanHomotopyCategory
import LeanFormalizations.Quasicategories.CoherentCylinder
import LeanFormalizations.CompleteSegalSpaces.ModelCosmologicalBiequivalence
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# Comparisons with coalescing endpoints, empty fibers and the coherent nerve

The projection test uses the same vertex distinction as
`NativeRightKanIdentityInsertionTests`. The empty fiber argument uses the
nerve of the walking arrow as in `EligibleAdjunctionRepresentativesTests`.

Mathlib APIs under Apache-2.0 (see `LICENSES/Mathlib-Apache-2.0.txt`).

* [Walking isomorphism][iso] by Johns Hopkins Category Theory Seminar and Arnoud
  van der Leer (copyright 2026 Johns Hopkins Category Theory Seminar).
* [Nerve edges][nerve] by Joël Riou (copyright 2022), [nerve quasicategories][qc]
  by Johan Commelin, Emily Riehl and Nick Ward (copyright 2024 Nick Ward).
* [Inner fibrations][inner] by Jack McKoen (copyright 2026).

[inner]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/Quasicategory/InnerFibration.lean#L59-L100
[iso]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/CoherentIso.lean#L134-L165
[nerve]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/Nerve.lean#L163-L186
[qc]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/Quasicategory/Nerve.lean#L27-L34
-/

open CategoryTheory Limits SimplicialCategory CartesianMonoidalCategory SSet
open scoped Simplicial

namespace LeanFormalizations.CylinderMappingFiberEquivalenceTests

open Quasicategories InfinityCosmos CompleteSegalSpaces

universe u

noncomputable section

/-- Every family in the target lifts up to a homotopy with the endpoints fixed. -/
theorem liftFamily {Q R T : SSet.{u}} [Q.Quasicategory] [R.Quasicategory]
    (m : Q ⟶ R) (hm : categoricalEquivalences m) (x y : Q _⦋0⦌)
    (b : T ⟶ cylinderMappingFiber (m.app _ x) (m.app _ y)) :
    ∃ a : T ⟶ cylinderMappingFiber x y,
      Nonempty (SSet.Homotopy (a ≫ cylinderMappingFiberMap m x y) b) ∧
      (cylinderMappingFiberHomEquiv _ _ (a ≫ cylinderMappingFiberMap m x y)).val =
        (cylinderMappingFiberHomEquiv x y a).val ≫ m := by
  obtain ⟨t, _, ⟨H⟩⟩ := hasSimplicialHomotopyInverse_cylinderMappingFiberMap m hm x y
  refine ⟨b ≫ t, ?_, cylinderMappingFiberMap_homEquiv _ _ _ _⟩
  simpa only [Category.assoc, Category.comp_id] using KanHomotopyCategory.homotopy_precomp b H

private abbrev p := terminal.from coherentIso.{0}

/-- Both ends collapse, yet the comparison is a homotopy equivalence. -/
theorem collapse :
    coherentIso.x₀.{0} ≠ coherentIso.x₁ ∧
      p.app _ coherentIso.x₀ = p.app _ coherentIso.x₁ ∧
      HasSimplicialHomotopyInverse (cylinderMappingFiberMap p coherentIso.x₀ coherentIso.x₁) := by
  refine ⟨fun e ↦ Bool.false_ne_true (congrArg (fun v : coherentIso.{0} _⦋0⦌ ↦
    WalkingIso.equivBool (v.obj 0)) e), ?_, ?_⟩
  · apply SSet.yonedaEquiv.symm.injective
    exact terminal.hom_ext _ _
  · let : Quasicategory coherentIso.{0} := inferInstanceAs (Quasicategory (nerve WalkingIso))
    let : Quasicategory (⊤_ SSet.{0}) :=
      (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.of_isIso _⟩
    exact hasSimplicialHomotopyInverse_cylinderMappingFiberMap p (categoricalEquivalence_of_rlp_monomorphisms coherentIso.rlp_terminal_from) _ _

/-- The comparison takes the forward edge of the walking isomorphism to its image. -/
theorem collapseRepresentative :
    cylinderMappingFiberVertexEquiv _ _
      ((cylinderMappingFiberMap p coherentIso.x₀ coherentIso.x₁).app _
        ((cylinderMappingFiberVertexEquiv _ _).symm coherentIso.hom)) =
      coherentIso.hom.map p := by
  rw [cylinderMappingFiberVertexEquiv_naturality, Equiv.apply_symm_apply]

private abbrev I := nerve (Fin 2)
private abbrev x : I _⦋0⦌ := nerveEquiv.symm 1
private abbrev y : I _⦋0⦌ := nerveEquiv.symm 0
private abbrev i := lift (𝟙 I) (SSet.const coherentIso.x₀.{0})

private theorem noEdge (v : (cylinderMappingFiber x y) _⦋0⦌) : False :=
  (by decide : ¬ (1 : Fin 2) ≤ 0) (leOfHom (nerve.homEquiv (cylinderMappingFiberVertexEquiv x y v)))

/-- Inserting the initial endpoint of the coherent cylinder preserves an empty fiber. -/
theorem emptyComparison :
    HasSimplicialHomotopyInverse (cylinderMappingFiberMap i x y) ∧
      IsEmpty ((cylinderMappingFiber x y) _⦋0⦌) ∧
      IsEmpty ((cylinderMappingFiber (i.app _ x) (i.app _ y)) _⦋0⦌) := by
  let : InnerFibration (fst I coherentIso.{0}) :=
    ⟨fun _ _ a ha ↦ coherentIso.rlp_cylinder_fst I a (innerHornInclusions_le_monomorphisms _ ha)⟩
  let := quasicategory_of_innerFibration (fst I coherentIso.{0})
  have h := hasSimplicialHomotopyInverse_cylinderMappingFiberMap i (coherentIso.categoricalEquivalence_cylinder_endpoint I coherentIso.x₀) x y
  refine ⟨h, ⟨noEdge⟩, ?_⟩
  obtain ⟨t, _, _⟩ := h
  exact ⟨fun v ↦ noEdge (t.app _ v)⟩

/-- Collapsing the walking arrow also identifies the endpoints. Here the missing
reverse edge prevents the comparison from having a homotopy inverse. -/
theorem collapseArrowFails :
    ¬ HasSimplicialHomotopyInverse (cylinderMappingFiberMap (terminal.from I) x y) := by
  rintro ⟨t, _, _⟩
  let q := terminal.from I
  have he : q.app _ x = q.app _ y := SSet.yonedaEquiv.symm.injective (terminal.hom_ext _ _)
  have e : Edge (q.app _ x) (q.app _ y) := he ▸ Edge.id (q.app _ x)
  exact noEdge (t.app _ ((cylinderMappingFiberVertexEquiv _ _).symm e))

attribute [local instance high + 1] nativeQCatEnrichment nativeNerveQCatEnrichedCategory

private abbrev E := coherentNerveCosmologicalFunctor.{0}.enriched

/-- The local comparison in the coherent nerve biequivalence acts on actual representatives. -/
theorem coherentNerveComparison (X Y : QCat.{0}) (f g : (sHom X Y) _⦋0⦌) :
    HasSimplicialHomotopyInverse (cylinderMappingFiberMap (E.map X Y) f g) := by
  let := quasicategoryInfinityCosmos.functorSpaceQuasicategory X Y
  let := completeSegalSpaceInfinityCosmos.functorSpaceQuasicategory (E.obj X) (E.obj Y)
  exact hasSimplicialHomotopyInverse_cylinderMappingFiberMap (E.map X Y) (coherentNerveCosmologicalFunctor_isBiequivalence.localEquivalence X Y) f g

end

end LeanFormalizations.CylinderMappingFiberEquivalenceTests
