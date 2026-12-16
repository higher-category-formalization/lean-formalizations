module

import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import LeanFormalizations.InfinityCosmos.PrescribedExtensionComparison
import LeanFormalizations.Quasicategories.FinalObjects
import LeanFormalizations.Quasicategories.EquivalenceCoreUniversalProperty
import LeanFormalizations.Quasicategories.SectionSpaceRestriction
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation
import LeanFormalizations.CompleteSegalSpaces.ModelCosmologicalBiequivalence

/-!
# Tests of prescribed extensions

The walking arrow has no edge returning from 1 to 0. Its reversed boundary stays
unfillable under any categorical equivalence of targets. The coherent nerve tests
also use varying boundaries and check both projections of the actual comparison.

We use Mathlib under Apache-2.0 (see `LICENSES/Mathlib-Apache-2.0.txt`).
* [Simplex monotonicity][simplex], [faces][faces] and [the nerve comparison][ordinal]
  by Johan Commelin, Kim Morrison, Adam Topaz and Joël Riou, copyright (c) 2021 Kim Morrison.
* [Boundary inclusions][boundary] by Johan Commelin, Kim Morrison and Adam Topaz,
  copyright (c) 2021 Kim Morrison.
* [The nerve quasicategory instance][nerve] by Johan Commelin, Emily Riehl and Nick Ward,
  copyright (c) 2024 Nick Ward.

[simplex]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/StdSimplex.lean#L79-L83
[faces]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/StdSimplex.lean#L327-L341
[ordinal]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/StdSimplex.lean#L438-L447
[boundary]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/Boundary.lean#L170-L180
[nerve]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/Quasicategory/Nerve.lean#L28-L33
-/

open CategoryTheory Limits MonoidalClosed SimplicialCategory
open scoped Simplicial SSet.modelCategoryQuillen

namespace LeanFormalizations.PrescribedExtensionComparisonTests
open SSet Quasicategories CompleteSegalSpaces

noncomputable section

private def reverseBoundary : (∂Δ[1] : SSet.{0}) ⟶ Δ[1] :=
  boundaryOneOfVertices (stdSimplex.obj₀Equiv.symm 1) (stdSimplex.obj₀Equiv.symm 0)

private theorem noReverseEdge (e : (Δ[1] : SSet.{0}) ⟶ Δ[1])
    (he : (boundary 1).ι ≫ e = reverseBoundary) : False := by
  have faces (i : Fin 2) :
      stdSimplex.δ i ≫ e = if i = 0 then SSet.const (stdSimplex.obj₀Equiv.symm 0)
        else SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
    rw [← boundary.ι_ι, Category.assoc, he]
    simpa only [reverseBoundary, SSet.yonedaEquiv_const] using
      boundaryOneOfVertices_face
        (SSet.const (stdSimplex.obj₀Equiv.symm 1) : (Δ[0] : SSet.{0}) ⟶ Δ[1])
        (SSet.const (stdSimplex.obj₀Equiv.symm 0)) i
  have src := congrArg SSet.yonedaEquiv (faces 1)
  have tgt := congrArg SSet.yonedaEquiv (faces 0)
  simp only [stdSimplex.yonedaEquiv_δ_comp, show (1 : Fin 2) ≠ 0 by decide,
    ↓reduceIte, SSet.yonedaEquiv_const] at src tgt
  have h := stdSimplex.monotone_apply (SSet.yonedaEquiv e) (show (0 : Fin 2) ≤ 1 by decide)
  change stdSimplex.obj₀Equiv ((Δ[1] : SSet.{0}).δ 1 (SSet.yonedaEquiv e)) ≤
    stdSimplex.obj₀Equiv ((Δ[1] : SSet.{0}).δ 0 (SSet.yonedaEquiv e)) at h
  rw [src, tgt, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) h

local instance : (Δ[0] : SSet.{0}).KanComplex := kanComplex_standardPoint

/-- The forward boundary is filled by the identity map of Δ[1] and stays filled after postcomposition. -/
theorem forwardVertex {Q : SSet.{0}} (m : (Δ[1] : SSet.{0}) ⟶ Q) :
    let i := (boundary.{0} 1).ι
    let b := (equivalenceCoreLiftEquiv Δ[0] ((ihom (∂Δ[1] : SSet.{0})).obj Δ[1])).symm
      (functionSpaceDiagramPoint i)
    Nonempty ((Δ[0] : SSet.{0}) ⟶ prescribedExtensions i b) ∧
    Nonempty ((Δ[0] : SSet.{0}) ⟶ prescribedExtensions i (b ≫ extensionCorePostcomp _ m)) := by
  intro i b
  let e := (equivalenceCoreLiftEquiv Δ[0] ((ihom (Δ[1] : SSet.{0})).obj Δ[1])).symm
    (functionSpaceDiagramPoint (𝟙 Δ[1]))
  have h : e ≫ extensionCoreRestriction i Δ[1] = 𝟙 _ ≫ b := by
    rw [Category.id_comp]
    apply (equivalenceCoreLiftEquiv _ _).injective
    unfold b
    rw [Equiv.apply_symm_apply]
    change (e ≫ equivalenceCoreMap ((pre i).app Δ[1])) ≫ _ = _
    rw [Category.assoc, equivalenceCoreMap_ι, ← Category.assoc]
    change (equivalenceCoreLiftEquiv _ _) e ≫ _ = _
    unfold e
    rw [Equiv.apply_symm_apply]
    apply SSet.yonedaEquiv.injective
    simp only [SSet.yonedaEquiv_comp, functionSpaceDiagramPoint, Equiv.apply_symm_apply,
      functionSpaceVertexEquiv_pre, Category.comp_id]
  let x := pullback.lift e (𝟙 _) h
  exact ⟨⟨x⟩, ⟨x ≫ prescribedExtensionMap i m b⟩⟩

private def prescribed : (Δ[0] : SSet.{0}) ⟶ extensionCore ∂Δ[1] Δ[1] :=
  (equivalenceCoreLiftEquiv _ _).symm (functionSpaceDiagramPoint reverseBoundary)

/-- No vertex lies above the boundary going from 1 to 0 in the walking arrow. -/
theorem emptyReverseFiber :
    IsEmpty ((Δ[0] : SSet.{0}) ⟶ prescribedExtensions (boundary 1).ι prescribed) := by
  constructor
  intro x
  let r := equivalenceCoreMap ((pre (boundary.{0} 1).ι).app Δ[1])
  let p := x ≫ pullback.fst r prescribed
  have hp : p ≫ r = prescribed := by
    unfold p
    rw [Category.assoc, pullback.condition, ← Category.assoc,
      stdSimplex.isTerminalObj₀.hom_ext (x ≫ pullback.snd r prescribed) (𝟙 _), Category.id_comp]
  have hn := congrArg (fun z ↦ z ≫ (equivalenceCore ((ihom (∂Δ[1] : SSet.{0})).obj Δ[1])).ι) hp
  change (p ≫ r) ≫ _ = (equivalenceCoreLiftEquiv _ _) _ at hn
  unfold r prescribed at hn
  rw [Equiv.apply_symm_apply, Category.assoc, equivalenceCoreMap_ι, ← Category.assoc] at hn
  let g := p ≫ (equivalenceCore ((ihom (Δ[1] : SSet.{0})).obj Δ[1])).ι
  obtain ⟨e, he⟩ := (functionSpaceVertexEquiv Δ[1] Δ[1]).surjective (SSet.yonedaEquiv g)
  apply noReverseEdge e
  apply (functionSpaceVertexEquiv _ _).injective
  rw [← functionSpaceVertexEquiv_pre, he, ← SSet.yonedaEquiv_comp]
  rw [hn, functionSpaceDiagramPoint, Equiv.apply_symm_apply]

/-- An equivalence of targets cannot produce a reverse edge with those prescribed ends. -/
theorem emptyReverseFiberAfterChange {Q : SSet.{0}} [Q.Quasicategory] (m : (Δ[1] : SSet.{0}) ⟶ Q)
    (hm : categoricalEquivalences m) :
    IsEmpty ((Δ[0] : SSet.{0}) ⟶ prescribedExtensions (boundary 1).ι
      (prescribed ≫ extensionCorePostcomp _ m)) := by
  let : Quasicategory (Δ[1] : SSet.{0}) := by
    let e := stdSimplex.isoNerve.{0} 1
    constructor
    intro d j f h₀ hd
    obtain ⟨g, hg⟩ := Quasicategory.hornFilling h₀ hd (f ≫ e.hom)
    exact ⟨g ≫ e.inv, by rw [← Category.assoc, ← hg, Category.assoc, e.hom_inv_id, Category.comp_id]⟩
  obtain ⟨inv, _⟩ :=
    hasSimplicialHomotopyInverse_prescribedExtensionMap (boundary 1).ι m prescribed hm
  exact ⟨fun p ↦ emptyReverseFiber.false (p ≫ inv)⟩

attribute [local instance high + 1] nativeQCatEnrichment nativeNerveQCatEnrichedCategory

/-- Apply the actual coherent nerve comparison to a prescribed boundary at a point. -/
theorem nerveAtPoint (U V : QCat.{0}) (n : ℕ)
    (b : (Δ[0] : SSet.{0}) ⟶ extensionCore ∂Δ[n] (sHom U V)) :
    HasSimplicialHomotopyInverse
      (coherentNerveCosmologicalFunctor.boundaryExtensionMap U V n b) :=
  coherentNerveCosmologicalFunctor.hasSimplicialHomotopyInverse_boundaryExtensionMap U V n b
    (coherentNerveCosmologicalFunctor_isBiequivalence.localEquivalence U V)

/-- Vary a triangle boundary over its entire core, retaining the same parameter on the nose. -/
theorem nerveTriangleFamily (U V : QCat.{0}) :
    let b := 𝟙 (extensionCore (∂Δ[2] : SSet.{0}) (sHom U V))
    let m := coherentNerveCosmologicalFunctor.enriched.map U V
    let i := (boundary.{0} 2).ι
    let c := coherentNerveCosmologicalFunctor.boundaryExtensionMap U V 2 b
    HasSimplicialHomotopyInverse c ∧
      c ≫ pullback.snd _ _ = pullback.snd (extensionCoreRestriction i (sHom U V)) b ∧
      c ≫ pullback.fst _ _ =
        pullback.fst (extensionCoreRestriction i (sHom U V)) b ≫ extensionCorePostcomp Δ[2] m := by
  intro b m i c
  let : Quasicategory (sHom U V) :=
    quasicategoryInfinityCosmos.functorSpaceQuasicategory U V
  let : (extensionCore (∂Δ[2] : SSet.{0}) (sHom U V)).KanComplex :=
    kanComplex_equivalenceCore _
  exact ⟨coherentNerveCosmologicalFunctor.hasSimplicialHomotopyInverse_boundaryExtensionMap U V 2 b
    (coherentNerveCosmologicalFunctor_isBiequivalence.localEquivalence U V),
    prescribedExtensionMap_snd i m b, prescribedExtensionMap_fst i m b⟩

end

end LeanFormalizations.PrescribedExtensionComparisonTests
