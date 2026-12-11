module

public import LeanFormalizations.Quasicategories.EquivalenceCoreUniversalProperty
public import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat
public import Mathlib.CategoryTheory.IsomorphismClasses

import LeanFormalizations.Quasicategories.EdgeSectionEvaluation
import LeanFormalizations.Quasicategories.FilteredCategoricalEquivalence
import LeanFormalizations.Quasicategories.TrivialFibrationIsoClasses

/-!
# Isomorphism classes of the actual equivalence core

Every vertex belongs to the core, and an isomorphism of ambient vertices
is represented by a coherent interval. Its map factors through the core,
so the same two vertices are isomorphic there. See Riehl–Verity,
Corollary 1.1.16 and the maximal Kan subcomplex discussion in §1.1.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty Opposite
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.Quasicategories

open SSet

private theorem kanComplex_coherentInterval : (coherentIso.{u}).KanComplex :=
  (isFibrant_iff _).2 ((SSet.modelCategoryQuillen.fibration_iff _).2
    (antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _ coherentIso.rlp_terminal_from))

/-- The inclusion of the actual equivalence core induces a bijection on isomorphism classes. -/
theorem bijective_hoIsoClasses_equivalenceCore_inclusion (X : SSet.{u}) [X.Quasicategory] :
    Function.Bijective ((hoFunctor ⋙ isomorphismClasses).map (equivalenceCore X).ι) := by
  let K := (equivalenceCore X : SSet.{u})
  let inc : K ⟶ X := (equivalenceCore X).ι
  constructor
  · intro a b h
    induction a using Quotient.inductionOn with
    | _ a =>
      induction b using Quotient.inductionOn with
      | _ b =>
        induction a using HomotopyCategory.rec with
        | mk x =>
          induction b using HomotopyCategory.rec with
          | mk y =>
            obtain ⟨e⟩ : Nonempty (HomotopyCategory.mk (inc.app _ x) ≅
                HomotopyCategory.mk (inc.app _ y)) := Quotient.exact h
            obtain ⟨k, hx, hy⟩ := exists_coherentIso_of_isomorphic_vertices e
            let : (coherentIso.{u}).KanComplex := kanComplex_coherentInterval
            let E := equivalenceCoreLiftEquiv coherentIso.{u} X
            let l : coherentIso.{u} ⟶ K := E.symm k
            have hl : l ≫ inc = k := E.apply_symm_apply _
            have hx' : l.app _ coherentIso.x₀ = x := by
              apply Subtype.ext
              change (l ≫ inc).app (op ⦋0⦌) coherentIso.x₀ = inc.app (op ⦋0⦌) x
              rw [hl, hx]
            have hy' : l.app _ coherentIso.x₁ = y := by
              apply Subtype.ext
              change (l ≫ inc).app (op ⦋0⦌) coherentIso.x₁ = inc.app (op ⦋0⦌) y
              rw [hl, hy]
            apply Quotient.sound
            change Nonempty (HomotopyCategory.mk x ≅ HomotopyCategory.mk y)
            rw [← hx', ← hy']
            let edge := coherentIso.hom.map l
            let inverse := coherentIso.invStructHom.map l
            refine ⟨⟨HomotopyCategory.homMk edge, HomotopyCategory.homMk inverse.inv, ?_, ?_⟩⟩
            · simpa using HomotopyCategory.homMk_comp_homMk inverse.homInvId
            · simpa using HomotopyCategory.homMk_comp_homMk inverse.invHomId
  · intro a
    induction a using Quotient.inductionOn with
    | _ a =>
      induction a using HomotopyCategory.rec with
      | mk x =>
        let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
        let E := equivalenceCoreLiftEquiv (Δ[0] : SSet.{u}) X
        let p := E.symm (SSet.yonedaEquiv.symm x)
        have hp : p ≫ inc = SSet.yonedaEquiv.symm x := E.apply_symm_apply _
        have hx : inc.app _ (SSet.yonedaEquiv p) = x := by
          rw [← SSet.yonedaEquiv_comp, hp, Equiv.apply_symm_apply]
        refine ⟨Quotient.mk _ (HomotopyCategory.mk (SSet.yonedaEquiv p)), ?_⟩
        change Quotient.mk _ (HomotopyCategory.mk (inc.app _ (SSet.yonedaEquiv p))) =
          Quotient.mk _ (HomotopyCategory.mk x)
        rw [hx]

/-- A trivial fibration on the actual cores gives a bijection on the ambient isomorphism classes. -/
theorem bijective_hoIsoClasses_of_rlp_equivalenceCoreMap {X Y : SSet.{u}} [X.Quasicategory]
    [Y.Quasicategory] {f : X ⟶ Y}
    (h : (monomorphisms SSet.{u}).rlp (equivalenceCoreMap f)) :
    Function.Bijective ((hoFunctor ⋙ isomorphismClasses).map f) := by
  let F := hoFunctor ⋙ isomorphismClasses
  have hx := bijective_hoIsoClasses_equivalenceCore_inclusion X
  have hy := bijective_hoIsoClasses_equivalenceCore_inclusion Y
  have hc := bijective_hoIsoClasses_of_rlp_monomorphisms h
  have sq : F.map (equivalenceCore X).ι ≫ F.map f =
      F.map (equivalenceCoreMap f) ≫ F.map (equivalenceCore Y).ι := by
    rw [← F.map_comp, ← F.map_comp, equivalenceCoreMap_ι]
  change Function.Bijective (F.map f)
  constructor
  · intro a b hab
    obtain ⟨a', rfl⟩ := hx.2 a
    obtain ⟨b', rfl⟩ := hx.2 b
    apply congrArg (F.map (equivalenceCore X).ι)
    apply hc.1
    apply hy.1
    have sa := ConcreteCategory.congr_hom sq a'
    have sb := ConcreteCategory.congr_hom sq b'
    exact sa.symm.trans (hab.trans sb)
  · intro b
    obtain ⟨b', rfl⟩ := hy.2 b
    obtain ⟨a', rfl⟩ := hc.2 b'
    exact ⟨F.map (equivalenceCore X).ι a', ConcreteCategory.congr_hom sq a'⟩

end LeanFormalizations.Quasicategories
