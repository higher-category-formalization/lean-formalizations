module

import LeanFormalizations.InfinityCosmos.FiniteCommonPullback
import LeanFormalizations.InfinityCosmos.IdentityAdjunctionTetrahedra
import LeanFormalizations.CompleteSegalSpaces.ModelCosmologicalBiequivalence
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
Test the two separate parameter families and their matching condition in the native
models. The [nerve quasicategory](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/Quasicategory/Nerve.lean)
is by Johan Commelin, Emily Riehl and Nick Ward (Mathlib, Apache-2.0).
-/

open CategoryTheory MonoidalCategory SimplicialCategory SSet HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen

namespace LeanFormalizations.FiniteCommonPullbackTests

open InfinityCosmos HomotopyTwoCategory AdjunctionTriangles CompleteSegalSpaces Quasicategories
open FiniteStage

noncomputable section

attribute [local instance high + 1] nativeQCatEnrichment nativeNerveQCatEnrichedCategory

private abbrev E := coherentNerveCosmologicalFunctor.{0}.enriched

local instance source (U V : QCat.{0}) : (sHom U V).Quasicategory :=
  quasicategoryInfinityCosmos.functorSpaceQuasicategory U V

local instance target (U V : CompleteSegalSpace.{0}) : (sHom U V).Quasicategory :=
  completeSegalSpaceInfinityCosmos.functorSpaceQuasicategory U V

local notation "V" => SimplicialCategory.homEquiv'

variable {X Y : QCat.{0}} (f : of X ⟶ of Y) (g : of Y ⟶ of X)
  (η : (sHom X X).Edge (V X X (𝟙 (of X))) (V X X (f ≫ g)))
  (ε : (sHom Y Y).Edge (V Y Y (g ≫ f)) (V Y Y (𝟙 (of Y))))

local notation "Ff" => imageArrow E f
local notation "Fg" => imageArrow E g
local notation "η'" => imageUnit f g η E
local notation "ε'" => imageCounit f g ε E

open JointTetrahedron.Relative

theorem reassemble {K : SSet.{0}}
    (a : K ⟶ omegaSpace f g η ε) (b : K ⟶ tauSpace f g η ε)
    (e : a ≫ omegaFace f g η ε = b ≫ tauFace f g η ε) :
    ∃! z : K ⟶ spaceOverTriangles f g η ε,
      z ≫ toOmega f g η ε = a ∧ z ≫ toTau f g η ε = b := by
  have h := commonPullback f g η ε
  exact ⟨h.lift a b e, ⟨h.lift_fst .., h.lift_snd ..⟩,
    fun _ hz ↦ h.hom_ext (hz.1.trans (h.lift_fst ..).symm)
      (hz.2.trans (h.lift_snd ..).symm)⟩

theorem coherentNerve :
    Fibration (omegaFace f g η ε) ∧ Fibration (tauFace f g η ε) ∧
    Fibration (toTau Ff Fg η' ε') ∧ Fibration (toOmega Ff Fg η' ε') := by
  have h := commonPullback Ff Fg η' ε'
  exact ⟨fibration_omegaFace f g η ε, fibration_tauFace f g η ε,
    (modelCategoryQuillen.fibration_iff _).2 (modelCategoryQuillen.J.rlp.of_isPullback h
      ((modelCategoryQuillen.fibration_iff _).1 (fibration_omegaFace Ff Fg η' ε'))),
    (modelCategoryQuillen.fibration_iff _).2 (modelCategoryQuillen.J.rlp.of_isPullback h.flip
      ((modelCategoryQuillen.fibration_iff _).1 (fibration_tauFace Ff Fg η' ε')))⟩

private abbrev A : QCat.{0} := ⟨nerve (Fin 2), inferInstance⟩
private abbrev i : of A ⟶ of A := 𝟙 (of A)
local notation "u" => Identity.unit A
local notation "c" => Identity.counit A

theorem walkingArrow :
    ∃ (a : Δ[1] ⟶ omegaSpace i i u c) (b : Δ[1] ⟶ tauSpace i i u c),
      a ≫ omegaFace i i u c = b ≫ tauFace i i u c := by
  obtain ⟨α, β, _, _, ⟨z⟩⟩ := Identity.diagonal A (Edge.CompStruct.idCompId _)
  let w : Δ[1] ⟶ spaceOverTriangles i i u c := SSet.const z ≫ (fiber i i _ _ α β).choose
  exact ⟨w ≫ toOmega i i u c, w ≫ toTau i i u c, by
    rw [Category.assoc w, Category.assoc w, (commonPullback i i u c).w]⟩

end

end LeanFormalizations.FiniteCommonPullbackTests
