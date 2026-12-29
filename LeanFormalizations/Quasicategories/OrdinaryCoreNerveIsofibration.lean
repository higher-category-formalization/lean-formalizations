module

public import LeanFormalizations.Quasicategories.Isofibrations
public import Mathlib.CategoryTheory.Core

import LeanFormalizations.Quasicategories.HomotopyGroupoidCriterion
import LeanFormalizations.Quasicategories.InnerHornOrdinaryNerve
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction

/-!
# Isofibrations of the ordinary core inclusion

An isomorphism with specified source lifts through the core inclusion. On
nerves, the walking-isomorphism lift factors through the same ordinary core.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty
open scoped Simplicial SSet.modelCategoryQuillen

universe v u

namespace LeanFormalizations

/-- The ordinary core inclusion lifts an isomorphism from a specified source
object to the core object of its prescribed ambient target. -/
theorem coreInclusion_liftsIso {C : Type u} [Category.{v} C]
    {x : Core C} {y : C} (e : (Core.inclusion C).obj x ≅ y) :
    ∃ lift : x ≅ Core.mk y, (Core.inclusion C).mapIso lift = e :=
  ⟨Core.isoMk e, Iso.ext rfl⟩

end LeanFormalizations

namespace SSet

open LeanFormalizations.Quasicategories

/-- The actual nerve of the ordinary core inclusion is a quasicategorical isofibration. -/
theorem quasicategoryIsofibrations_nerveMap_coreInclusion (C : Type u) [SmallCategory C] :
    quasicategoryIsofibrations (nerveMap (Core.inclusion C)) := by
  let I := (Core.inclusion C).toCatHom
  refine (quasicategoryIsofibrations_iff _).2 ⟨ordinaryNerveMap_innerFibration _, ⟨?_⟩⟩
  intro f g sq
  let K := coherentIso.{u}
  have hK : K.KanComplex :=
    (isFibrant_iff _).2 ((SSet.modelCategoryQuillen.fibration_iff _).2
      (antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _ coherentIso.rlp_terminal_from))
  let : IsGroupoid K.HomotopyCategory :=
    ((kanComplex_iff_quasicategory_and_isGroupoid K).mp hK).2
  let : Groupoid.{u} K.HomotopyCategory := Groupoid.ofIsGroupoid
  let G := (nerveAdjunction.homEquiv K (Cat.of C)).symm g
  let H : hoFunctor.obj K ⟶ Cat.of (Core C) := (Core.functorToCore G.toFunctor).toCatHom
  let l : coherentIso.{u} ⟶ nerve (Core C) := nerveAdjunction.homEquiv K (Cat.of (Core C)) H
  have hHI : H ≫ I = G := rfl
  have hl : l ≫ nerveMap (Core.inclusion C) = g := by
    change (nerveAdjunction.homEquiv K (Cat.of (Core C))) H ≫ nerveFunctor.map I = g
    rw [← nerveAdjunction.homEquiv_naturality_right, hHI]
    exact (nerveAdjunction.homEquiv K (Cat.of C)).apply_symm_apply g
  have h : (coherentIso.sourceInclusion ≫ l) ≫ nerveMap (Core.inclusion C) =
      f ≫ nerveMap (Core.inclusion C) := by
    rw [Category.assoc, hl, sq.w]
  have hv := congrArg (fun k : (Δ[0] : SSet.{u}) ⟶ nerve C ↦ nerveEquiv (yonedaEquiv k)) h
  refine CommSq.HasLift.mk' ⟨l, yonedaEquiv.injective (nerveEquiv.injective ?_), hl⟩
  exact congrArg Core.mk hv

end SSet
