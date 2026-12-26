module

import LeanFormalizations.Quasicategories.SimplicialNerveEndpointObjects
import LeanFormalizations.CompleteSegalSpaces.DiscreteFibrations
import Mathlib.AlgebraicTopology.SimplicialCategory.SimplicialObject
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Types.Products
import Mathlib.CategoryTheory.Monoidal.Closed.Cartesian

/-! The mixed-universe example uses the full simplicially enriched category of
small Kan complexes, with the empty and one-point complexes as endpoints. -/

open CategoryTheory ConcreteCategory EnrichedCategory EnrichedOrdinaryCategory
  HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed Opposite
open scoped Simplicial SSet.modelCategoryQuillen

namespace LeanFormalizations.Quasicategories

open AugmentedSimplexCategory EnrichedOver SSet

private abbrev SmallKan : Type 1 := ObjectProperty.FullSubcategory SSet.KanComplex.{0}

private def constantKan (A : Type) : SmallKan := by
  let hT : IsTerminal (C := SSet.{0}) ((Functor.const _).obj PUnit) :=
    Functor.isTerminalConst _ Types.isTerminalPUnit
  exact ⟨(Functor.const _).obj A,
    (isFibrant_iff_of_isTerminal (hT.from _) hT).2 (SSet.fibration_of_const _)⟩

private abbrev empty : SmallKan := constantKan PEmpty
private abbrev point : SmallKan := constantKan PUnit

noncomputable example : IsIso (leftJoinExtensionsProjection (nervePoint point)) := by
  apply isIso_leftJoinExtensionsProjection_nervePoint_of_isTerminal (C := SmallKan)
  intro Y
  change IsTerminal ((ihom Y.obj).obj point.obj)
  exact IsTerminal.isTerminalObj (ihom Y.obj) point.obj
    (Functor.isTerminalConst _ Types.isTerminalPUnit)

noncomputable example : IsIso (joinExtensionsProjection (nervePoint empty)) := by
  apply isIso_joinExtensionsProjection_nervePoint_of_isTerminal (C := SmallKan)
  intro Y
  have h₀ : IsInitial empty.obj := isInitialOfNotNonempty fun ⟨x⟩ ↦ (x : PEmpty).elim
  change IsTerminal ((ihom empty.obj).obj Y.obj)
  refine IsTerminal.ofUniqueHom
    (fun T ↦ curry ((h₀.ofStrict (CartesianMonoidalCategory.fst empty.obj T)).to _)) ?_
  intro T f
  apply uncurry_injective
  exact (h₀.ofStrict (CartesianMonoidalCategory.fst empty.obj T)).hom_ext _ _

-- The point is not initial. An isomorphism of the undercategory projection
-- would give an actual edge from the point to the empty Kan complex.
example : ¬ IsIso (joinExtensionsProjection (nervePoint point)) := by
  intro h
  let p := nervePoint point
  let π := joinExtensionsProjection p
  let s := (inv π).app (op ⦋0⦌) (SSet.yonedaEquiv (nervePoint empty))
  let e := joinExtensionsSimplexEquiv p ⦋0⦌
  let t := (e s).val
  have ht₀ : simplicialJoinInl _ _ ≫ t = nervePoint point := (e s).property
  have ht₁ : simplicialJoinInr _ _ ≫ t = nervePoint empty := by
    apply SSet.yonedaEquiv.injective
    exact congr_hom (congr_app (IsIso.inv_hom_id π) (op ⦋0⦌)) (SSet.yonedaEquiv (nervePoint empty))
  let j := simplicialJoinStdIso.{1} 0 0
  let edge := j.inv ≫ t
  let F : EnrichedFunctor SSet.{0} (SimplicialThickening (ULift.{0} (Fin 2))) SmallKan :=
    SSet.yonedaEquiv edge
  let a : SimplicialThickening (ULift.{0} (Fin 2)) := ⟨⟨0⟩⟩
  let b : SimplicialThickening (ULift.{0} (Fin 2)) := ⟨⟨1⟩⟩
  have ha : F.obj a = point := by
    have h₀ : SSet.stdSimplex.map (inl' ⦋0⦌ ⦋0⦌) ≫ edge = nervePoint point := by
      rw [← simplicialJoinStdIso_inl, Category.assoc, show j.hom ≫ edge = t by simp [edge, j], ht₀]
    have h' := congrArg SSet.yonedaEquiv h₀
    rw [← SSet.yonedaEquiv_naturality, yonedaEquiv_nervePoint] at h'
    exact congrArg (fun H ↦ H.obj ⟨⟨0⟩⟩) h'
  have hb : F.obj b = empty := by
    have h₁ : SSet.stdSimplex.map (inr' ⦋0⦌ ⦋0⦌) ≫ edge = nervePoint empty := by
      rw [← simplicialJoinStdIso_inr, Category.assoc, show j.hom ≫ edge = t by simp [edge, j], ht₁]
    have h' := congrArg SSet.yonedaEquiv h₁
    rw [← SSet.yonedaEquiv_naturality, yonedaEquiv_nervePoint] at h'
    exact congrArg (fun H ↦ H.obj ⟨⟨0⟩⟩) h'
  have k : (𝟙_ SSet.{0}) ⟶ (F.obj a ⟶[SSet.{0}] F.obj b) :=
    SimplicialThickening.pathVertex (show a.as ≤ b.as by decide) ≫ F.map a b
  rw [ha, hb] at k
  let f : point ⟶ empty := (eHomEquiv SSet.{0}).symm k
  exact (f.hom.app (op ⦋0⦌) PUnit.unit : PEmpty).elim

end LeanFormalizations.Quasicategories
