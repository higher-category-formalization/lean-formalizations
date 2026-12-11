module

public import LeanFormalizations.Quasicategories.PointFatJoinComparison
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Monomorphisms of fat point joins

The fat point join collapses one endpoint of the cylinder. Degreewise,
a monomorphism admits a partial inverse on its image. Use that inverse
on the cylinder and send the other simplices to the distinguished point.
This provides the monomorphisms at the attaching stages in HTT Proposition
4.2.1.2.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

open SSet

/-- The actual map of fat point joins induced by a simplicial
monomorphism is a monomorphism. -/
theorem mono_pointFatJoinMap_of_mono {T U : SSet.{u}} (f : T ⟶ U) [Mono f] :
    Mono (pointFatJoinMap f) := by
  classical
  apply (NatTrans.mono_iff_mono_app _).2
  intro d
  apply (mono_iff_injective _).2
  have hf : Function.Injective (f.app d) :=
    (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app f).1 inferInstance d)
  let p : (Δ[0] : SSet.{u}).obj d := stdSimplex.objEquiv.symm (SimplexCategory.const _ _ 0)
  have point_eq (a : (Δ[0] : SSet.{u}).obj d) : a = p := by
    apply stdSimplex.objEquiv.injective
    ext
    exact congrArg Fin.val (Subsingleton.elim (_ : Fin 1) _)
  let cT := pointFatJoinCylinder T
  let pT := pointFatJoinPoint T
  let w := ((Δ[1] : SSet.{u}) ◁ f)
  let F := (CategoryTheory.evaluation (SimplexCategoryᵒᵖ) (Type u)).obj d
  have push (V : SSet.{u}) : IsPushout
      (F.map (leftCylinderEndpoint 0 V)) (F.map (stdSimplex.isTerminalObj₀.from V))
      (F.map (pointFatJoinCylinder V)) (F.map (pointFatJoinPoint V)) :=
    (IsPushout.of_hasPushout (leftCylinderEndpoint 0 V) (stdSimplex.isTerminalObj₀.from V)).map F
  let back : ((Δ[1] : SSet.{u}) ⊗ U).obj d ⟶ (pointFatJoin T).obj d :=
    ↾fun b ↦ if h : b.2 ∈ Set.range (⇑(f.app d)) then cT.app d (b.1, Classical.choose h)
      else pT.app d p
  have onImage (b : ((Δ[1] : SSet.{u}) ⊗ T).obj d) :
      back (w.app d b) = cT.app d b := by
    obtain ⟨s, t⟩ := b
    change back (s, f.app d t) = cT.app d (s, t)
    have h : f.app d t ∈ Set.range (⇑(f.app d)) := ⟨t, rfl⟩
    have ht : Classical.choose h = t := hf (Classical.choose_spec h)
    change (if h : f.app d t ∈ Set.range (⇑(f.app d)) then cT.app d (s, Classical.choose h)
      else pT.app d p) = _
    rw [dite_eq_left h, ht]
  have compat : F.map (leftCylinderEndpoint 0 U) ≫ back =
      F.map (stdSimplex.isTerminalObj₀.from U) ≫ F.map pT := by
    apply ConcreteCategory.hom_ext
    intro u
    change back ((leftCylinderEndpoint 0 U).app d u) =
      pT.app d ((stdSimplex.isTerminalObj₀.from U).app d u)
    by_cases h : u ∈ Set.range (⇑(f.app d))
    · obtain ⟨t, rfl⟩ := h
      have hw : (leftCylinderEndpoint 0 U).app d (f.app d t) =
          w.app d ((leftCylinderEndpoint 0 T).app d t) := rfl
      rw [hw, onImage]
      have hT := ConcreteCategory.congr_hom (push T).w t
      change cT.app d ((leftCylinderEndpoint 0 T).app d t) =
        pT.app d ((stdSimplex.isTerminalObj₀.from T).app d t) at hT
      rw [hT, point_eq ((stdSimplex.isTerminalObj₀.from T).app d t),
        point_eq ((stdSimplex.isTerminalObj₀.from U).app d (f.app d t))]
    · rw [point_eq ((stdSimplex.isTerminalObj₀.from U).app d u)]
      change (if h : u ∈ Set.range (⇑(f.app d)) then
        cT.app d (((leftCylinderEndpoint 0 U).app d u).1, Classical.choose h)
        else pT.app d p) = _
      rw [dite_eq_right h]
  let r := (push U).desc back (F.map pT) compat
  have hr : F.map (pointFatJoinMap f) ≫ r = 𝟙 _ := by
    apply (push T).hom_ext
    · change F.map cT ≫ F.map (pointFatJoinMap f) ≫ r = F.map cT ≫ 𝟙 _
      rw [← Category.assoc, ← F.map_comp, pointFatJoinMap_onCylinder, F.map_comp,
        Category.assoc]
      change F.map w ≫ F.map (pointFatJoinCylinder U) ≫ r = _
      rw [(push U).inl_desc, Category.comp_id]
      exact ConcreteCategory.hom_ext _ _ onImage
    · change F.map pT ≫ F.map (pointFatJoinMap f) ≫ r = F.map pT ≫ 𝟙 _
      rw [← Category.assoc, ← F.map_comp, pointFatJoinMap_onPoint, Category.comp_id]
      exact (push U).inr_desc _ _ _
  exact fun _ _ h ↦ (ConcreteCategory.congr_hom hr _).symm.trans
    ((congrArg r h).trans (ConcreteCategory.congr_hom hr _))

end LeanFormalizations.Quasicategories
