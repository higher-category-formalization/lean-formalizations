module

public import LeanFormalizations.Quasicategories.RelativeCellComplexComparison
public import LeanFormalizations.Quasicategories.NormalizedLocalKanComparison
public import Mathlib.CategoryTheory.Retract

/-!
# Ordinary strict extensions along retracts

For a retract of enriched source morphisms, pull the original relative boundary
back along the two retraction legs. An ordinary strict diagonal for the larger
problem restricts along the original section to a diagonal for the original
problem, with both original triangles and unchanged prescribed object function.

Applied to the actual walking-arrow relative cell complex comparison, this
supplies the retract step in the normalized fixed-label part of HTT A.3.2.24.
-/

public section

open CategoryTheory EnrichedCategory HomotopicalAlgebra Limits SSet
open scoped Simplicial SSet.modelCategoryQuillen

universe u w v t

namespace LeanFormalizations.Quasicategories.FixedFunctionMappingSpace

open RightMappingComparison SimplicialWalkingArrow
attribute [local instance] enrichedFunctorCategory

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {A B A' B' C D : SCat.{u}} {f : A ⟶ B} {g : A' ⟶ B'} {p : C ⟶ D} {φ : B → C}
  (a : RetractArrow f g) (b : RelativeBoundary f p φ)

/-- The boundary data on the larger source and codomain obtained by the
actual retraction legs. -/
@[expose] def retractBoundary : RelativeBoundary g p (φ ∘ a.r.right.obj) where
  old := a.r.left ≫ b.old
  lower := a.r.right ≫ b.lower
  old_obj :=
    (congrArg (· ∘ a.r.left.obj) b.old_obj).trans
      (congrArg (fun q : A' ⟶ B ↦ φ ∘ q.obj) a.r_w)
  lower_obj := congrArg (· ∘ a.r.right.obj) b.lower_obj

/-- The two original boundary triangles are compatible on the larger
morphism whenever they are compatible on the original morphism. -/
theorem retractBoundary_comm (h : b.old ≫ p = f ≫ b.lower) :
    (retractBoundary a b).old ≫ p = g ≫ (retractBoundary a b).lower := by
  change (a.r.left ≫ b.old) ≫ p = g ≫ (a.r.right ≫ b.lower)
  rw [Category.assoc, h, ← Category.assoc, a.r_w, Category.assoc]

/-- Pull an ordinary strict diagonal back along the given codomain
retraction. The original boundary equations hold along the larger source. -/
@[expose] def ordinaryExtensionAlongRetraction (β : OrdinaryExtension b) :
    OrdinaryExtension (retractBoundary a b) where
  lift := a.r.right ≫ β.lift
  objects := congrArg (· ∘ a.r.right.obj) β.objects
  source := by
    change g ≫ (a.r.right ≫ β.lift) = a.r.left ≫ b.old
    rw [← Category.assoc, ← a.r_w, Category.assoc, β.source]
  target := by
    change (a.r.right ≫ β.lift) ≫ p = a.r.right ≫ b.lower
    rw [Category.assoc, β.target]

/-- Restrict an actual diagonal on the larger problem along the given
section, recovering the original object function and both original strict
triangles by the two retract identities. -/
@[expose] def ordinaryExtensionAlongSection (β : OrdinaryExtension (retractBoundary a b)) :
    OrdinaryExtension b where
  lift := a.i.right ≫ β.lift
  objects := (congrArg (· ∘ a.i.right.obj) β.objects).trans
    (congrArg (fun q : B ⟶ B ↦ φ ∘ q.obj) a.retract_right)
  source := by
    have hb : g ≫ β.lift = a.r.left ≫ b.old := β.source
    change f ≫ (a.i.right ≫ β.lift) = b.old
    rw [← Category.assoc, ← a.i_w, Category.assoc, hb, ← Category.assoc, a.retract_left, Category.id_comp]
  target := by
    have hb : β.lift ≫ p = a.r.right ≫ b.lower := β.target
    change (a.i.right ≫ β.lift) ≫ p = b.lower
    rw [Category.assoc, hb, ← Category.assoc, a.retract_right]
    exact Category.id_comp _

/-- Pullback of a given ordinary diagonal followed by restriction along the
section recovers the very same ordinary enriched functor. -/
theorem ordinaryExtensionAlongSection_retraction (β : OrdinaryExtension b) :
    ordinaryExtensionAlongSection a b (ordinaryExtensionAlongRetraction a b β) = β := by
  apply OrdinaryExtension.ext
  change a.i.right ≫ (a.r.right ≫ β.lift) = β.lift
  rw [← Category.assoc, a.retract_right]
  exact Category.id_comp _

section Target

variable {C' D' : SCat.{u}} {p' : C' ⟶ D'} {u₀ : C ⟶ C'} {v₀ : D ⟶ D'}
  (w : CommSq p u₀ v₀ p')

/-- Changing targets by the original commuting square commutes with
pulling the original boundary back along the two retraction legs. -/
theorem retractBoundary_target :
    retractBoundary a (targetBoundary w b) = targetBoundary w (retractBoundary a b) := by
  apply relativeBoundary_ext
  · exact (Category.assoc _ _ _).symm
  · exact (Category.assoc _ _ _).symm

/-- Pullback of the chosen diagonal on the compared side is an actual
diagonal for the compared larger boundary. -/
@[expose] def ordinaryComparedExtensionAlongRetraction
    (β : OrdinaryExtension (targetBoundary w b)) :
    OrdinaryExtension (targetBoundary w (retractBoundary a b)) :=
  (retractBoundary_target a b w) ▸ ordinaryExtensionAlongRetraction a (targetBoundary w b) β

variable {J : Type w} [LinearOrder J] [OrderBot J] [SuccOrder J] [WellFoundedLT J]
  [HasLimitsOfSize.{w,w} SSet.{u}]
  {α : J → Type v} {K L : ∀ j, α j → SSet.{u}} {r : ∀ j i, K j i ⟶ L j i}
  (c : RelativeCellComplex.{t} (fun j i ↦ walkingSimplicialArrow.map (r j i)) g)
  (hm : ∀ j i, Mono (r j i)) (h : b.old ≫ p = f ≫ b.lower)
  (localData : RelativeBoundaryDiagram.LocalKanComparison w)

include a c hm h localData in
/-- The fixed-label ordinary strict diagonal transfers along an actual
retract of a supplied relative cell complex of walking-arrow monos. -/
theorem relativeCellComplex_retract_existsOrdinaryExtension
    (β : OrdinaryExtension (targetBoundary w b)) : Nonempty (OrdinaryExtension b) := by
  obtain ⟨β'⟩ := relativeCellComplex_existsOrdinaryExtension c (retractBoundary a b) w hm
    (retractBoundary_comm a b h) localData (ordinaryComparedExtensionAlongRetraction a b w β)
  exact ⟨ordinaryExtensionAlongSection a b β'⟩

end Target

section CommonTarget

variable {C' : SCat.{u}} {p' : C' ⟶ D} {u₀ : C ⟶ C'}
  (w : CommSq p u₀ (𝟙 D) p')
  {J : Type w} [LinearOrder J] [OrderBot J] [SuccOrder J] [WellFoundedLT J]
  [HasLimitsOfSize.{w,w} SSet.{u}]
  {α : J → Type v} {K L : ∀ j, α j → SSet.{u}} {r : ∀ j i, K j i ⟶ L j i}
  (c : RelativeCellComplex.{t} (fun j i ↦ walkingSimplicialArrow.map (r j i)) g)
  (hm : ∀ j i, Mono (r j i)) (h : b.old ≫ p = f ≫ b.lower)

include a c hm h in
/-- The normalized ordinary diagonal step of HTT A.3.2.24 over a common
locally Kan target, for a source retract of a supplied walking-arrow
relative cell complex. Both upper projections are homwise fibrations, and
the comparing functor induces isomorphisms in the Kan homotopy category
on its original hom maps. -/
theorem relativeCellComplex_retract_existsOrdinaryExtension_of_normalized
    (hD : ∀ x y : D, (x ⟶[SSet] y).KanComplex)
    (hp : ∀ x y : C, Fibration (p.map x y))
    (hp' : ∀ x y : C', Fibration (p'.map x y))
    (hu : ∀ x y : C, IsIso (toKanHomotopyCategory.map (u₀.map x y)))
    (β : OrdinaryExtension (targetBoundary w b)) : Nonempty (OrdinaryExtension b) :=
  relativeCellComplex_retract_existsOrdinaryExtension a b w c hm h
    (RelativeBoundaryDiagram.localKanComparison_of_normalized w hD hp hp' hu) β

end CommonTarget
end
end LeanFormalizations.Quasicategories.FixedFunctionMappingSpace
