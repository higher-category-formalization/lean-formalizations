module

public import LeanFormalizations.Quasicategories.WalkingCellProducts
public import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration
import LeanFormalizations.Quasicategories.InternalHomPushout
import LeanFormalizations.InfinityCosmos.QuasicategoryPullbacks
import LeanFormalizations.InfinityCosmos.CoherentBoundaryLeibnizLifting
import LeanFormalizations.InfinityCosmos.LeibnizCotensor

/-!
# Simultaneous walking hom attachments for icons

For the coproduct step of Riehl–Verity, *Homotopy coherent adjunctions
and the formal theory of monads*, 4.4.2, each occurrence has its own
local lifting test. First obtain Joyal fibrations of the local matching
maps, then take the actual product. This avoids assuming that a space of
diagrams with relations has already been shown to be a quasicategory.
-/

public section

open HomotopicalAlgebra CategoryTheory Limits EnrichedCategory MonoidalCategory MorphismProperty SSet
open scoped Simplicial

universe u v w

namespace LeanFormalizations.Quasicategories.FixedFunctionMappingSpace.Icon

open RightMappingComparison SimplicialWalkingArrow
attribute [local instance] enrichedFunctorCategory

noncomputable section

private theorem local_comparison {A B X Y : SSet.{u}} (i : A ⟶ B) [Mono i]
    (t : X ⟶ Y) [Y.Quasicategory] (ht : quasicategoryIsofibrations t) :
    categoricalFibrations (KanGeneratorSquare.comparison i t) := by
  let d := Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom i t
  let : InnerFibration t := ((quasicategoryIsofibrations_iff t).mp ht).1
  let : X.Quasicategory := quasicategory_of_innerFibration t
  let : ((MonoidalClosed.internalHom.obj (Opposite.op A)).obj X).Quasicategory :=
    inferInstanceAs ((ihom A).obj X).Quasicategory
  let : d.pt.Quasicategory := (quasicategory_and_isofibration_of_isPullback d.isPullback.flip
    (quasicategoryIsofibrations_pre_of_mono i Y)).1
  exact categoricalFibrations_of_quasicategoryIsofibrations (p := d.π)
    (quasicategoryIsofibrations_leibnizCotensor ht d)

variable {α : Type v} {K L : α → SSet.{u}} {r : ∀ a, K a ⟶ L a} {X Y C D R : SCat.{u}}
  {f : X ⟶ Y} (c : AttachCells.{w} (fun a ↦ walkingSimplicialArrow.map (r a)) f)
  (φ : c.cofan₂.pt → C) (p : C ⟶ D)

local notation "t" => batchCellHomMap c φ p

/-- Check a right lifting property on each actual occurrence in the
supplied coproduct. The indexing universe need not be the hom universe. -/
theorem product_rlp (W : MorphismProperty SSet.{u})
    (h : ∀ a : c.ι, W.rlp (KanGeneratorSquare.comparison (r (c.π a)) (t a))) :
    W.rlp (enrichedComparison c.m p φ) := by
  refine IsStableUnderLimitsOfShape.condition (W := W.rlp) _ _ _ _
    (walkingNewFanIsLimit c φ) (walkingMatchingFanIsLimit c φ p)
    (Discrete.natTrans fun a ↦ KanGeneratorSquare.comparison (r (c.π a.as)) (t a.as))
    (fun a ↦ h a.as) _ ?_
  rintro ⟨a⟩
  exact walkingMatchingProjection_comparison c φ p a

/-- Only homs at the actual target labels are required to be quasicategories. -/
theorem product_categorical (hm : ∀ a : c.ι, Mono (r (c.π a)))
    (hq : ∀ a : c.ι, Quasicategory
      (p.obj (cellLabels c φ a .source) ⟶[SSet] p.obj (cellLabels c φ a .target)))
    (hp : ∀ a : c.ι, quasicategoryIsofibrations (t a)) :
    categoricalFibrations (enrichedComparison c.m p φ) := by
  apply product_rlp c φ p categoricalAnodyneExtensions
  intro a
  let := hm a
  let := hq a
  exact local_comparison _ _ (hp a)

/-- The all-mono case requires no fibrancy hypothesis. -/
theorem product_trivial (hm : ∀ a : c.ι, Mono (r (c.π a)))
    (hp : ∀ a : c.ι, (monomorphisms SSet).rlp (t a)) :
    (monomorphisms SSet).rlp (enrichedComparison c.m p φ) := by
  apply product_rlp c φ p
  intro a
  let := hm a
  exact rlp_monomorphisms_leibnizCotensor (hp a)
    (Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom (r (c.π a)) (t a))

section

variable {k : R ⟶ X} {p' : C ⟶ D} {ψ : Y → C} (b : RelativeBoundary (k ≫ f) p' ψ)
local notation "ℓ" => (ψ ∘ c.g₂.obj)
local notation "v₀" => batchCellHomMap c ℓ p'

include c in
/-- Pass to the strict extension problem with the original lower and
old source functors. No fibrancy assumption on the old space is used. -/
theorem stage_categorical (hm : ∀ a : c.ι, Mono (r (c.π a)))
    (hq : ∀ a : c.ι, Quasicategory
      (p'.obj (cellLabels c ℓ a .source) ⟶[SSet] p'.obj (cellLabels c ℓ a .target)))
    (hp : ∀ a : c.ι, quasicategoryIsofibrations (v₀ a)) :
    categoricalFibrations (stageRestriction f b) :=
  categoricalFibrations.of_isPullback (enrichedSuccessor_isPullback c.isPushout.flip b)
    (product_categorical c ℓ p' hm hq hp)

include c in
/-- Retain all prescribed data when extending a subfamily. -/
theorem stage_trivial (hm : ∀ a : c.ι, Mono (r (c.π a)))
    (hp : ∀ a : c.ι, (monomorphisms SSet).rlp (v₀ a)) :
    (monomorphisms SSet).rlp (stageRestriction f b) :=
  (monomorphisms SSet).rlp.of_isPullback (enrichedSuccessor_isPullback c.isPushout.flip b)
    (product_trivial c ℓ p' hm hp)

end

end

end LeanFormalizations.Quasicategories.FixedFunctionMappingSpace.Icon
