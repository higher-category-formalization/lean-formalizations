module

import LeanFormalizations.InfinityCosmos.IconCellRestriction

open CategoryTheory Limits EnrichedCategory MonoidalCategory MorphismProperty SSet
open scoped Simplicial

namespace LeanFormalizations.Quasicategories.IconCellRestrictionTests

open RightMappingComparison FixedFunctionMappingSpace SimplicialWalkingArrow
attribute [local instance] enrichedFunctorCategory
set_option backward.isDefEq.respectTransparency false

noncomputable section

private abbrev cell := walkingSimplicialArrow.map (∂Δ[3].ι : _ ⟶ (Δ[3] : SSet.{0}))
private abbrev labels (X : SSet.{0}) : asSCat (Δ[3] : SSet.{0}) → asSCat X :=
  fun u ↦ match u with
    | .source => .source
    | .target => .target

/-- Prescribe an entire tetrahedron boundary with arbitrary coefficient
quasicategory and varying image, allowing directed noninvertible edges. -/
theorem tetrahedron {X Y : SSet.{0}} [Y.Quasicategory] (t : X ⟶ Y)
    (ht : quasicategoryIsofibrations t) :
    quasicategoryIsofibrations (enrichedComparison cell (walkingSimplicialArrow.map t)
      (labels X)) := by
  refine @Icon.isofibration _ _ _ _ _ _ _ _ _ _ (IsPushout.of_id_snd (f := cell))
    (walkingSimplicialArrow.map t) (labels X) inferInstance ?_ ht
  exact inferInstanceAs Y.Quasicategory

variable {C D : SCat.{0}} (p : C ⟶ D) (x : C)
local notation "φ" => (fun _ : asSCat (Δ[3] : SSet.{0}) ↦ x)

/-- Both labels can be the same object. -/
theorem repeated [Quasicategory (p.obj x ⟶[SSet] p.obj x)]
    (h : quasicategoryIsofibrations (p.map x x)) :
    quasicategoryIsofibrations (enrichedComparison cell p φ) := by
  refine @Icon.isofibration _ _ _ _ _ _ _ _ _ _ (IsPushout.of_id_snd (f := cell))
    p φ inferInstance ?_ h
  exact inferInstanceAs (Quasicategory (p.obj x ⟶[SSet] p.obj x))

/-- A lift retains the parameter subfamily, old diagram and target diagram. -/
theorem relative (h : (monomorphisms SSet).rlp (p.map x x))
    {K L : SSet.{0}} (d : K ⟶ L) [Mono d] (u : K ⟶ space φ)
    (v : L ⟶ space (φ ∘ cell.obj)) (w : L ⟶ space (p.obj ∘ φ))
    (e : v ≫ post _ p = w ≫ pre _ cell)
    (hv : u ≫ pre φ cell = d ≫ v) (hw : u ≫ post φ p = d ≫ w) :
    ∃ z : L ⟶ space φ, d ≫ z = u ∧ z ≫ pre φ cell = v ∧ z ≫ post φ p = w := by
  have := Icon.trivial (IsPushout.of_id_snd (f := cell)) p φ h d (inferInstanceAs (Mono d))
  have sq : CommSq u d (enrichedComparison cell p φ) (pullback.lift v w e) := by
    constructor
    apply pullback.hom_ext <;> simp only [Category.assoc, pullback.lift_fst, pullback.lift_snd, hv, hw]
  refine ⟨sq.lift, sq.fac_left, ?_, ?_⟩
  · rw [← enrichedComparison_fst cell p φ, ← Category.assoc, sq.fac_right, pullback.lift_fst]
  · rw [← enrichedComparison_snd cell p φ, ← Category.assoc, sq.fac_right, pullback.lift_snd]

end

end LeanFormalizations.Quasicategories.IconCellRestrictionTests
