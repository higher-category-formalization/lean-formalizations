module

public import LeanFormalizations.Quasicategories.WalkingCellProducts
public import LeanFormalizations.Quasicategories.SimplicialCategoryGeneratingLifts

/-!
# Fixed-label comparisons for object-adjoining cells

There is a unique fixed-object family on the empty simplicial category and
on the point simplicial category, for every simplicial parameter. Consequently
the original matching pullback for the generating map adjoining one object,
and its new-family mapping space, are terminal. These give the fibration
and comparison properties of an object-adjoining successor without assumptions
on the enriched homs of the target categories.
-/

public section

open CategoryTheory Limits EnrichedCategory HomotopicalAlgebra MorphismProperty SSet
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.Quasicategories.FixedFunctionMappingSpace

open RightMappingComparison SimplicialCategoryGenerators
attribute [local instance] enrichedFunctorCategory

noncomputable section

variable {C D C' D' : SCat.{u}}

set_option backward.isDefEq.respectTransparency false in
/-- The represented families on the empty enriched category, with any
specified object function, form a terminal simplicial set. -/
def emptySpaceIsTerminal (φ : emptyShape.{u} → C) : IsTerminal (space φ) := by
  let fixed (K : SSet.{u}) : Fixed φ K :=
    ⟨emptyIsInitial.to (power K C), by funext x; exact nomatch x⟩
  refine IsTerminal.ofUniqueHom (fun K ↦ (represent φ K).symm (fixed K)) ?_
  intro K m
  apply (represent φ K).injective
  rw [Equiv.apply_symm_apply]
  apply Subtype.ext
  exact emptyIsInitial.hom_ext _ _

set_option backward.isDefEq.respectTransparency false in
/-- A functor from the enriched point with specified object value is unique,
including for a powered target and an arbitrary simplicial parameter. -/
def pointSpaceIsTerminal (φ : pointShape.{u} → C) : IsTerminal (space φ) := by
  let fixed (K : SSet.{u}) : Fixed φ K :=
    ⟨atObject (show power K C from φ PUnit.unit), by funext x; cases x; rfl⟩
  refine IsTerminal.ofUniqueHom (fun K ↦ (represent φ K).symm (fixed K)) ?_
  intro K m
  apply (represent φ K).injective
  rw [Equiv.apply_symm_apply]
  apply Subtype.ext
  apply (pointFunctorEquiv (power K C)).injective
  exact congrFun (represent φ K m).property PUnit.unit

/-- The actual matching pullback for the empty-to-point source map is terminal. -/
def objectMatchingIsTerminal (p : C ⟶ D) (φ : pointShape.{u} → C) :
    IsTerminal (enrichedMatching (fromEmpty pointShape) p φ) := by
  let a := emptySpaceIsTerminal (φ ∘ (fromEmpty pointShape).obj)
  let b := pointSpaceIsTerminal (p.obj ∘ φ)
  let s := emptySpaceIsTerminal (p.obj ∘ φ ∘ (fromEmpty pointShape).obj)
  refine IsTerminal.ofUniqueHom (fun K ↦ pullback.lift (a.from K) (b.from K) (s.hom_ext _ _)) ?_
  intro K m
  apply pullback.hom_ext
  · rw [pullback.lift_fst]
    exact a.hom_ext _ _
  · rw [pullback.lift_snd]
    exact b.hom_ext _ _

/-- The new-family space of an object-adjoining cell is Kan. -/
theorem objectNew_kan (φ : pointShape.{u} → C) : (space φ).KanComplex :=
  (isFibrant_iff_of_isTerminal (𝟙 _) (pointSpaceIsTerminal φ)).2 inferInstance

/-- The original matching space of an object-adjoining cell is Kan. -/
theorem objectMatching_kan (p : C ⟶ D) (φ : pointShape.{u} → C) :
    (enrichedMatching (fromEmpty pointShape) p φ).KanComplex :=
  (isFibrant_iff_of_isTerminal (𝟙 _) (objectMatchingIsTerminal p φ)).2 inferInstance

/-- The original matching comparison is a fibration because its two spaces
are terminal. -/
theorem objectComparison_fibration (p : C ⟶ D) (φ : pointShape.{u} → C) :
    Fibration (enrichedComparison (fromEmpty pointShape) p φ) := by
  let _ : IsIso (enrichedComparison (fromEmpty pointShape) p φ) :=
    isIso_of_isTerminal (pointSpaceIsTerminal φ) (objectMatchingIsTerminal p φ) _
  infer_instance

/-- The actual target postcomposition on the new-family spaces has a
simplicial homotopy inverse. -/
theorem objectNewTarget_inverse (φ : pointShape.{u} → C) (u₀ : C ⟶ C') :
    HasSimplicialHomotopyInverse (post φ u₀) := by
  let _ : IsIso (post φ u₀) := isIso_of_isTerminal (pointSpaceIsTerminal φ)
    (pointSpaceIsTerminal (u₀.obj ∘ φ)) _
  exact hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ (rlp_of_isIso _ _)

variable {p : C ⟶ D} {p' : C' ⟶ D'} {u₀ : C ⟶ C'} {v₀ : D ⟶ D'}

/-- The actual target comparison of the original matching pullbacks has a
simplicial homotopy inverse. -/
theorem objectMatchingTarget_inverse (w : CommSq p u₀ v₀ p') (φ : pointShape.{u} → C) :
    HasSimplicialHomotopyInverse (enrichedMatchingTargetMap (fromEmpty pointShape) w φ) := by
  let _ : IsIso (enrichedMatchingTargetMap (fromEmpty pointShape) w φ) :=
    isIso_of_isTerminal (objectMatchingIsTerminal p φ) (objectMatchingIsTerminal p' (u₀.obj ∘ φ)) _
  exact hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ (rlp_of_isIso _ _)

end

end LeanFormalizations.Quasicategories.FixedFunctionMappingSpace
