module

public import LeanFormalizations.Quasicategories.IteratedOvercategory
public import LeanFormalizations.Quasicategories.LimitCones
public import LeanFormalizations.Quasicategories.RightMappingSpaceFinal

/-!
# Restriction from extensions over a limit cone

The overcategory at a final cone vertex projects to the original
overcategory with the right lifting property against all monomorphisms.
The iterated overcategory comparison identifies this projection with
restriction along the diagram inclusion in the whole cone. Pulling
back to any source vertex gives the corresponding property on fibers.

See Lurie, *Higher Topos Theory*, Proposition 1.2.9.2,
Proposition 1.2.12.4, and Definition 1.2.13.4, and Cnossen,
*Stable Homotopy Theory and Higher Algebra*, Definition 1.7.1.
-/

public section

open CategoryTheory Limits MorphismProperty
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

noncomputable section

variable {K X : SSet.{u}}

/-- Restrict an extension of the whole cone to the original diagram. -/
@[expose]
def limitConeRestriction (p : K ⟶ X) (c : (leftJoinExtensions p) _⦋0⦌) :
    leftJoinExtensions (overcategoryConeDiagram p c) ⟶ leftJoinExtensions p :=
  leftJoinExtensionsRestrict (simplicialJoinInr (Δ[0] : SSet.{u}) K)
      (overcategoryConeDiagram p c) ≫
    eqToHom (congrArg leftJoinExtensions (simplicialJoinInr_overcategoryConeDiagram p c))

/-- Restriction retains the projection to the ambient simplicial set. -/
theorem limitConeRestriction_projection (p : K ⟶ X) (c : (leftJoinExtensions p) _⦋0⦌) :
    limitConeRestriction p c ≫ leftJoinExtensionsProjection p =
      leftJoinExtensionsProjection (overcategoryConeDiagram p c) := by
  rw [limitConeRestriction, Category.assoc,
    leftJoinExtensions_transport_projection (simplicialJoinInr_overcategoryConeDiagram p c),
    leftJoinExtensionsRestrict_projection]

/-- Extensions over a limit cone restrict to the original overcategory with
the right lifting property against all monomorphisms. -/
theorem rlp_limitConeRestriction {p : K ⟶ X} {c : (leftJoinExtensions p) _⦋0⦌}
    (hc : IsLimitCone p c) :
    (monomorphisms SSet.{u}).rlp (limitConeRestriction p c) := by
  let i := iteratedOvercategoryIso p c
  let π := leftJoinExtensionsProjection (SSet.const c : (Δ[0] : SSet.{u}) ⟶ leftJoinExtensions p)
  have comparison : i.hom ≫ limitConeRestriction p c = π :=
    iteratedOvercategoryIso_hom_comp_restrict p c
  have recover : i.inv ≫ π = limitConeRestriction p c := by
    rw [← comparison, Iso.inv_hom_id_assoc]
  rw [← recover]
  exact (monomorphisms SSet.{u}).rlp.comp_mem i.inv π
    (rlp_of_isIso (monomorphisms SSet.{u}) _) (rlp_leftJoinExtensionsProjection_of_isFinal c hc)

/-- Restrict extensions of the whole cone with prescribed source vertex. -/
def limitConeRestrictionAtVertex (p : K ⟶ X) (c : (leftJoinExtensions p) _⦋0⦌) (x : X _⦋0⦌) :
    pullback (leftJoinExtensionsProjection (overcategoryConeDiagram p c)) (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) ⟶
      pullback (leftJoinExtensionsProjection p) (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) :=
  pullback.lift (pullback.fst _ _ ≫ limitConeRestriction p c) (pullback.snd _ _) (by
    rw [Category.assoc, limitConeRestriction_projection, pullback.condition])

/-- The restriction on strict fibers over a specified source vertex lifts
against all monomorphisms. -/
theorem rlp_limitConeRestrictionAtVertex {p : K ⟶ X} {c : (leftJoinExtensions p) _⦋0⦌}
    (hc : IsLimitCone p c) (x : X _⦋0⦌) :
    (monomorphisms SSet.{u}).rlp (limitConeRestrictionAtVertex p c x) := by
  let s : (Δ[0] : SSet.{u}) ⟶ X := SSet.const x
  let π := leftJoinExtensionsProjection p
  let πc := leftJoinExtensionsProjection (overcategoryConeDiagram p c)
  let r := limitConeRestriction p c
  let m := limitConeRestrictionAtVertex p c x
  have pb : IsPullback (pullback.fst πc s) m r (pullback.fst π s) := by
    refine IsPullback.of_bot ?_ ?_ (IsPullback.of_hasPullback π s)
    · have hs : m ≫ pullback.snd π s = pullback.snd πc s := pullback.lift_snd _ _ _
      rw [hs, limitConeRestriction_projection]
      exact IsPullback.of_hasPullback _ _
    · exact (pullback.lift_fst _ _ _).symm
  exact (monomorphisms SSet.{u}).rlp.of_isPullback pb (rlp_limitConeRestriction hc)

end

end LeanFormalizations.Quasicategories
