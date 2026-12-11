module

public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import LeanFormalizations.Quasicategories.ConeApexLeftAnodyne
public import LeanFormalizations.Quasicategories.LeftAnodyneOvercategoryRestriction
public import LeanFormalizations.Quasicategories.LimitConeRestriction

/-!
# The representable comparison for a limit cone

An extension of the entire limit cone with fixed source restricts to a
right mapping simplex into the apex and to a cone with the same source.
Both restrictions lift against every monomorphism. A section of the first
restriction gives a categorical equivalence to the fixed-source cones.

See Lurie, *Higher Topos Theory*, Proposition 1.2.9.2, Definition 1.2.13.4,
and §2.1.2, and Cnossen, *Stable Homotopy Theory and Higher Algebra*,
Definition 1.7.1.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

noncomputable section

variable {K X : SSet.{u}}

/-- The apex vertex obtained by restricting the cone along its left inclusion. -/
def limitConeApex (p : K ⟶ X) (c : (leftJoinExtensions p) _⦋0⦌) : X _⦋0⦌ :=
  SSet.yonedaEquiv (simplicialJoinInl (Δ[0] : SSet.{u}) K ≫ overcategoryConeDiagram p c)

/-- The apex is the image of the cone vertex under its actual source projection. -/
theorem limitConeApex_eq_projection (p : K ⟶ X) (c : (leftJoinExtensions p) _⦋0⦌) :
    limitConeApex p c = (leftJoinExtensionsProjection p).app (op ⦋0⦌) c := by
  rw [limitConeApex, overcategoryConeDiagram_eq_right]
  rfl

theorem simplicialJoinInl_overcategoryConeDiagram (p : K ⟶ X) (c : (leftJoinExtensions p) _⦋0⦌) :
    simplicialJoinInl (Δ[0] : SSet.{u}) K ≫ overcategoryConeDiagram p c =
      SSet.const (limitConeApex p c) := by
  rw [← SSet.yonedaEquiv_symm_zero]
  exact (SSet.yonedaEquiv.symm_apply_apply _).symm

/-- Restrict extensions of the entire chosen cone to its apex. -/
@[expose]
def limitConeApexRestriction (p : K ⟶ X) (c : (leftJoinExtensions p) _⦋0⦌) :
    leftJoinExtensions (overcategoryConeDiagram p c) ⟶
      leftJoinExtensions (SSet.const (limitConeApex p c) : (Δ[0] : SSet.{u}) ⟶ X) :=
  leftJoinExtensionsRestrict (simplicialJoinInl (Δ[0] : SSet.{u}) K) (overcategoryConeDiagram p c) ≫
    eqToHom (congrArg leftJoinExtensions (simplicialJoinInl_overcategoryConeDiagram p c))

/-- Apex restriction retains the projection to the ambient source. -/
theorem limitConeApexRestriction_projection (p : K ⟶ X) (c : (leftJoinExtensions p) _⦋0⦌) :
    limitConeApexRestriction p c ≫
        leftJoinExtensionsProjection (SSet.const (limitConeApex p c) : (Δ[0] : SSet.{u}) ⟶ X) =
      leftJoinExtensionsProjection (overcategoryConeDiagram p c) := by
  rw [limitConeApexRestriction, Category.assoc,
    leftJoinExtensions_transport_projection (simplicialJoinInl_overcategoryConeDiagram p c),
    leftJoinExtensionsRestrict_projection]

/-- Restriction to the apex lifts against all monomorphisms. -/
theorem rlp_limitConeApexRestriction [SSet.Quasicategory X]
    (p : K ⟶ X) (c : (leftJoinExtensions p) _⦋0⦌) :
    (monomorphisms SSet.{u}).rlp (limitConeApexRestriction p c) :=
  (monomorphisms SSet.{u}).rlp.comp_mem _ _
    (rlp_monomorphisms_leftJoinExtensionsRestrict_of_leftAnodyne _
      (leftAnodyneExtensions_simplicialJoinInl_point K) (overcategoryConeDiagram p c))
    (rlp_of_isIso (monomorphisms SSet.{u}) _)

/-- Apex restriction on extensions whose free source has fixed vertex. -/
def limitConeApexRestrictionAtVertex (p : K ⟶ X) (c : (leftJoinExtensions p) _⦋0⦌) (x : X _⦋0⦌) :
    pullback (leftJoinExtensionsProjection (overcategoryConeDiagram p c))
        (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) ⟶
      rightMappingSpace x (limitConeApex p c) :=
  pullback.lift (pullback.fst _ _ ≫ limitConeApexRestriction p c) (pullback.snd _ _) (by
    rw [Category.assoc, limitConeApexRestriction_projection, pullback.condition])

/-- Apex restriction on the strict source fibers lifts against all monomorphisms. -/
theorem rlp_limitConeApexRestrictionAtVertex [SSet.Quasicategory X]
    (p : K ⟶ X) (c : (leftJoinExtensions p) _⦋0⦌) (x : X _⦋0⦌) :
    (monomorphisms SSet.{u}).rlp (limitConeApexRestrictionAtVertex p c x) := by
  let s : (Δ[0] : SSet.{u}) ⟶ X := SSet.const x
  let π := leftJoinExtensionsProjection (SSet.const (limitConeApex p c) : (Δ[0] : SSet.{u}) ⟶ X)
  let πc := leftJoinExtensionsProjection (overcategoryConeDiagram p c)
  let r := limitConeApexRestriction p c
  let m := limitConeApexRestrictionAtVertex p c x
  have pb : IsPullback (pullback.fst πc s) m r (pullback.fst π s) := by
    refine IsPullback.of_bot ?_ ?_ (IsPullback.of_hasPullback π s)
    · have hs : m ≫ pullback.snd π s = pullback.snd πc s := pullback.lift_snd _ _ _
      rw [hs, limitConeApexRestriction_projection]
      exact IsPullback.of_hasPullback _ _
    · exact (pullback.lift_fst _ _ _).symm
  exact (monomorphisms SSet.{u}).rlp.of_isPullback pb (rlp_limitConeApexRestriction p c)

/-- A section of apex restriction gives a categorical equivalence from maps
into the limit to the cones with the same fixed source. -/
theorem exists_limitConeRepresentableComparison [SSet.Quasicategory X]
    {p : K ⟶ X} {c : (leftJoinExtensions p) _⦋0⦌} (hc : IsLimitCone p c) (x : X _⦋0⦌) :
    ∃ s : rightMappingSpace x (limitConeApex p c) ⟶
        pullback (leftJoinExtensionsProjection (overcategoryConeDiagram p c))
          (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X),
      s ≫ limitConeApexRestrictionAtVertex p c x = 𝟙 _ ∧
        SSet.categoricalEquivalences (s ≫ limitConeRestrictionAtVertex p c x) := by
  obtain ⟨s, H, hs, h₀, h₁, _⟩ :=
    SSet.exists_coherentSection_of_rlp_monomorphisms (rlp_limitConeApexRestrictionAtVertex p c x)
  have he := (SSet.categoricalEquivalences_of_coherentDeformationRetraction hs H h₀ h₁).2
  exact ⟨s, hs, SSet.categoricalEquivalences.comp_mem _ _ he
    (SSet.categoricalEquivalence_of_rlp_monomorphisms (rlp_limitConeRestrictionAtVertex hc x))⟩

end

end LeanFormalizations.Quasicategories
