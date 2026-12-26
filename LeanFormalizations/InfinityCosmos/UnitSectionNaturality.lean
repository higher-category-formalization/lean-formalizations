module

public import LeanFormalizations.InfinityCosmos.UnitChoiceImages
public import LeanFormalizations.InfinityCosmos.UnitSectionComponents
public import LeanFormalizations.Quasicategories.SectionSpaceRestriction
public import LeanFormalizations.Quasicategories.TrivialFibrationIsoClasses

/-!
# Comparing choices of counits across models

For the one-triangle part of adjunction-lifts §2, a section over units
selects counits and actual right triangles of *Elements* Definition 2.1.1.
Compare two independent choices along an enriched change of model. The
homotopy lies in the triples, over the prescribed image unit.
-/

public section

open CategoryTheory SimplicialCategory Limits MonoidalCategory MonoidalClosed
open SSet MorphismProperty CartesianMonoidalCategory HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen

universe v u w

namespace LeanFormalizations.InfinityCosmos.AdjunctionTriangles.UnitChoices

open HomotopyTwoCategory Quasicategories PrescribedTriangle

noncomputable section

section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {X Y : C}
  (f : of X ⟶ of Y) (g : of Y ⟶ of X)
  [Quasicategory (sHom X X)] [Quasicategory (sHom Y Y)]
  [Quasicategory (sHom Y X)] [Quasicategory (sHom X Y)]

/-- The whole space of choices over a prescribed unit family. Apply to
the identity to obtain the contractible space of global sections. -/
theorem contractible_sections {T : SSet.{v}}
    (a : T ⟶ (eligibleUnitRepresentatives f g : SSet)) :
    (monomorphisms SSet).rlp (terminal.from (sectionSpace (unit f g) a)) := by
  have p : (monomorphisms SSet).rlp ((ihom T).map (unit f g)) := by
    intro K L j hj
    have : Mono j := hj
    have hm : Mono ((tensorLeft T).map j) :=
      (CartesianMonoidalCategory.preservesMonomorphisms_tensorLeft T).preserves j
    exact ((ihom.adjunction T).hasLiftingProperty_iff j (unit f g)).1
      (trivial_unit f g _ hm)
  have q := (monomorphisms SSet).rlp.of_isPullback
    (IsPullback.of_hasPullback _ (functionSpaceDiagramPoint a)) p
  let e := stdSimplex.isTerminalObj₀.uniqueUpToIso terminalIsTerminal
  have h := (monomorphisms SSet).rlp.comp_mem _ e.hom q (rlp_of_isIso _ _)
  rwa [terminal.hom_ext (_ ≫ e.hom) (terminal.from (sectionSpace (unit f g) a))] at h

end

variable {C : Type u} {D : Type w} [Category.{v} C] [Category.{v} D]
  [SimplicialCategory C] [SimplicialCategory D]
  (F : EnrichedFunctor SSet.{v} C D) {X Y : C}
  (f : of X ⟶ of Y) (g : of Y ⟶ of X)
  [Quasicategory (sHom X X)] [Quasicategory (sHom X Y)]
  [Quasicategory (sHom Y X)] [Quasicategory (sHom Y Y)]
  [Quasicategory (sHom (F.obj X) (F.obj X))] [Quasicategory (sHom (F.obj X) (F.obj Y))]
  [Quasicategory (sHom (F.obj Y) (F.obj X))] [Quasicategory (sHom (F.obj Y) (F.obj Y))]
  (hXX : categoricalEquivalences (F.map X X))
  (hXY : categoricalEquivalences (F.map X Y))
  (hYX : categoricalEquivalences (F.map Y X))
  (hYY : categoricalEquivalences (F.map Y Y))

local notation "Ff" => imageArrow F f
local notation "Fg" => imageArrow F g
local notation "k" => eligibleUnitRepresentativesMap F f g hXX hXY hYX hYY
local notation "r" => eligibleCounitRepresentativesMap F f g hXX hXY hYX hYY
local notation "M" => image F f g hXX hXY hYX hYY
local notation "U" => (eligibleUnitRepresentatives f g : SSet)
local notation "U'" => (eligibleUnitRepresentatives Ff Fg : SSet)

theorem image_toCounit : M ≫ toCounit Ff Fg = toCounit f g ≫ r := by
  rw [← cancel_mono (eligibleCounitRepresentatives Ff Fg).ι, Category.assoc, toCounit_ι,
    image_counit, Category.assoc (toCounit f g), eligibleCounitRepresentativesMap_ι,
    ← Category.assoc (toCounit f g),
    toCounit_ι]

/-- A coherent homotopy in the space of triples, with constant unit
coordinate. The counit endpoints use the actual maps of eligible spaces. -/
theorem section_comparison (s : U ⟶ obj f g) (t : U' ⟶ obj Ff Fg)
  (hs : s ≫ unit f g = 𝟙 _) (ht : t ≫ unit Ff Fg = 𝟙 _) :
    ∃ H : U ⊗ coherentIso ⟶ obj Ff Fg,
      lift (𝟙 _) (SSet.const coherentIso.x₀) ≫ H = s ≫ M ∧
      lift (𝟙 _) (SSet.const coherentIso.x₁) ≫ H = k ≫ t ∧
      H ≫ unit Ff Fg = fst _ _ ≫ k ∧
      lift (𝟙 _) (SSet.const coherentIso.x₀) ≫ H ≫ toCounit Ff Fg =
        (s ≫ toCounit f g) ≫ r ∧
      lift (𝟙 _) (SSet.const coherentIso.x₁) ≫ H ≫ toCounit Ff Fg =
        k ≫ t ≫ toCounit Ff Fg := by
  have h : (s ≫ M) ≫ unit Ff Fg = k := by
    rw [Category.assoc, image_unit, ← Category.assoc, hs, Category.id_comp]
  have h' : (k ≫ t) ≫ unit Ff Fg = k := by rw [Category.assoc, ht, Category.comp_id]
  obtain ⟨H, a, b, c⟩ :=
    exists_coherentHomotopy_over_of_rlp_monomorphisms (trivial_unit Ff Fg) h h'
  refine ⟨H, a, b, c, ?_, ?_⟩
  · rw [← Category.assoc, a, Category.assoc, image_toCounit, Category.assoc]
  · rw [← Category.assoc, b, Category.assoc]

end

end LeanFormalizations.InfinityCosmos.AdjunctionTriangles.UnitChoices
