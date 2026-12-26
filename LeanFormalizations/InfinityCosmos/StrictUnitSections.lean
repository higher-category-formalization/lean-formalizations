module

public import LeanFormalizations.InfinityCosmos.UnitChoiceImages
public import LeanFormalizations.InfinityCosmos.UnitSectionNaturality
public import LeanFormalizations.InfinityCosmos.UnitCounitGraph
public import LeanFormalizations.CompleteSegalSpaces.ModelCosmologicalBiequivalence
import all LeanFormalizations.InfinityCosmos.UnitChoiceImages
import all LeanFormalizations.InfinityCosmos.RowZeroRepresentativeLifts

/-!
# Strict lifts of choices over eligible units

For the right triangle of *Elements* Definition 2.1.1 and
[A2 lifts §§1–2](https://github.com/higher-category-formalization/directed-type-theory/blob/f003b1d560874d6623759042babd2cec0be2ade6/okf/phase2/06-adjunction/adjunction-lifts.md),
a prescribed section in the row-zero target admits a strictly compatible
section in complete Segal spaces. We keep the unit fixed when extending
a partial lift. Independent sections still have the homotopy comparison.
-/

public section

open CategoryTheory SimplicialCategory Limits MonoidalCategory MonoidalClosed
open SSet MorphismProperty CartesianMonoidalCategory HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen

universe v u w

namespace LeanFormalizations.InfinityCosmos.AdjunctionTriangles.UnitChoices

open HomotopyTwoCategory Quasicategories PrescribedTriangle

noncomputable section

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
local notation "l" => counitMappingFiberMap F f g
local notation "m" => EnrichedFunctor.map F Y X
local notation "d" => (l ⊗ₘ k)

local notation "M" => UnitChoices.image F f g hXX hXY hYX hYY
local notation "U" => (eligibleUnitRepresentatives f g : SSet)

variable {K L : SSet.{v}} (j : K ⟶ L) [Mono j]
  (x : K ⟶ obj f g) (y : L ⟶ obj (imageArrow F f) (imageArrow F g))

/-- Lift the entire triangle over two *given* source representatives.
Only the hom containing the right triangle needs to lift against monos. -/
theorem lift_over_pair (a : L ⟶ counitMappingFiber f g ⊗ U)
    (hx : x ≫ M = j ≫ y) (ha : x ≫ pair f g = j ≫ a)
    (hy : a ≫ d = y ≫ pair Ff Fg) (hm : (monomorphisms SSet).rlp m) :
    ∃ w : L ⟶ obj f g, j ≫ w = x ∧ w ≫ M = y ∧ w ≫ pair f g = a := by
  let b := boundaryMap f g
  let c := d ≫ boundaryMap Ff Fg
  have e : b ≫ (ihom (∂Δ[2] : SSet)).map m = 𝟙 _ ≫ c := by
    rw [Category.id_comp]
    exact boundary_image F f g hXX hXY hYX hYY
  let p := pullback.map (restriction (sHom Y X)) b
    (restriction (sHom (F.obj Y) (F.obj X))) c ((ihom Δ[2]).map m)
    (𝟙 _) ((ihom (∂Δ[2] : SSet)).map m) ((pre (boundary 2).ι).naturality m).symm e
  have hp : (monomorphisms SSet).rlp p := relative _ _ _ _ e (rlp_of_isIso _ _) hm
  have eq : (y ≫ triangle Ff Fg) ≫ restriction (sHom (F.obj Y) (F.obj X)) = a ≫ c := by
    unfold c triangle
    rw [Category.assoc, pullback.condition, ← Category.assoc a, hy, pair, Category.assoc]
  let z := pullback.lift _ _ eq
  have sq : CommSq x j p z := by
    constructor
    apply pullback.hom_ext
    · have h := congrArg (· ≫ triangle Ff Fg) hx
      rw [Category.assoc, image_triangle, Category.assoc] at h
      unfold p z
      rw [Category.assoc, Category.assoc j, pullback.map, pullback.lift_fst, pullback.lift_fst]
      exact h
    · unfold p z
      rw [Category.assoc, Category.assoc j, pullback.map, pullback.lift_snd,
        pullback.lift_snd, Category.comp_id]
      exact ha
  have := hp j (monomorphisms.infer_property j)
  have h₁ := congrArg (· ≫ pullback.fst _ _) sq.fac_right
  have h₂ := congrArg (· ≫ pullback.snd _ _) sq.fac_right
  simp only [p, z, Category.assoc, pullback.map, pullback.lift_fst, pullback.lift_snd,
    Category.comp_id] at h₁ h₂
  have h : sq.lift ≫ pair f g = a := h₂
  refine ⟨sq.lift, sq.fac_left, ?_, h⟩
  apply pullback.hom_ext
  · rw [Category.assoc]
    change sq.lift ≫ M ≫ triangle Ff Fg = y ≫ triangle Ff Fg
    rw [image_triangle]
    exact h₁
  · rw [Category.assoc]
    change sq.lift ≫ M ≫ pair Ff Fg = y ≫ pair Ff Fg
    rw [image_pair, ← Category.assoc, h, hy]

/-- Keep the unit fixed on all parameters and first lift the counit. -/
theorem lift_over_unit (a : L ⟶ U)
    (hx : x ≫ M = j ≫ y) (ha : x ≫ unit f g = j ≫ a)
    (hy : a ≫ k = y ≫ unit Ff Fg)
    (hc : (monomorphisms SSet).rlp (F.map Y Y)) (hm : (monomorphisms SSet).rlp m) :
    ∃ w : L ⟶ obj f g, j ≫ w = x ∧ w ≫ M = y ∧ w ≫ unit f g = a := by
  have hl : (monomorphisms SSet).rlp l := by
    unfold counitMappingFiberMap
    exact rlp_reindex _ _ _ _ _ hc
  have := hl j (monomorphisms.infer_property j)
  have sq : CommSq (x ≫ counit f g) j l (y ≫ counit Ff Fg) := by
    constructor
    rw [Category.assoc, ← image_counit F f g hXX hXY hYX hYY,
      ← Category.assoc, hx, Category.assoc]
  have h₀ : x ≫ pair f g = j ≫ lift sq.lift a := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc j, lift_fst, sq.fac_left, Category.assoc]
    · rw [Category.assoc j, lift_snd, Category.assoc]
      exact ha
  have h₁ : lift sq.lift a ≫ d = y ≫ pair Ff Fg := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, tensorHom_fst, ← Category.assoc, lift_fst, sq.fac_right,
        Category.assoc]
    · rw [Category.assoc, tensorHom_snd, ← Category.assoc, lift_snd, hy, Category.assoc]
  obtain ⟨w, hw, hw', hw''⟩ :=
    lift_over_pair F f g hXX hXY hYX hYY j x y _ hx h₀ h₁ hm
  exact ⟨w, hw, hw', by rw [unit, ← Category.assoc, hw'', lift_snd]⟩

local notation "r" => eligibleCounitRepresentativesMap F f g hXX hXY hYX hYY

/-- An arbitrary target section lifts to a source section with strictly
commuting triangle and counit comparisons. -/
theorem strict_section
    (t : (eligibleUnitRepresentatives Ff Fg : SSet) ⟶ obj Ff Fg)
    (ht : t ≫ unit Ff Fg = 𝟙 _)
    (hc : (monomorphisms SSet).rlp (F.map Y Y)) (hm : (monomorphisms SSet).rlp m) :
    ∃ s : U ⟶ obj f g, s ≫ unit f g = 𝟙 _ ∧ s ≫ M = k ≫ t ∧
      (s ≫ toCounit f g) ≫ r = k ≫ t ≫ toCounit Ff Fg ∧
      HasSimplicialHomotopyInverse (s ≫ toCounit f g) := by
  obtain ⟨s, _, he, hs⟩ := lift_over_unit F f g hXX hXY hYX hYY (initial.to U)
    (initial.to _) (k ≫ t) (𝟙 _) (initial.hom_ext _ _) (initial.hom_ext _ _)
    (by rw [Category.assoc, ht, Category.id_comp, Category.comp_id]) hc hm
  refine ⟨s, hs, he, ?_, section_equivalence f g s hs⟩
  rw [Category.assoc, ← image_toCounit F f g hXX hXY hYX hYY,
    ← Category.assoc, he, Category.assoc]

end

end LeanFormalizations.InfinityCosmos.AdjunctionTriangles.UnitChoices

namespace LeanFormalizations.CompleteSegalSpaces

open InfinityCosmos HomotopyTwoCategory AdjunctionTriangles Quasicategories

noncomputable section

attribute [local instance high + 1] nativeQCatEnrichment nativeNerveQCatEnrichedCategory

local instance strictCssHom (A B : CompleteSegalSpace.{v}) : (sHom A B).Quasicategory :=
  completeSegalSpaceInfinityCosmos.functorSpaceQuasicategory A B

local instance strictQCatHom (A B : QCat.{v}) : (sHom A B).Quasicategory :=
  quasicategoryInfinityCosmos.functorSpaceQuasicategory A B

local notation "E" => rowZeroNativeEnrichedFunctor
local notation "e" => rowZeroNative_hom_categoricalEquivalence

open UnitChoices

variable {X Y : CompleteSegalSpace.{v}} (f : of X ⟶ of Y) (g : of Y ⟶ of X)

local notation "Ff" => imageArrow E f
local notation "Fg" => imageArrow E g
local notation "k" => eligibleUnitRepresentativesMap E f g (e X X) (e X Y) (e Y X) (e Y Y)
local notation "r" => eligibleCounitRepresentativesMap E f g (e X X) (e X Y) (e Y X) (e Y Y)
local notation "M" => UnitChoices.image E f g (e X X) (e X Y) (e Y X) (e Y Y)

/-- Strict naturality for a suitable choice upstairs along native row zero. -/
theorem rowZero_strict_section
    (t : (eligibleUnitRepresentatives Ff Fg : SSet) ⟶ obj Ff Fg)
    (ht : t ≫ unit Ff Fg = 𝟙 _) :
    ∃ s : (eligibleUnitRepresentatives f g : SSet) ⟶ obj f g,
      s ≫ unit f g = 𝟙 _ ∧ s ≫ M = k ≫ t ∧
      (s ≫ toCounit f g) ≫ r = k ≫ t ≫ toCounit Ff Fg ∧
      HasSimplicialHomotopyInverse (s ≫ toCounit f g) :=
  strict_section E f g (e X X) (e X Y) (e Y X) (e Y Y) t ht (rlp_monomorphisms_rowZeroNative_hom Y Y)
    (rlp_monomorphisms_rowZeroNative_hom Y X)

end

end LeanFormalizations.CompleteSegalSpaces
