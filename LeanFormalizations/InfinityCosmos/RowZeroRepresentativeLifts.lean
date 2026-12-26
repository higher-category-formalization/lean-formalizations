module

public import LeanFormalizations.InfinityCosmos.JointAdjunctionRepresentatives
public import LeanFormalizations.InfinityCosmos.VaryingAdjunctionTriangles
public import LeanFormalizations.CompleteSegalSpaces.RowZeroLocalEquivalence
public import LeanFormalizations.InfinityCosmos.LeibnizCotensor
import all LeanFormalizations.InfinityCosmos.EligibleAdjunctionComparison
import all LeanFormalizations.Quasicategories.CylinderEndpointInnerFibration
import LeanFormalizations.Quasicategories.CylinderMappingFiberEquivalence
import LeanFormalizations.CompleteSegalSpaces.ModelCosmologicalBiequivalence

/-!
# Strict lifting of unit and counit representatives under row zero

For the unit and counit of *Elements* Definition 2.1.1 and the comparison
of E.2.2(i), apply [A2 lifts §3, rule 1](https://github.com/higher-category-formalization/directed-type-theory/blob/f003b1d560874d6623759042babd2cec0be2ade6/okf/phase2/06-adjunction/adjunction-lifts.md#3-higher-prescriptions-and-relative-images)
to the actual fixed-endpoint cylinders. Pull back on selected components,
first for each eligible edge and then for jointly compatible pairs.
-/

public section

open CategoryTheory Limits SimplicialCategory MonoidalCategory MonoidalClosed
open SSet MorphismProperty CartesianMonoidalCategory
open scoped Simplicial

universe v u w

namespace LeanFormalizations.Quasicategories

noncomputable section

variable {X Y T : SSet.{v}} (x y : X _⦋0⦌)

private def ends (T : SSet.{v}) : T ⟶ (ihom endpointPair).obj X :=
  curry (assembleDiscreteEndpoints (SSet.const x) (SSet.const y))

private theorem ends_pre (a : T ⟶ cylinderMappingFiber x y) :
    a ≫ pullback.fst (arrowEndpoints X) (SSet.const (Y := X ⊗ X) (x, y) : Δ[0] ⟶ X ⊗ X) ≫
      (pre endpointInclusion).app X = ends x y T := by
  apply uncurry_injective
  erw [← Category.assoc, uncurry_pre_app, ← cylinderMappingFiberHomEquiv_uncurry,
    ends, uncurry_curry]
  apply discreteEndpoint_hom_ext
  · rw [← Category.assoc, discreteEndpoint_whisker_endpointInclusion, discreteEndpoint_assemble_false]
    exact (cylinderMappingFiberHomEquiv x y a).property.1
  · rw [← Category.assoc, discreteEndpoint_whisker_endpointInclusion, discreteEndpoint_assemble_true]
    exact (cylinderMappingFiberHomEquiv x y a).property.2

private theorem ends_post (m : X ⟶ Y) (T : SSet.{v}) :
    ends x y T ≫ (ihom endpointPair).map m = ends (m.app _ x) (m.app _ y) T := by
  apply uncurry_injective
  rw [uncurry_natural_right, ends, ends, uncurry_curry, uncurry_curry]
  apply discreteEndpoint_hom_ext
  · rw [← Category.assoc, discreteEndpoint_assemble_false, discreteEndpoint_assemble_false,
      SSet.const_comp]
  · rw [← Category.assoc, discreteEndpoint_assemble_true, discreteEndpoint_assemble_true,
      SSet.const_comp]

private theorem ends_nat {U : SSet.{v}} (j : U ⟶ T) : j ≫ ends x y T = ends x y U := by
  apply uncurry_injective
  rw [uncurry_natural_left, ends, ends, uncurry_curry, uncurry_curry]
  apply discreteEndpoint_hom_ext
  · rw [← Category.assoc, discreteEndpoint_naturality, Category.assoc,
      discreteEndpoint_assemble_false, discreteEndpoint_assemble_false, SSet.comp_const]
  · rw [← Category.assoc, discreteEndpoint_naturality, Category.assoc,
      discreteEndpoint_assemble_true, discreteEndpoint_assemble_true, SSet.comp_const]

private abbrev pathProjection :=
  pullback.fst (arrowEndpoints X) (SSet.const (Y := X ⊗ X) (x, y) : Δ[0] ⟶ X ⊗ X)

private theorem realize {d : T ⟶ (ihom Δ[1]).obj X}
    (h : d ≫ (pre endpointInclusion).app X = ends x y T) :
    ∃ z : T ⟶ cylinderMappingFiber x y, z ≫ pathProjection x y = d := by
  have e := congrArg uncurry h
  rw [uncurry_pre_app, ends, uncurry_curry] at e
  have e₀ := congrArg (discreteEndpoint false T ≫ ·) e
  have e₁ := congrArg (discreteEndpoint true T ≫ ·) e
  rw [← Category.assoc, discreteEndpoint_whisker_endpointInclusion,
    discreteEndpoint_assemble_false] at e₀
  rw [← Category.assoc, discreteEndpoint_whisker_endpointInclusion,
    discreteEndpoint_assemble_true] at e₁
  obtain ⟨z, hz⟩ := (cylinderMappingFiberHomEquiv x y).surjective ⟨uncurry d, e₀, e₁⟩
  refine ⟨z, uncurry_injective ?_⟩
  exact (cylinderMappingFiberHomEquiv_uncurry x y z).symm.trans (congrArg Subtype.val hz)

private theorem path_ext {a b : T ⟶ cylinderMappingFiber x y}
    (e : a ≫ pathProjection x y = b ≫ pathProjection x y) : a = b :=
  (cylinderMappingFiberHomEquiv x y).injective (Subtype.ext
    ((cylinderMappingFiberHomEquiv_uncurry x y a).trans
      ((congrArg uncurry e).trans (cylinderMappingFiberHomEquiv_uncurry x y b).symm)))

/-- The original fixed-endpoint comparison lifts every parameter inclusion
whenever the ambient simplicial map does. No fibrancy is required. -/
theorem rlp_cylinderMappingFiberMap {m : X ⟶ Y} (hm : (monomorphisms SSet).rlp m) :
    (monomorphisms SSet).rlp (cylinderMappingFiberMap m x y) := by
  intro K L j hj
  constructor
  intro a b sq
  let P := Functor.PullbackObjObj.ofHasPullback internalHom endpointInclusion m
  let y' := b ≫ pathProjection (m.app _ x) (m.app _ y)
  have e : ends x y L ≫ (ihom endpointPair).map m = y' ≫ (pre endpointInclusion).app Y := by
    rw [ends_post]
    exact (ends_pre _ _ b).symm.trans (Category.assoc _ _ _).symm
  let w := P.isPullback.lift (ends x y L) y' e
  have hw : w ≫ P.fst = ends x y L := P.isPullback.lift_fst _ _ _
  have hw' : w ≫ P.snd = y' := P.isPullback.lift_snd _ _ _
  have s : CommSq (a ≫ pathProjection x y) j P.π w := by
    constructor
    apply P.isPullback.hom_ext
    · erw [Category.assoc, Category.assoc j, P.π_fst, hw, ends_nat, Category.assoc]
      exact ends_pre x y a
    · erw [Category.assoc, Category.assoc j, P.π_snd, hw', Category.assoc]
      have he := congrArg (· ≫ pathProjection (m.app _ x) (m.app _ y)) sq.w
      unfold pathProjection at he
      erw [Category.assoc, cylinderMappingFiberMap_comp_fst, Category.assoc] at he
      exact he
  have : s.HasLift := (rlp_monomorphisms_leibnizCotensor hm P j hj).sq_hasLift s
  obtain ⟨z, hz⟩ := realize x y (d := s.lift) (by
    change s.lift ≫ (internalHom.map endpointInclusion.op).app X = _
    erw [← P.π_fst, ← Category.assoc, s.fac_right, hw])
  refine ⟨⟨z, path_ext x y ?_, path_ext _ _ ?_⟩⟩
  · erw [Category.assoc, hz, s.fac_left]
  · unfold pathProjection
    erw [Category.assoc, cylinderMappingFiberMap_comp_fst, ← Category.assoc]
    unfold pathProjection at hz
    erw [hz]
    have he : s.lift ≫ P.π ≫ P.snd = y' := by erw [← Category.assoc, s.fac_right, hw']
    erw [P.π_snd] at he
    exact he

end

end LeanFormalizations.Quasicategories

namespace LeanFormalizations.InfinityCosmos

open HomotopyTwoCategory Quasicategories

noncomputable section

private theorem rlp_reindex {Q R : SSet.{v}} (m : Q ⟶ R) (x y : Q _⦋0⦌)
    {x' y' : R _⦋0⦌} (p : m.app _ x = x') (q : m.app _ y = y')
    (h : (monomorphisms SSet).rlp m) : (monomorphisms SSet).rlp (fiberMapTo m x y p q) := by
  subst x' y'
  exact rlp_cylinderMappingFiberMap x y h

private theorem representatives_rlp_product {U U' W W' : SSet.{v}} {a : U ⟶ U'} {b : W ⟶ W'}
    {P : MorphismProperty SSet.{v}} (ha : P.rlp a) (hb : P.rlp b) :
    P.rlp (a ⊗ₘ b) := by
  intro K L j hj
  have := ha j hj
  have := hb j hj
  constructor
  intro x y sq
  have l : CommSq (x ≫ fst _ _) j a (y ≫ fst _ _) := by
    constructor
    rw [Category.assoc, ← tensorHom_fst, ← Category.assoc, sq.w, Category.assoc]
  have r : CommSq (x ≫ snd _ _) j b (y ≫ snd _ _) := by
    constructor
    rw [Category.assoc, ← tensorHom_snd, ← Category.assoc, sq.w, Category.assoc]
  refine ⟨⟨lift l.lift r.lift, ?_, ?_⟩⟩
  · apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, l.fac_left]
    · rw [Category.assoc, lift_snd, r.fac_left]
  · apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, tensorHom_fst, ← Category.assoc, lift_fst, l.fac_right]
    · rw [Category.assoc, tensorHom_snd, ← Category.assoc, lift_snd, r.fac_right]

variable {C : Type u} {D : Type w} [Category.{v} C] [Category.{v} D]
  [SimplicialCategory C] [SimplicialCategory D]
  (F : EnrichedFunctor SSet.{v} C D) {X Y : C}
variable (f : of X ⟶ of Y) (g : of Y ⟶ of X)
variable [Quasicategory (sHom X X)] [Quasicategory (sHom X Y)]
  [Quasicategory (sHom Y X)] [Quasicategory (sHom Y Y)]
  [Quasicategory (sHom (F.obj X) (F.obj X))] [Quasicategory (sHom (F.obj X) (F.obj Y))]
  [Quasicategory (sHom (F.obj Y) (F.obj X))] [Quasicategory (sHom (F.obj Y) (F.obj Y))]
  (hXX : categoricalEquivalences (F.map X X))
  (hXY : categoricalEquivalences (F.map X Y))
  (hYX : categoricalEquivalences (F.map Y X))
  (hYY : categoricalEquivalences (F.map Y Y))

theorem rlp_eligibleUnitRepresentativesMap (h : (monomorphisms SSet).rlp (F.map X X)) :
    (monomorphisms SSet).rlp (eligibleUnitRepresentativesMap F f g hXX hXY hYX hYY) := by
  apply (monomorphisms SSet).rlp.of_isPullback
    (isPullback_eligibleUnitRepresentativesMap F f g hXX hXY hYX hYY)
  unfold unitMappingFiberMap
  exact rlp_reindex _ _ _ _ _ h

theorem rlp_eligibleCounitRepresentativesMap (h : (monomorphisms SSet).rlp (F.map Y Y)) :
    (monomorphisms SSet).rlp (eligibleCounitRepresentativesMap F f g hXX hXY hYX hYY) := by
  apply (monomorphisms SSet).rlp.of_isPullback
    (isPullback_eligibleCounitRepresentativesMap F f g hXX hXY hYX hYY)
  unfold counitMappingFiberMap
  exact rlp_reindex _ _ _ _ _ h

/-- Restrict once more, this time using the common adjunction predicate. -/
theorem rlp_jointAdjunctionRepresentativesMap
    (h : (monomorphisms SSet).rlp (F.map X X)) (k : (monomorphisms SSet).rlp (F.map Y Y)) :
    (monomorphisms SSet).rlp (jointAdjunctionRepresentativesMap f g F hXX hXY hYX hYY) :=
  (monomorphisms SSet).rlp.of_isPullback
    (isPullback_jointAdjunctionRepresentativesMap f g F hXX hXY hYX hYY)
    (representatives_rlp_product (rlp_eligibleUnitRepresentativesMap F f g hXX hXY hYX hYY h)
      (rlp_eligibleCounitRepresentativesMap F f g hXX hXY hYX hYY k))

end

end LeanFormalizations.InfinityCosmos

namespace LeanFormalizations.CompleteSegalSpaces

open InfinityCosmos HomotopyTwoCategory Quasicategories

noncomputable section

attribute [local instance high + 1] nativeQCatEnrichment nativeNerveQCatEnrichedCategory

local instance source (A B : CompleteSegalSpace.{v}) : (sHom A B).Quasicategory :=
  completeSegalSpaceInfinityCosmos.functorSpaceQuasicategory A B

local instance target (A B : QCat.{v}) : (sHom A B).Quasicategory :=
  quasicategoryInfinityCosmos.functorSpaceQuasicategory A B

variable {X Y : CompleteSegalSpace.{v}} (f : of X ⟶ of Y) (g : of Y ⟶ of X)

local notation "E" => rowZeroNativeEnrichedFunctor
local notation "e" => rowZeroNative_hom_categoricalEquivalence
local notation "u" => eligibleUnitRepresentativesMap E f g (e X X) (e X Y) (e Y X) (e Y Y)
local notation "c" => eligibleCounitRepresentativesMap E f g (e X X) (e X Y) (e Y X) (e Y Y)
local notation "r" => jointAdjunctionRepresentativesMap f g E (e X X) (e X Y) (e Y X) (e Y Y)

/-- All three comparisons use the native CSS to qCat functor. -/
theorem rowZero_representative_lifts :
    (monomorphisms SSet).rlp u ∧ (monomorphisms SSet).rlp c ∧ (monomorphisms SSet).rlp r := by
  have h := rlp_monomorphisms_rowZeroNative_hom X X
  have k := rlp_monomorphisms_rowZeroNative_hom Y Y
  exact ⟨rlp_eligibleUnitRepresentativesMap _ _ _ _ _ _ _ h,
    rlp_eligibleCounitRepresentativesMap _ _ _ _ _ _ _ k,
    rlp_jointAdjunctionRepresentativesMap _ _ _ _ _ _ _ h k⟩


open AdjunctionTriangles

local notation "Ff" => imageArrow E f
local notation "Fg" => imageArrow E g
local notation "J" => (jointAdjunctionRepresentatives f g : SSet)
local notation "J'" => (jointAdjunctionRepresentatives Ff Fg : SSet)

/-- Extend a CSS subfamily over a prescribed qCat family of compatible
pairs. Both underlying cylinders have the prescribed zero row on all of L. -/
theorem lift_rowZero_joint_family {K L : SSet.{v}} (j : K ⟶ L) [Mono j]
    (a : K ⟶ J) (b : L ⟶ J') (p : a ≫ r = j ≫ b) :
    ∃ z : L ⟶ J, j ≫ z = a ∧ z ≫ r = b ∧
      (cylinderMappingFiberHomEquiv _ _ (z ≫ Varying.unit f g)).val ≫ (E).map X X =
        (cylinderMappingFiberHomEquiv _ _ (b ≫ Varying.unit Ff Fg)).val ∧
      (cylinderMappingFiberHomEquiv _ _ (z ≫ Varying.counit f g)).val ≫ (E).map Y Y =
        (cylinderMappingFiberHomEquiv _ _ (b ≫ Varying.counit Ff Fg)).val := by
  have := (rowZero_representative_lifts f g).2.2 j inferInstance
  have sq : CommSq a j r b := ⟨p⟩
  refine ⟨sq.lift, sq.fac_left, sq.fac_right, ?_, ?_⟩
  · rw [← unitMappingFiberMap_homEquiv, Category.assoc,
      ← Varying.unit_map f g E (e X X) (e X Y) (e Y X) (e Y Y), ← Category.assoc, sq.fac_right]
  · rw [← counitMappingFiberMap_homEquiv, Category.assoc,
      ← Varying.counit_map f g E (e X X) (e X Y) (e Y X) (e Y Y), ← Category.assoc, sq.fac_right]

end

end LeanFormalizations.CompleteSegalSpaces
