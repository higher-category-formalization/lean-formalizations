module

public import LeanFormalizations.InfinityCosmos.VaryingUnitChoices
public import LeanFormalizations.InfinityCosmos.RowZeroRepresentativeLifts
import all LeanFormalizations.InfinityCosmos.RowZeroRepresentativeLifts
import all LeanFormalizations.InfinityCosmos.EligibleAdjunctionComparison
import LeanFormalizations.Quasicategories.KanHomotopyInverse
import LeanFormalizations.Quasicategories.KanReplacement
import LeanFormalizations.CompleteSegalSpaces.ModelCosmologicalBiequivalence

/-!
# Images of varying adjunction triples

For the one-triangle restriction in [A2 lifts §§1–2](https://github.com/higher-category-formalization/directed-type-theory/blob/f003b1d560874d6623759042babd2cec0be2ade6/okf/phase2/06-adjunction/adjunction-lifts.md),
map the two edges and the whole right triangle of *Elements* Definition
2.1.1 by the enriched functor. For row zero (E.2.2(i)), lift the two
representatives first and then lift the triangle over their boundary.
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

private theorem boundary_image :
    boundaryMap f g ≫ (ihom (∂Δ[2] : SSet)).map m = d ≫ boundaryMap Ff Fg := by
  have hu : d ≫ snd _ _ ≫ (eligibleUnitRepresentatives Ff Fg).ι =
      (snd _ _ ≫ (eligibleUnitRepresentatives f g).ι) ≫ unitMappingFiberMap F f g := by
    rw [← Category.assoc, tensorHom_snd, Category.assoc, eligibleUnitRepresentativesMap_ι,
      Category.assoc]
  let := baseKan f g
  let := baseKan Ff Fg
  have h := Varying.right_natural f g _ _ F _ _ d hu (tensorHom_fst l k)
  unfold boundaryMap
  rw [Category.assoc, ← Category.assoc d, ← h, Category.assoc, underlying,
    extensionCorePostcomp, equivalenceCoreMap_ι]

/-- The enriched image, with the counit first in the product of parameters. -/
def image : obj f g ⟶ obj Ff Fg :=
  pullback.map _ _ _ _ ((ihom Δ[2]).map m) d ((ihom (∂Δ[2] : SSet)).map m)
    ((pre (boundary 2).ι).naturality m).symm (boundary_image F f g hXX hXY hYX hYY)

local notation "M" => image F f g hXX hXY hYX hYY

theorem image_pair : M ≫ pair Ff Fg = pair f g ≫ d := pullback.lift_snd _ _ _

theorem image_unit : M ≫ unit Ff Fg = unit f g ≫ k := by
  rw [unit, ← Category.assoc, image_pair, Category.assoc, tensorHom_snd, unit, Category.assoc]

theorem image_counit : M ≫ counit Ff Fg = counit f g ≫ l := by
  rw [counit, ← Category.assoc, image_pair, Category.assoc, tensorHom_fst, counit, Category.assoc]

theorem image_triangle : M ≫ triangle Ff Fg = triangle f g ≫ (ihom Δ[2]).map m :=
  pullback.lift_fst _ _ _

theorem image_inverse : HasSimplicialHomotopyInverse M := by
  let := eligibleUnitRepresentatives_kanComplex f g
  let := eligibleUnitRepresentatives_kanComplex Ff Fg
  let := fibration_unit f g
  let := fibration_unit Ff Fg
  let : (obj f g).KanComplex := isFibrant_of_fibration (unit f g)
  let : (obj Ff Fg).KanComplex := isFibrant_of_fibration (unit Ff Fg)
  let := (isIso_toKanHomotopyCategory_map_iff_of_kan _).2
    (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ (trivial_unit f g))
  let := (isIso_toKanHomotopyCategory_map_iff_of_kan _).2
    (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ (trivial_unit Ff Fg))
  let := (isIso_toKanHomotopyCategory_map_iff_of_kan _).2
    (hasSimplicialHomotopyInverse_eligibleUnitRepresentativesMap F f g hXX hXY hYX hYY)
  let : IsIso (toKanHomotopyCategory.map M ≫ toKanHomotopyCategory.map (unit Ff Fg)) := by
    rw [← Functor.map_comp, image_unit, Functor.map_comp]
    infer_instance
  exact (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
    (IsIso.of_isIso_comp_right (toKanHomotopyCategory.map M)
      (toKanHomotopyCategory.map (unit Ff Fg)))

/-- Lift the parameter and the full simplex relative to the prescribed
boundary and its image. The parameters may be arbitrary simplicial sets. -/
private theorem relative {A B Q R : SSet.{v}} (a : A ⟶ B) (q : Q ⟶ R)
    (b : A ⟶ (ihom (∂Δ[2] : SSet)).obj Q) (c : B ⟶ (ihom (∂Δ[2] : SSet)).obj R)
    (h : b ≫ (ihom (∂Δ[2] : SSet)).map q = a ≫ c)
    (ha : (monomorphisms SSet).rlp a) (hq : (monomorphisms SSet).rlp q) :
    (monomorphisms SSet).rlp
      (pullback.map (restriction Q) b (restriction R) c ((ihom Δ[2]).map q) a
        ((ihom (∂Δ[2] : SSet)).map q) ((pre (boundary 2).ι).naturality q).symm h) := by
  intro K L j hj
  constructor
  intro x y sq
  have := ha j hj
  have h₁ := congrArg (· ≫ pullback.snd _ _) sq.w
  have h₂ := congrArg (· ≫ pullback.fst _ _) sq.w
  simp only [Category.assoc, pullback.map, pullback.lift_fst, pullback.lift_snd] at h₁ h₂
  have u : CommSq (x ≫ pullback.snd _ _) j a (y ≫ pullback.snd _ _) :=
    ⟨(Category.assoc _ _ _).trans h₁⟩
  let P := Functor.PullbackObjObj.ofHasPullback internalHom (boundary 2).ι q
  have eq : (u.lift ≫ b) ≫ (ihom (∂Δ[2] : SSet)).map q =
      (y ≫ pullback.fst _ _) ≫ restriction R := by
    rw [Category.assoc, h, ← Category.assoc, u.fac_right, Category.assoc,
      Category.assoc, pullback.condition]
  let w := P.isPullback.lift _ _ eq
  have w₁ : w ≫ P.fst = u.lift ≫ b := P.isPullback.lift_fst _ _ _
  have w₂ : w ≫ P.snd = y ≫ pullback.fst _ _ := P.isPullback.lift_snd _ _ _
  have t : CommSq (x ≫ pullback.fst _ _) j P.π w := by
    constructor
    apply P.isPullback.hom_ext
    · erw [Category.assoc, Category.assoc j, P.π_fst, w₁, ← Category.assoc j, u.fac_left]
      exact (Category.assoc _ _ _).trans ((congrArg (x ≫ ·) pullback.condition).trans
        (Category.assoc _ _ _).symm)
    · erw [Category.assoc, Category.assoc j, P.π_snd, w₂, Category.assoc]
      exact h₂
  have : t.HasLift := (SSet.rlp_monomorphisms_leibnizCotensor hq P j hj).sq_hasLift t
  have bd : t.lift ≫ restriction Q = u.lift ≫ b := by
    change t.lift ≫ (internalHom.map (boundary 2).ι.op).app Q = _
    erw [← P.π_fst, ← Category.assoc, t.fac_right, w₁]
  have im : t.lift ≫ (ihom Δ[2]).map q = y ≫ pullback.fst _ _ := by
    have h' : t.lift ≫ P.π ≫ P.snd = y ≫ pullback.fst _ _ := by
      erw [← Category.assoc, t.fac_right, w₂]
    erw [P.π_snd] at h'
    exact h'
  refine ⟨⟨pullback.lift _ _ bd, ?_, ?_⟩⟩
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.lift_fst, t.fac_left]
    · rw [Category.assoc, pullback.lift_snd, u.fac_left]
  · apply pullback.hom_ext
    · rw [Category.assoc, pullback.map, pullback.lift_fst, pullback.lift_fst_assoc, im]
    · rw [Category.assoc, pullback.map, pullback.lift_snd, pullback.lift_snd_assoc, u.fac_right]

theorem trivial_image (h₁ : (monomorphisms SSet).rlp (F.map X X))
    (h₂ : (monomorphisms SSet).rlp (F.map Y Y)) (h₃ : (monomorphisms SSet).rlp m) :
    (monomorphisms SSet).rlp M := by
  have hc : (monomorphisms SSet).rlp l := by
    unfold counitMappingFiberMap
    exact rlp_reindex _ _ _ _ _ h₂
  exact relative d m _ _ (boundary_image F f g hXX hXY hYX hYY)
    (representatives_rlp_product hc
      (rlp_eligibleUnitRepresentativesMap F f g hXX hXY hYX hYY h₁)) h₃

end

end LeanFormalizations.InfinityCosmos.AdjunctionTriangles.UnitChoices

namespace LeanFormalizations.CompleteSegalSpaces

open InfinityCosmos HomotopyTwoCategory AdjunctionTriangles Quasicategories

noncomputable section

attribute [local instance high + 1] nativeQCatEnrichment nativeNerveQCatEnrichedCategory

local instance cssHom (A B : CompleteSegalSpace.{v}) : (sHom A B).Quasicategory :=
  completeSegalSpaceInfinityCosmos.functorSpaceQuasicategory A B

local instance qCatHom (A B : QCat.{v}) : (sHom A B).Quasicategory :=
  quasicategoryInfinityCosmos.functorSpaceQuasicategory A B

local notation "E" => rowZeroNativeEnrichedFunctor
local notation "e" => rowZeroNative_hom_categoricalEquivalence

/-- Strict relative lifting when both representatives and the right triangle vary. -/
theorem rowZero_unitChoice_lifts {X Y : CompleteSegalSpace.{v}}
    (f : of X ⟶ of Y) (g : of Y ⟶ of X) :
    (monomorphisms SSet).rlp
      (UnitChoices.image E f g (e X X) (e X Y) (e Y X) (e Y Y)) :=
  UnitChoices.trivial_image _ _ _ _ _ _ _ (rlp_monomorphisms_rowZeroNative_hom X X)
    (rlp_monomorphisms_rowZeroNative_hom Y Y) (rlp_monomorphisms_rowZeroNative_hom Y X)

end

end LeanFormalizations.CompleteSegalSpaces
