module

import RiehlVerity.InfinityCosmos.JointTransportDescent
import LeanFormalizations.CompleteSegalSpaces.ModelCosmologicalBiequivalence
import LeanFormalizations.Quasicategories.KanReplacement

open scoped Simplicial

open CategoryTheory Limits SimplicialCategory SSet

universe v

namespace LeanFormalizations.JointTransportDescentTests

open Quasicategories InfinityCosmos HomotopyTwoCategory CompleteSegalSpaces JointTransportDescent

noncomputable section

attribute [local instance high + 1] nativeQCatEnrichment nativeNerveQCatEnrichedCategory

local instance css (A B : CompleteSegalSpace.{v}) : (sHom A B).Quasicategory :=
  completeSegalSpaceInfinityCosmos.functorSpaceQuasicategory A B

local instance qcat (A B : QCat.{v}) : (sHom A B).Quasicategory :=
  quasicategoryInfinityCosmos.functorSpaceQuasicategory A B

theorem relative {K L M T U : SSet.{v}} [K.KanComplex] [L.KanComplex] [M.KanComplex]
    (φ : K ⟶ L) (hφ : HasSimplicialHomotopyInverse φ) (y : K ⟶ M)
    (j : T ⟶ U) [Mono j] (d : Data φ y T) :
    ∃ z : U ⟶ choices φ y, (j ≫ z) ≫ candidate φ y = d.val.1 ∧
      (j ≫ z) ≫ witness φ y = d.val.2 := by
  have := JointTransportDescent.trivial φ y hφ j (inferInstance : Mono j)
  have sq : CommSq (assemble φ y d) j (projection φ y)
      (stdSimplex.isTerminalObj₀.from U) := ⟨stdSimplex.isTerminalObj₀.hom_ext _ _⟩
  exact ⟨sq.lift, by rw [sq.fac_left]; exact assemble_spec φ y d⟩

theorem prescribed {K L : SSet.{v}} (φ : K ⟶ L) (m : L ⟶ K)
    (σ : SSet.Homotopy (φ ≫ m) (𝟙 K)) :
    ∃ z : Δ[0] ⟶ KanInverseChoices.choices φ, points φ (𝟙 K) z = ⟨m, σ⟩ :=
  ⟨_, points_realize φ (𝟙 K) ⟨m, σ⟩⟩

section

variable {X Y : CompleteSegalSpace.{v}} (f f' : of X ⟶ of Y) (g g' : of Y ⟶ of X)

local notation "E" => rowZeroNativeEnrichedFunctor
local notation "e" => rowZeroNative_hom_categoricalEquivalence
local notation "r" => jointAdjunctionRepresentativesMap f g E (e _ _) (e _ _) (e _ _) (e _ _)
local notation "s" => jointAdjunctionRepresentativesMap f' g' E (e _ _) (e _ _) (e _ _) (e _ _)
local notation "p" => CategoryTheory.Functor.obj (mapHom E X Y) f'
local notation "q" => CategoryTheory.Functor.obj (mapHom E Y X) g'

theorem rowZero (a : (jointAdjunctionRepresentatives f g : SSet.{v}) ⟶
    (jointAdjunctionRepresentatives f' g' : SSet.{v})) (ha : HasSimplicialHomotopyInverse a) :
    ∃ m, Nonempty (SSet.Homotopy (r ≫ m) (a ≫ s)) ∧ HasSimplicialHomotopyInverse m ∧
      ∀ c, jointAdjunctionComponentsEquiv p q (mapπ₀ m (mapπ₀ r c)) =
        (mapEnriched E).mapAdjunction (jointAdjunctionComponentsEquiv f' g' (mapπ₀ a c)) := by
  obtain ⟨z, _⟩ := (joint f f' g g' E (e _ _) (e _ _) (e _ _) (e _ _) a).2
  obtain ⟨m, σ⟩ := points r (a ≫ s) z
  exact ⟨m, ⟨σ⟩, joint_equivalence f f' g g' E (e _ _) (e _ _) (e _ _) (e _ _) a m σ ha,
    joint_components f f' g g' E (e _ _) (e _ _) (e _ _) (e _ _) a m σ⟩

end

section

variable {X Y : QCat.{v}} (f f' : of X ⟶ of Y) (g g' : of Y ⟶ of X)

local notation "E" => coherentNerveNativeEnrichedFunctor
local notation "e" => coherentNerveNative_hom_categoricalEquivalence
local notation "r" => jointAdjunctionRepresentativesMap f g E (e _ _) (e _ _) (e _ _) (e _ _)
local notation "s" => jointAdjunctionRepresentativesMap f' g' E (e _ _) (e _ _) (e _ _) (e _ _)
local notation "p" => CategoryTheory.Functor.obj (mapHom E X Y) f'
local notation "q" => CategoryTheory.Functor.obj (mapHom E Y X) g'

theorem coherentNerve (a : (jointAdjunctionRepresentatives f g : SSet.{v}) ⟶
    (jointAdjunctionRepresentatives f' g' : SSet.{v})) (ha : HasSimplicialHomotopyInverse a) :
    ∃ m, Nonempty (SSet.Homotopy (r ≫ m) (a ≫ s)) ∧ HasSimplicialHomotopyInverse m ∧
      ∀ c, jointAdjunctionComponentsEquiv p q (mapπ₀ m (mapπ₀ r c)) =
        (mapEnriched E).mapAdjunction (jointAdjunctionComponentsEquiv f' g' (mapπ₀ a c)) := by
  obtain ⟨z, _⟩ := (joint f f' g g' E (e _ _) (e _ _) (e _ _) (e _ _) a).2
  obtain ⟨m, σ⟩ := points r (a ≫ s) z
  exact ⟨m, ⟨σ⟩, joint_equivalence f f' g g' E (e _ _) (e _ _) (e _ _) (e _ _) a m σ ha,
    joint_components f f' g g' E (e _ _) (e _ _) (e _ _) (e _ _) a m σ⟩

end

end

end LeanFormalizations.JointTransportDescentTests
