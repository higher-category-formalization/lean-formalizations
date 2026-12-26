module

import LeanFormalizations.InfinityCosmos.RelativeJointTetrahedra
import LeanFormalizations.InfinityCosmos.ImageAdjunctionTetrahedra
import LeanFormalizations.CompleteSegalSpaces.ModelCosmologicalBiequivalence
import LeanFormalizations.Quasicategories.RightAnodyneInterval

/-!
# Universal and fixed joint horns under the coherent nerve
-/

open CategoryTheory Limits SimplicialCategory SSet
open scoped Simplicial

namespace LeanFormalizations.RelativeJointTetrahedraTests

open InfinityCosmos HomotopyTwoCategory AdjunctionTriangles CompleteSegalSpaces Quasicategories
open JointTetrahedron Relative Universal PrescribedTriangle

noncomputable section

attribute [local instance high + 1] nativeQCatEnrichment nativeNerveQCatEnrichedCategory

private abbrev E := coherentNerveCosmologicalFunctor.{0}.enriched

local instance source (U V : QCat.{0}) : (sHom U V).Quasicategory :=
  quasicategoryInfinityCosmos.functorSpaceQuasicategory U V

local instance target (U V : CompleteSegalSpace.{0}) : (sHom U V).Quasicategory :=
  completeSegalSpaceInfinityCosmos.functorSpaceQuasicategory U V

theorem nerve (Y : QCat.{0}) :
    HasSimplicialHomotopyInverse (pairMap (E.map Y Y)) ∧
    HasSimplicialHomotopyInverse (totalMap (E.map Y Y)) ∧
    totalMap (E.map Y Y) ≫ forget _ = forget _ ≫ pairMap (E.map Y Y) := by
  obtain ⟨h, k⟩ := comparison _ (coherentNerveCosmologicalFunctor_isBiequivalence.localEquivalence Y Y)
  exact ⟨h, k, totalMap_forget _⟩

local notation "V" => SimplicialCategory.homEquiv'

variable {X Y : QCat.{0}} (f : of X ⟶ of Y) (g : of Y ⟶ of X)
  (η : (sHom X X).Edge (V X X (𝟙 (of X))) (V X X (f ≫ g)))
  (ε : (sHom Y Y).Edge (V Y Y (g ≫ f)) (V Y Y (𝟙 (of Y))))
  (α : RightFiller f g η ε) (β : LeftFiller f g η ε)

local notation "Ff" => imageArrow E f
local notation "Fg" => imageArrow E g
local notation "η'" => imageUnit f g η E
local notation "ε'" => imageCounit f g ε E
local notation "α'" => imageRight f g η ε α E
local notation "β'" => imageLeft f g η ε β E
local notation "O" => omega f g η ε α
local notation "T" => tau f g η ε β
local notation "O'" => omega Ff Fg η' ε' α'
local notation "T'" => tau Ff Fg η' ε' β'
local notation "p" => classify (constantHorn O) (constantHorn T)
local notation "q" => classify (constantHorn O') (constantHorn T')

theorem image_point : p ≫ pairMap (E.map Y Y) = q := by
  apply pullback.hom_ext
  · change _ ≫ one _ = _ ≫ one _
    rw [Category.assoc, ← pairMap_one, ← Category.assoc, classify_one, classify_one]
    exact (point_post _ _).trans (congrArg (point _ _) (omega_image f g η ε α E))
  · change _ ≫ two _ = _ ≫ two _
    rw [Category.assoc, ← pairMap_two, ← Category.assoc, classify_two, classify_two]
    exact (point_post _ _).trans (congrArg (point _ _) (tau_image f g η ε β E))

theorem actual_fibers :
    (∃ i : tetrahedra f g η ε α β ⟶ total (sHom Y Y),
      IsPullback i (stdSimplex.isTerminalObj₀.from _) (forget _) p) ∧
    (∃ j : tetrahedra Ff Fg η' ε' α' β' ⟶ total (sHom (E.obj Y) (E.obj Y)),
      IsPullback j (stdSimplex.isTerminalObj₀.from _) (forget _) q) :=
  ⟨fiber O T, fiber O' T'⟩

/-- Two points of one universal base have different 013 rims. -/
theorem moving_rim :
    ∃ a d : Δ[0] ⟶ pairs coherentIso.{0}, a ≫ rimMap _ ≠ d ≫ rimMap _ := by
  let h (i : Bool) : (Λ[3, 2] : SSet.{0}) ⟶ coherentIso :=
    stdSimplex.isTerminalObj₀.from _ ≫ RightAnodyneInterval.vertex i
  let z (i : Bool) : Δ[0] ⟶ pairs coherentIso.{0} :=
    pullback.lift (point _ _ (h i)) (point _ _ (h i)) rfl
  have r (i : Bool) : z i ≫ rimMap _ = point _ _ (rimInHorn ≫ h i) := by
    rw [rimMap, ← Category.assoc, show z i ≫ one _ = point _ _ (h i) from
      pullback.lift_fst _ _ _, point_pre]
  refine ⟨z false, z true, ?_⟩
  intro e
  rw [r, r] at e
  let j : (Δ[0] : SSet.{0}) ⟶ ∂Δ[2] := stdSimplex.δ 0 ≫ boundary.ι 0
  have w := congrArg (j ≫ ·) ((point _ _).injective e)
  let l := j ≫ rimInHorn ≫ stdSimplex.isTerminalObj₀.from _
  have eq : l = 𝟙 _ := stdSimplex.isTerminalObj₀.hom_ext _ _
  simp only [h, ← Category.assoc] at w
  dsimp only [l] at eq
  rw [← Category.assoc] at eq
  rw [eq, Category.id_comp, Category.id_comp] at w
  exact Bool.false_ne_true (congrArg (fun i : Δ[0] ⟶ coherentIso.{0} ↦
    WalkingIso.equivBool ((i.app _ (stdSimplex.obj₀Equiv.symm 0)).obj 0)) w)

end

end LeanFormalizations.RelativeJointTetrahedraTests
