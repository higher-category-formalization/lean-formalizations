module

import LeanFormalizations.InfinityCosmos.PrescribedImageFibration
import LeanFormalizations.Quasicategories.Isofibrations
import LeanFormalizations.Quasicategories.IsofibrationCategoricalFibration
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# Prescribed images over an ordinary parameter

Use a non-equivalence and an equivalence, and check both triangle diagrams
after a relative lift. The [nerve quasicategory](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/Quasicategory/Nerve.lean)
is by Johan Commelin, Emily Riehl and Nick Ward (Mathlib, Apache-2.0).
-/

open CategoryTheory Limits SimplicialCategory SSet MorphismProperty HomotopicalAlgebra
open MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial SSet.modelCategoryQuillen

universe v u w

namespace LeanFormalizations.PrescribedImageFibrationTests

open InfinityCosmos HomotopyTwoCategory AdjunctionTriangles Quasicategories

noncomputable section

local instance : Quasicategory (⊤_ SSet.{0}) :=
  (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.of_isIso _⟩

theorem arrowProjection (b : Δ[1] ⟶ extensionCore ∂Δ[2] (nerve (Fin 2))) :
    Fibration (prescribedExtensionMap (boundary 2).ι (terminal.from (nerve (Fin 2))) b) :=
  fibration_prescribedExtensionMap _ _ b (quasicategoryIsofibrations_terminal_from _)

theorem isoProjection (b : Δ[1] ⟶ extensionCore ∂Δ[2] coherentIso.{0}) :
    (monomorphisms SSet).rlp (prescribedExtensionMap (boundary 2).ι (terminal.from coherentIso) b) :=
  rlp_prescribedExtensionMap _ _ b (quasicategoryIsofibrations_terminal_from _)
    (categoricalEquivalence_of_rlp_monomorphisms coherentIso.rlp_terminal_from)

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {X Y : C}

local notation "V" => SimplicialCategory.homEquiv'

variable (f : of X ⟶ of Y) (g : of Y ⟶ of X)
  (η : (sHom X X).Edge (V X X (𝟙 (of X))) (V X X (f ≫ g)))
  (ε : (sHom Y Y).Edge (V Y Y (g ≫ f)) (V Y Y (𝟙 (of Y))))

variable {D : Type w} [Category.{v} D] [SimplicialCategory D]
  (F : EnrichedFunctor SSet.{v} C D)
local notation "Ff" => imageArrow F f
local notation "Fg" => imageArrow F g
local notation "η'" => imageUnit f g η F
local notation "ε'" => imageCounit f g ε F
variable [Quasicategory (sHom X Y)] [Quasicategory (sHom Y X)]
    [Quasicategory (sHom (F.obj X) (F.obj Y))] [Quasicategory (sHom (F.obj Y) (F.obj X))]

local notation "U" => leftSpace f g η ε ⊗ rightSpace f g η ε
local notation "U'" => leftSpace Ff Fg η' ε' ⊗ rightSpace Ff Fg η' ε'
local notation "N" => (leftMap f g η ε F ⊗ₘ rightMap f g η ε F)

theorem pairedDiagrams (h : quasicategoryIsofibrations (F.map X Y))
    (k : quasicategoryIsofibrations (F.map Y X))
    (e : categoricalEquivalences (F.map X Y)) (e' : categoricalEquivalences (F.map Y X))
    {K L : SSet.{v}} (j : K ⟶ L) [Mono j] (a : K ⟶ U) (w : L ⟶ U')
    (p : a ≫ N = j ≫ w) :
    ∃ z : L ⟶ U, j ≫ z = a ∧ z ≫ N = w ∧
      z ≫ fst _ _ ≫ leftDiagram f g η ε ≫ extensionCorePostcomp Δ[2] (F.map X Y) =
        w ≫ fst _ _ ≫ leftDiagram Ff Fg η' ε' ∧
      z ≫ snd _ _ ≫ rightDiagram f g η ε ≫ extensionCorePostcomp Δ[2] (F.map Y X) =
        w ≫ snd _ _ ≫ rightDiagram Ff Fg η' ε' := by
  have := rlp_pairMap f g η ε F h k e e' j inferInstance
  have sq : CommSq a j N w := ⟨p⟩
  refine ⟨sq.lift, sq.fac_left, sq.fac_right, ?_, ?_⟩
  · rw [← leftMap_diagram, ← Category.assoc (fst _ _), ← tensorHom_fst _ (rightMap f g η ε F),
      Category.assoc, ← Category.assoc, sq.fac_right]
  · rw [← rightMap_diagram, ← Category.assoc (snd _ _), ← tensorHom_snd (leftMap f g η ε F),
      Category.assoc, ← Category.assoc, sq.fac_right]

end

end LeanFormalizations.PrescribedImageFibrationTests
