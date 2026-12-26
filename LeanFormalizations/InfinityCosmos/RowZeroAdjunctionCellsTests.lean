module

import LeanFormalizations.InfinityCosmos.RowZeroAdjunctionCells
import LeanFormalizations.CompleteSegalSpaces.ModelCosmologicalBiequivalence
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import LeanFormalizations.InfinityCosmos.IdentityAdjunctionTetrahedra

/-!
# Row-zero lifts with prescribed images and a fixed subfamily

The [nerve quasicategory](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/Quasicategory/Nerve.lean)
is by Johan Commelin, Emily Riehl and Nick Ward (Mathlib, Apache-2.0).
-/

open CategoryTheory SimplicialCategory SSet MonoidalCategory
open CartesianMonoidalCategory
open scoped Simplicial

universe v

namespace LeanFormalizations.RowZeroAdjunctionCellsTests

open InfinityCosmos HomotopyTwoCategory AdjunctionTriangles Quasicategories CompleteSegalSpaces

noncomputable section

attribute [local instance high + 1] nativeQCatEnrichment nativeNerveQCatEnrichedCategory

local instance source (A B : CompleteSegalSpace.{v}) : (sHom A B).Quasicategory :=
  completeSegalSpaceInfinityCosmos.functorSpaceQuasicategory A B

local instance target (A B : QCat.{v}) : (sHom A B).Quasicategory :=
  quasicategoryInfinityCosmos.functorSpaceQuasicategory A B

local notation "E" => rowZeroNativeEnrichedFunctor
local notation "V" => SimplicialCategory.homEquiv'

variable {X Y : CompleteSegalSpace.{v}} (f : of X ⟶ of Y) (g : of Y ⟶ of X)
  (η : (sHom X X).Edge (V X X (𝟙 (of X))) (V X X (f ≫ g)))
  (ε : (sHom Y Y).Edge (V Y Y (g ≫ f)) (V Y Y (𝟙 (of Y))))

local notation "Ff" => imageArrow E f
local notation "Fg" => imageArrow E g
local notation "η'" => imageUnit f g η E
local notation "ε'" => imageCounit f g ε E

local notation "U" => leftSpace f g η ε ⊗ rightSpace f g η ε
local notation "U'" => leftSpace Ff Fg η' ε' ⊗ rightSpace Ff Fg η' ε'
local notation "N" => (leftMap f g η ε E ⊗ₘ rightMap f g η ε E)

theorem paired {K L : SSet.{v}} (j : K ⟶ L) [Mono j] (a : K ⟶ U) (w : L ⟶ U')
    (h : a ≫ N = j ≫ w) :
    ∃ z : L ⟶ U, j ≫ z = a ∧ z ≫ N = w ∧
      z ≫ fst _ _ ≫ leftDiagram f g η ε ≫ extensionCorePostcomp Δ[2] ((E).map X Y) =
        w ≫ fst _ _ ≫ leftDiagram Ff Fg η' ε' ∧
      z ≫ snd _ _ ≫ rightDiagram f g η ε ≫ extensionCorePostcomp Δ[2] ((E).map Y X) =
        w ≫ snd _ _ ≫ rightDiagram Ff Fg η' ε' := by
  have := (RowZeroCells.triangles f g η ε).2.2 j inferInstance
  have sq : CommSq a j N w := ⟨h⟩
  refine ⟨sq.lift, sq.fac_left, sq.fac_right, ?_, ?_⟩
  · rw [← leftMap_diagram, ← Category.assoc (fst _ _), ← tensorHom_fst _ (rightMap f g η ε E),
      Category.assoc, ← Category.assoc, sq.fac_right]
  · rw [← rightMap_diagram, ← Category.assoc (snd _ _), ← tensorHom_snd (leftMap f g η ε E),
      Category.assoc, ← Category.assoc, sq.fac_right]

variable (α : RightFiller f g η ε) (β : LeftFiller f g η ε)
local notation "α'" => imageRight f g η ε α E
local notation "β'" => imageLeft f g η ε β E
local notation "P" => imageTetrahedraMap f g η ε α β E
local notation "Z" => tetrahedra f g η ε α β
local notation "W" => tetrahedra Ff Fg η' ε' α' β'

theorem relative {K L : SSet.{v}} (j : K ⟶ L) [Mono j] (a : K ⟶ Z) (w : L ⟶ W)
    (h : a ≫ P = j ≫ w) :
    ∃ z : L ⟶ Z, j ≫ z = a ∧ z ≫ P = w ∧
      (tetrahedraEquiv Ff Fg η' ε' α' β' L w).val =
        ((tetrahedraEquiv f g η ε α β L z).val.1 ≫ (E).map Y Y,
         (tetrahedraEquiv f g η ε α β L z).val.2 ≫ (E).map Y Y) := by
  have := RowZeroCells.joint f g η ε α β j inferInstance
  have sq : CommSq a j P w := ⟨h⟩
  refine ⟨sq.lift, sq.fac_left, sq.fac_right, ?_⟩
  simpa only [sq.fac_right] using imageTetrahedraMap_diagrams f g η ε α β E sq.lift

theorem section_right_inverse (a : RightFiller Ff Fg η' ε') (b : LeftFiller Ff Fg η' ε') :
    ∃ (x : RightFiller f g η ε) (y : LeftFiller f g η ε),
      imageRight f g η ε x E = a ∧ imageLeft f g η ε y E = b ∧
      IsSplitEpi (imageTetrahedraMap f g η ε x y E) := by
  obtain ⟨x, y, s, rfl, rfl, h⟩ := RowZeroCells.section_over_triangles f g η ε a b
  refine ⟨x, y, rfl, rfl, IsSplitEpi.mk' ⟨s, ?_⟩⟩
  apply (tetrahedraEquiv _ _ _ _ _ _ _).injective
  apply Subtype.ext
  have t := h _ (𝟙 _)
  rw [Category.id_comp] at t
  rw [imageTetrahedraMap_diagrams, t]

private abbrev A := coherentNerveOnQCat.obj (⟨nerve (Fin 2), inferInstance⟩ : QCat.{0})
private abbrev i : of A ⟶ of A := 𝟙 (of A)

theorem walkingArrow :
    ∃ (x : RightFiller i i (Identity.unit A) (Identity.counit A))
      (y : LeftFiller i i (Identity.unit A) (Identity.counit A)),
      Nonempty (tetrahedra i i (Identity.unit A) (Identity.counit A) x y _⦋0⦌) ∧
      IsSplitEpi (imageTetrahedraMap i i (Identity.unit A) (Identity.counit A) x y E) := by
  obtain ⟨x, y, _, _, h⟩ := Identity.diagonal A (Edge.CompStruct.idCompId _)
  obtain ⟨s, _, hs, _⟩ := SSet.exists_coherentSection_of_rlp_monomorphisms
    (RowZeroCells.joint i i _ _ x y)
  exact ⟨x, y, h, IsSplitEpi.mk' ⟨s, hs⟩⟩

end

end LeanFormalizations.RowZeroAdjunctionCellsTests
