module

public import LeanFormalizations.InfinityCosmos.PrescribedImageFibration
public import LeanFormalizations.InfinityCosmos.StrictImageTetrahedra
public import LeanFormalizations.CompleteSegalSpaces.RowZeroLocalEquivalence
import all LeanFormalizations.InfinityCosmos.ImageAdjunctionTetrahedra
import LeanFormalizations.CompleteSegalSpaces.ModelCosmologicalBiequivalence
import LeanFormalizations.Quasicategories.TrivialFibrationIsoClasses

/-!
# Strict lifts of the adjunction cells along row zero

For the two triangles of *Elements* Definition 2.1.1 use the native functor
of E.2.2(i). At fixed CSS edges we can first prescribe both qCat triangles,
then lift all joint tetrahedron families over those same triangles.
See [A2 lifts §3](https://github.com/higher-category-formalization/directed-type-theory/blob/f003b1d560874d6623759042babd2cec0be2ade6/okf/phase2/06-adjunction/adjunction-lifts.md#3-higher-prescriptions-and-relative-images).

The [inner horn monomorphism lemma](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/Quasicategory/InnerFibration.lean)
is by Jack McKoen (Mathlib, Apache-2.0).
-/

public section

open CategoryTheory Limits SimplicialCategory MonoidalCategory SSet MorphismProperty
open scoped Simplicial

universe v

namespace LeanFormalizations.CompleteSegalSpaces.RowZeroCells

open InfinityCosmos HomotopyTwoCategory AdjunctionTriangles Quasicategories

noncomputable section

attribute [local instance high + 1] nativeQCatEnrichment nativeNerveQCatEnrichedCategory

local instance source (A B : CompleteSegalSpace.{v}) : (sHom A B).Quasicategory :=
  completeSegalSpaceInfinityCosmos.functorSpaceQuasicategory A B

local instance target (A B : QCat.{v}) : (sHom A B).Quasicategory :=
  quasicategoryInfinityCosmos.functorSpaceQuasicategory A B

local notation "E" => rowZeroNativeEnrichedFunctor
local notation "e" => rowZeroNative_hom_categoricalEquivalence

private theorem localIso (A B : CompleteSegalSpace.{v}) :
    quasicategoryIsofibrations ((E).map A B) := by
  have h := rlp_monomorphisms_rowZeroNative_hom A B
  exact (quasicategoryIsofibrations_iff _).2
    ⟨⟨fun _ _ j hj ↦ h j (innerHornInclusions_le_monomorphisms j hj)⟩,
      h _ (stdSimplex.isTerminalObj₀.mono_from _)⟩

local notation "V" => SimplicialCategory.homEquiv'

variable {X Y : CompleteSegalSpace.{v}} (f : of X ⟶ of Y) (g : of Y ⟶ of X)
  (η : (sHom X X).Edge (V X X (𝟙 (of X))) (V X X (f ≫ g)))
  (ε : (sHom Y Y).Edge (V Y Y (g ≫ f)) (V Y Y (𝟙 (of Y))))

local notation "Ff" => imageArrow E f
local notation "Fg" => imageArrow E g
local notation "η'" => imageUnit f g η E
local notation "ε'" => imageCounit f g ε E

/-- Includes the simultaneous relative lift over an arbitrary monomorphism. -/
theorem triangles :
    (monomorphisms SSet).rlp (leftMap f g η ε E) ∧
    (monomorphisms SSet).rlp (rightMap f g η ε E) ∧
    (monomorphisms SSet).rlp (leftMap f g η ε E ⊗ₘ rightMap f g η ε E) :=
  ⟨rlp_leftMap f g η ε E (localIso X Y) (e X Y),
    rlp_rightMap f g η ε E (localIso Y X) (e Y X),
    rlp_pairMap f g η ε E (localIso X Y) (localIso Y X) (e X Y) (e Y X)⟩

theorem joint (α : RightFiller f g η ε) (β : LeftFiller f g η ε) :
    (monomorphisms SSet).rlp (imageTetrahedraMap f g η ε α β E) :=
  rlp_imageTetrahedraMap f g η ε α β E (rlp_monomorphisms_rowZeroNative_hom Y Y)

private theorem onto {A B : SSet.{v}} {p : A ⟶ B} (h : (monomorphisms SSet).rlp p) :
    Function.Surjective (p.app (Opposite.op ⦋0⦌)) := by
  obtain ⟨s, _, hs, _⟩ := SSet.exists_coherentSection_of_rlp_monomorphisms h
  exact fun b ↦ ⟨s.app _ b, by rw [← NatTrans.comp_app_apply, hs]; rfl⟩

/-- The lifts are actual triangle representatives, including their degenerate diagonals. -/
theorem lift_triangles (a : RightFiller Ff Fg η' ε') (b : LeftFiller Ff Fg η' ε') :
    ∃ (α : RightFiller f g η ε) (β : LeftFiller f g η ε),
      imageRight f g η ε α E = a ∧ imageLeft f g η ε β E = b := by
  obtain ⟨l, r, _⟩ := triangles f g η ε
  obtain ⟨x, hx⟩ := onto r (rightVertexEquiv Ff Fg η' ε' a)
  obtain ⟨y, hy⟩ := onto l (leftVertexEquiv Ff Fg η' ε' b)
  refine ⟨(rightVertexEquiv f g η ε).symm x, (leftVertexEquiv f g η ε).symm y, ?_, ?_⟩
  · rw [imageRight, Equiv.apply_symm_apply, hx, Equiv.symm_apply_apply]
  · rw [imageLeft, Equiv.apply_symm_apply, hy, Equiv.symm_apply_apply]

/-- Choose the CSS triangles once, then a single simplicial lift for every
joint tetrahedron family. We record both diagrams to avoid dependent casts
between the prescribed triangles and the images of their chosen lifts. -/
theorem section_over_triangles (a : RightFiller Ff Fg η' ε') (b : LeftFiller Ff Fg η' ε') :
    ∃ (α : RightFiller f g η ε) (β : LeftFiller f g η ε)
      (s : tetrahedra Ff Fg η' ε' a b ⟶ tetrahedra f g η ε α β),
      imageRight f g η ε α E = a ∧ imageLeft f g η ε β E = b ∧
      ∀ (K : SSet.{v}) (z : K ⟶ tetrahedra Ff Fg η' ε' a b),
        (tetrahedraEquiv Ff Fg η' ε' a b K z).val =
          ((tetrahedraEquiv f g η ε α β K (z ≫ s)).val.1 ≫ (E).map Y Y,
           (tetrahedraEquiv f g η ε α β K (z ≫ s)).val.2 ≫ (E).map Y Y) := by
  obtain ⟨α, β, rfl, rfl⟩ := lift_triangles f g η ε a b
  obtain ⟨s, _, hs, _⟩ := SSet.exists_coherentSection_of_rlp_monomorphisms (joint f g η ε α β)
  refine ⟨α, β, s, rfl, rfl, fun K z ↦ ?_⟩
  have h := imageTetrahedraMap_diagrams f g η ε α β E (z ≫ s)
  rw [Category.assoc, hs, Category.comp_id] at h
  exact h

end

end LeanFormalizations.CompleteSegalSpaces.RowZeroCells
