module

public import LeanFormalizations.InfinityCosmos.SelectedCounitPaths
public import LeanFormalizations.InfinityCosmos.FiniteTriangleDiagonal
import LeanFormalizations.Quasicategories.KanReplacement
import LeanFormalizations.Quasicategories.KanHomotopyInverse
import Mathlib.AlgebraicTopology.SimplicialSet.Nonempty

/-!
# The finite diagonal at an arbitrary pair of eligible representatives

For adjunction-lifts §§2–3, keep the selected counit as path source.
The two projections forgetting one triangle lift against all monos
even at incompatible pairs. Use the right coordinate to induce the left
coordinate through a section of the finite restriction. No identification
with a separately constructed left coordinate is needed here.
-/

public section

open CategoryTheory SimplicialCategory MonoidalCategory MorphismProperty SSet
open CartesianMonoidalCategory (lift fst snd)
open scoped Simplicial

universe v u

namespace LeanFormalizations.InfinityCosmos.AdjunctionTriangles.FiniteStage

open HomotopyTwoCategory Quasicategories ContractibleLegPaths UnitChoices

noncomputable section

private theorem trivial_empty {A B : SSet.{v}} (k : A ⟶ B) (h : ¬ B.Nonempty) :
    (monomorphisms SSet).rlp k := by
  let i := isInitialOfNotNonempty h
  let j := isInitialOfNotNonempty (X := A) (fun a ↦ h (nonempty_of_hom k))
  have : IsIso k := ⟨⟨i.to _, j.hom_ext _ _, i.hom_ext _ _⟩⟩
  exact rlp_of_isIso _ _

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {X Y : C}
  (f : of X ⟶ of Y) (g : of Y ⟶ of X)
  [Quasicategory (sHom X X)] [Quasicategory (sHom Y Y)]
  [Quasicategory (sHom Y X)] [Quasicategory (sHom X Y)]
  (s : (eligibleUnitRepresentatives f g : SSet) ⟶ UnitChoices.obj f g)
  (hs : s ≫ UnitChoices.unit f g = 𝟙 _)
  (x : (eligibleUnitRepresentatives f g : SSet) _⦋0⦌)
  (y : (eligibleCounitRepresentatives f g : SSet) _⦋0⦌)

local notation "η" => edge f g (pt x)
local notation "ε" => counitEdge f g (pt y)
local notation "t" => s ≫ toCounit f g
local notation "z" => NatTrans.app (t) _ x
local notation "W" => cylinderMappingFiber z y
local notation "L" => leftSpace f g η ε
local notation "R" => rightSpace f g η ε
local notation "S" => spaceOverTriangles f g η ε
local notation "P" => projection f g η ε
local notation "p" => (P ≫ fst L R)
local notation "q" => (P ≫ snd L R)

/-- A single triangle gives a point in the common path space, hence also
the other triangle. If no such point exists both projections are empty. -/
theorem eligible_projections :
    (monomorphisms SSet).rlp p ∧ (monomorphisms SSet).rlp q := by
  obtain ⟨u, _, k⟩ := exists_path_equivalence f g
  obtain ⟨l, r, ⟨a, _⟩, ⟨b, _⟩, _⟩ := k x y
  by_cases h : SSet.Nonempty (cylinderMappingFiber (u.app _ x) y)
  · obtain ⟨w⟩ := h
    let β := (leftVertexEquiv f g η ε).symm (a.app _ w)
    let α := (rightVertexEquiv f g η ε).symm (b.app _ w)
    exact ⟨trivial_leftProjection f g η ε α β, trivial_rightProjection f g η ε α β⟩
  · exact ⟨trivial_empty _ (fun u ↦ h (nonempty_of_hom l)),
      trivial_empty _ (fun v ↦ h (nonempty_of_hom r))⟩

/-- Retain any right path coordinate. The left coordinate is obtained by
taking the corresponding right triangle along a finite section. -/
theorem diagonal_with_right (r : R ⟶ W) (hr : HasSimplicialHomotopyInverse r) :
    ∃ (j : L ⟶ S) (l : L ⟶ W),
      j ≫ p = 𝟙 L ∧ l = (j ≫ q) ≫ r ∧
      HasSimplicialHomotopyInverse j ∧ HasSimplicialHomotopyInverse l ∧
      HasSimplicialHomotopyInverse (l ⊗ₘ r) ∧
      j ≫ P = lift (𝟙 L) (j ≫ q) ∧
      lift (𝟙 L) (j ≫ q) ≫ (l ⊗ₘ r) = l ≫ lift (𝟙 _) (𝟙 _) := by
  obtain ⟨hp, hq⟩ := eligible_projections f g x y
  obtain ⟨j, _, hj, _⟩ := exists_coherentSection_of_rlp_monomorphisms hp
  let := kan f g η ε
  let := kanComplex_leftSpace f g η ε
  let := kanComplex_rightSpace f g η ε
  let := eligibleCounitRepresentatives_kanComplex f g
  let := cylinderMappingFiber_kanComplex z y
  let := (isIso_toKanHomotopyCategory_map_iff_of_kan _).2
    (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ hp)
  let := (isIso_toKanHomotopyCategory_map_iff_of_kan _).2
    (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ hq)
  let := (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 hr
  let : IsIso (toKanHomotopyCategory.map j ≫ toKanHomotopyCategory.map p) := by
    rw [← Functor.map_comp, hj, CategoryTheory.Functor.map_id]
    infer_instance
  let := IsIso.of_isIso_comp_right (toKanHomotopyCategory.map j) (toKanHomotopyCategory.map p)
  have hl : HasSimplicialHomotopyInverse ((j ≫ q) ≫ r) := by
    apply (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
    rw [Functor.map_comp, Functor.map_comp]
    infer_instance
  refine ⟨j, _, hj, rfl, (isIso_toKanHomotopyCategory_map_iff_of_kan _).1 inferInstance,
    hl, hasSimplicialHomotopyInverse_binaryProduct _ _ hl hr, ?_, ?_⟩
  · apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, hj]
    · rw [Category.assoc, CartesianMonoidalCategory.lift_snd]
  · apply CartesianMonoidalCategory.hom_ext <;> simp

include hs in
/-- The finite restriction has the diagonal presentation for all eligible
pairs, with the same selected path source throughout. -/
theorem selected_diagonal :
    ∃ (j : L ⟶ S) (l : L ⟶ W) (r : R ⟶ W),
      j ≫ p = 𝟙 L ∧ HasSimplicialHomotopyInverse j ∧
      HasSimplicialHomotopyInverse l ∧ HasSimplicialHomotopyInverse r ∧
      HasSimplicialHomotopyInverse (l ⊗ₘ r) ∧
      j ≫ P = lift (𝟙 L) (j ≫ q) ∧
      j ≫ P ≫ (l ⊗ₘ r) = l ≫ lift (𝟙 _) (𝟙 _) := by
  obtain ⟨_, r, _, hr, _⟩ := selected_paths f g s hs x y
  obtain ⟨j, l, hj, _, ej, el, ep, a, b⟩ := diagonal_with_right f g s x y r hr
  exact ⟨j, l, r, hj, ej, el, hr, ep, a, by rw [← Category.assoc, a, b]⟩

end

end LeanFormalizations.InfinityCosmos.AdjunctionTriangles.FiniteStage
