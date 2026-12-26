module

public import LeanFormalizations.InfinityCosmos.OppositeFiniteStage
public import LeanFormalizations.InfinityCosmos.OmegaCommonLifting
public import LeanFormalizations.InfinityCosmos.CommonCounitPaths
import LeanFormalizations.Quasicategories.TrivialFibrationIsoClasses
import LeanFormalizations.Quasicategories.KanHomotopyInverse
import LeanFormalizations.Quasicategories.KanReplacement

/-!
# The finite adjunction restriction as a diagonal

At compatible unit and counit edges of *Elements* Definition 2.1.1,
both one-triangle projections are trivial fibrations. Use a section
over the left triangle to put the two factors in compatible loop
coordinates. This gives the finite part of the diagonal calculation in
[A2 lifts §2](https://github.com/higher-category-formalization/directed-type-theory/blob/f003b1d560874d6623759042babd2cec0be2ade6/okf/phase2/06-adjunction/adjunction-lifts.md).
-/

public section

open CategoryTheory SimplicialCategory SSet MonoidalCategory MorphismProperty
open CartesianMonoidalCategory (fst snd lift)
open scoped Simplicial

universe v u

namespace LeanFormalizations.InfinityCosmos.AdjunctionTriangles.FiniteStage

open HomotopyTwoCategory Quasicategories ContractibleLegPaths

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {X Y : C}
local notation "V" => SimplicialCategory.homEquiv'
variable (f : of X ⟶ of Y) (g : of Y ⟶ of X)
  (η : (sHom X X).Edge (V X X (𝟙 (of X))) (V X X (f ≫ g)))
  (ε : (sHom Y Y).Edge (V Y Y (g ≫ f)) (V Y Y (𝟙 (of Y))))
  [Quasicategory (sHom X Y)] [Quasicategory (sHom Y X)] [Quasicategory (sHom Y Y)]
  (α : RightFiller f g η ε) (β : LeftFiller f g η ε)

local notation "F" => opOneCell g
local notation "G" => opOneCell f
local notation "L" => leftSpace f g η ε
local notation "R" => rightSpace f g η ε
local notation "S" => spaceOverTriangles f g η ε
local notation "P" => projection f g η ε
local notation "p" => (P ≫ fst L R)
local notation "q" => (P ≫ snd L R)

include α β

/-- Prescribe the entire right triangle and allow the left triangle to move. -/
theorem trivial_rightProjection : (monomorphisms SSet.{v}).rlp q := by
  let : Quasicategory (sHom (Opposite.op Y) (Opposite.op X)) :=
    inferInstanceAs (Quasicategory (sHom X Y))
  let : Quasicategory (sHom (Opposite.op X) (Opposite.op Y)) :=
    inferInstanceAs (Quasicategory (sHom Y X))
  let : Quasicategory (sHom (Opposite.op Y) (Opposite.op Y)) :=
    inferInstanceAs (Quasicategory (sHom Y Y))
  have h := trivial_leftProjection F G η ε
    (leftFillerOpposite f g η ε β) (rightFillerOpposite f g η ε α)
  have k := (monomorphisms SSet).rlp.comp_mem _ _
    (rlp_of_isIso _ (oppositeIso f g η ε).hom) h
  have t := (monomorphisms SSet).rlp.comp_mem _ _ k
    (rlp_of_isIso _ (rightOpposite f g η ε).inv)
  simpa only [Category.assoc, opposite_projection_assoc, swapFactors, Iso.trans_hom,
    tensorIso_hom, CartesianMonoidalCategory.tensorHom_fst_assoc,
    CartesianMonoidalCategory.braiding_hom_fst, Iso.hom_inv_id,
    Category.comp_id] using t

/-- Every section over β identifies the two triangle factors. Its graph
is exactly its restriction, with both components retained. -/
theorem section_graph (s : L ⟶ S) (hs : s ≫ p = 𝟙 L) :
    HasSimplicialHomotopyInverse s ∧ HasSimplicialHomotopyInverse (s ≫ q) ∧
      s ≫ P = lift (𝟙 L) (s ≫ q) := by
  let := kan f g η ε
  let := kanComplex_leftSpace f g η ε
  let := kanComplex_rightSpace f g η ε
  let := (isIso_toKanHomotopyCategory_map_iff_of_kan _).2
    (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ (trivial_leftProjection f g η ε α β))
  let := (isIso_toKanHomotopyCategory_map_iff_of_kan _).2
    (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ (trivial_rightProjection f g η ε α β))
  let : IsIso (toKanHomotopyCategory.map s ≫ toKanHomotopyCategory.map p) := by
    rw [← Functor.map_comp, hs, CategoryTheory.Functor.map_id]
    infer_instance
  let := IsIso.of_isIso_comp_right (toKanHomotopyCategory.map s) (toKanHomotopyCategory.map p)
  refine ⟨(isIso_toKanHomotopyCategory_map_iff_of_kan _).1 inferInstance,
    (isIso_toKanHomotopyCategory_map_iff_of_kan _).1 ?_, ?_⟩
  · rw [Functor.map_comp]
    infer_instance
  · apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, CartesianMonoidalCategory.lift_fst, hs]
    · rw [Category.assoc, CartesianMonoidalCategory.lift_snd]

local notation "U" => (eligibleCounitRepresentatives f g : SSet)

/-- The two strict squares run from the graph to the actual projection
and to the diagonal of loops at the original eligible counit. -/
theorem diagonal :
    ∃ (x : U _⦋0⦌) (s : L ⟶ S) (l : L ⟶ cylinderMappingFiber x x)
      (r : R ⟶ cylinderMappingFiber x x),
      pt x.val = Transpose.vertex ε ∧ s ≫ p = 𝟙 L ∧
      HasSimplicialHomotopyInverse s ∧ HasSimplicialHomotopyInverse l ∧
      HasSimplicialHomotopyInverse r ∧ HasSimplicialHomotopyInverse (l ⊗ₘ r) ∧
      s ≫ P = lift (𝟙 L) (s ≫ q) ∧
      lift (𝟙 L) (s ≫ q) ≫ (l ⊗ₘ r) = l ≫ lift (𝟙 _) (𝟙 _) := by
  obtain ⟨adj, _, he⟩ := (exists_adjunction_iff f g η ε).mpr ⟨β, α⟩
  obtain ⟨x, y, hx, hy, _, r, _, hr, _⟩ :=
    CommonCounit.product f g η ε ε α β ⟨adj, he⟩
  have h : x = y := by
    apply Subtype.ext
    simpa only [pt, SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv (hx.trans hy.symm)
  subst y
  obtain ⟨s, _, hs, _⟩ := SSet.exists_coherentSection_of_rlp_monomorphisms
    (trivial_leftProjection f g η ε α β)
  obtain ⟨es, et, graph⟩ := section_graph f g η ε α β s hs
  let := eligibleCounitRepresentatives_kanComplex f g
  let := cylinderMappingFiber_kanComplex x x
  let := kanComplex_leftSpace f g η ε
  let := kanComplex_rightSpace f g η ε
  let := (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 et
  let := (isIso_toKanHomotopyCategory_map_iff_of_kan _).2 hr
  have el : HasSimplicialHomotopyInverse ((s ≫ q) ≫ r) := by
    apply (isIso_toKanHomotopyCategory_map_iff_of_kan _).1
    rw [Functor.map_comp]
    infer_instance
  refine ⟨x, s, _, r, hx, hs, es, el, hr,
    hasSimplicialHomotopyInverse_binaryProduct _ _ el hr, graph, ?_⟩
  apply CartesianMonoidalCategory.hom_ext <;> simp

end

end LeanFormalizations.InfinityCosmos.AdjunctionTriangles.FiniteStage
