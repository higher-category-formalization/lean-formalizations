module

public import LeanFormalizations.InfinityCosmos.FiniteAdjunctionSpace
public import LeanFormalizations.Quasicategories.PathsToFiber

/-!
# Paths with the left triangle fixed

For the [A2 §1](https://github.com/higher-category-formalization/directed-type-theory/blob/f003b1d560874d6623759042babd2cec0be2ade6/okf/phase2/06-adjunction/adjunction.md)
finite restriction fix the arrows, both edges of *Elements* Definition
2.1.1 and the left triangle β. Take the fiber at the right triangle α
only in a second step. Paths from a finite witness over β ending in
that fiber project to paths of right triangles.
-/

public section

open CategoryTheory SimplicialCategory SSet HomotopicalAlgebra Limits MorphismProperty
open MonoidalCategory
open CartesianMonoidalCategory (fst snd lift lift_fst lift_snd)
open scoped Simplicial SSet.modelCategoryQuillen

universe v u

namespace LeanFormalizations.InfinityCosmos.AdjunctionTriangles.FiniteStage.FixedBeta

open HomotopyTwoCategory Quasicategories JointTetrahedron ContractibleLegPaths

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {X Y : C}
local notation "V" => SimplicialCategory.homEquiv'
variable (f : of X ⟶ of Y) (g : of Y ⟶ of X)
  (η : (sHom X X).Edge (V X X (𝟙 (of X))) (V X X (f ≫ g)))
  (ε : (sHom Y Y).Edge (V Y Y (g ≫ f)) (V Y Y (𝟙 (of Y))))
  [Quasicategory (sHom Y X)] [Quasicategory (sHom X Y)]
  (β : LeftFiller f g η ε)

local notation "L" => leftSpace f g η ε
local notation "R" => rightSpace f g η ε
local notation "b" => leftVertexEquiv f g η ε β
local notation "P" => FiniteStage.projection f g η ε

abbrev insert : R ⟶ L ⊗ R := lift (SSet.const b) (𝟙 R)

local notation "I" => insert f g η ε β

omit [Quasicategory (sHom Y X)] [Quasicategory (sHom X Y)] in
theorem insert_square :
    IsPullback I (stdSimplex.isTerminalObj₀.from R) (fst L R) (pt b) := by
  refine IsPullback.mk' ?_ ?_ ?_
  · rw [insert, lift_fst, pt, comp_const]
  · intro K x y e _
    simpa only [Category.assoc, insert, lift_snd, Category.comp_id] using
      congrArg (· ≫ snd L R) e
  · intro K x y h
    refine ⟨x ≫ snd L R, ?_, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, insert, lift_fst, h, pt, comp_const, comp_const]
    · rw [Category.assoc, insert, lift_snd, Category.comp_id]

abbrev space : SSet.{v} := Limits.pullback P I
abbrev forget : space f g η ε β ⟶ spaceOverTriangles f g η ε := pullback.fst P I
abbrev right : space f g η ε β ⟶ R := pullback.snd P I

local notation "Z" => space f g η ε β
local notation "j" => forget f g η ε β
local notation "p" => right f g η ε β

theorem over_left :
    IsPullback j (stdSimplex.isTerminalObj₀.from Z) (P ≫ fst L R) (pt b) := by
  rw [stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from Z)
    (p ≫ stdSimplex.isTerminalObj₀.from R)]
  exact (IsPullback.of_hasPullback P I).paste_vert (insert_square f g η ε β)

theorem fibration_right [Quasicategory (sHom Y Y)] : Fibration p := by
  let := FiniteStage.fibration f g η ε
  exact kanFibration_pullback_snd P I

variable (α : RightFiller f g η ε)
local notation "a" => rightVertexEquiv f g η ε α
local notation "J" => tetrahedra f g η ε α β
local notation "i" => Exists.choose (FiniteStage.fiber f g η ε α β)

omit [Quasicategory (sHom Y X)] [Quasicategory (sHom X Y)] in
theorem pair_eq : pair f g η ε α β = pt a ≫ I := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [pair, lift_fst, Category.assoc, insert, lift_fst, comp_const,
      SSet.yonedaEquiv_symm_zero]
  · rw [pair, lift_snd, Category.assoc, insert, lift_snd, Category.comp_id, pt,
      SSet.yonedaEquiv_symm_zero]

private theorem exists_inclusion :
    ∃ k : J ⟶ Z, k ≫ j = i ∧ IsPullback k (stdSimplex.isTerminalObj₀.from J) p (pt a) := by
  have h := (FiniteStage.fiber f g η ε α β).choose_spec.1
  have h := (congrArg (IsPullback i (stdSimplex.isTerminalObj₀.from J) P)
    (pair_eq f g η ε β α)).mp h
  have u := IsPullback.of_hasPullback P I
  exact ⟨_, u.lift_fst _ _ _, h.of_right' u⟩

def inclusion : J ⟶ Z := (exists_inclusion f g η ε β α).choose

local notation "k" => inclusion f g η ε β α

theorem square : IsPullback k (stdSimplex.isTerminalObj₀.from J) p (pt a) :=
  (exists_inclusion f g η ε β α).choose_spec.2

@[reassoc] theorem inclusion_forget : k ≫ j = i :=
  (exists_inclusion f g η ε β α).choose_spec.1

def iterated : J ≅ PathsToFiber.fiber p a := (square f g η ε β α).isoPullback

@[reassoc] theorem iterated_inv_inclusion :
    (iterated f g η ε β α).inv ≫ k = PathsToFiber.incl p a :=
  (square f g η ε β α).isoPullback_inv_fst

local notation "s" => omega f g η ε α
local notation "t" => tau f g η ε β

/-- The isomorphism of fibers retains both actual tetrahedra. -/
theorem diagrams {K : SSet.{v}} (x : K ⟶ PathsToFiber.fiber p a) :
    (x ≫ (iterated f g η ε β α).inv) ≫ first s t ≫ full s =
      x ≫ PathsToFiber.incl p a ≫ j ≫ firstDiagram f g η ε ∧
    (x ≫ (iterated f g η ε β α).inv) ≫ second s t ≫ full t =
      x ≫ PathsToFiber.incl p a ≫ j ≫ secondDiagram f g η ε := by
  obtain ⟨_, d₁, d₂⟩ := (FiniteStage.fiber f g η ε α β).choose_spec
  constructor
  · rw [← d₁, ← inclusion_forget, Category.assoc x,
      Category.assoc k, ← Category.assoc (iterated f g η ε β α).inv, iterated_inv_inclusion]
  · rw [← d₂, ← inclusion_forget, Category.assoc x,
      Category.assoc k, ← Category.assoc (iterated f g η ε β α).inv, iterated_inv_inclusion]

variable (z : (space f g η ε β).obj (Opposite.op ⦋0⦌))

/-- Start at a specified finite lift over β and end at any compatible
pair of tetrahedra over the prescribed α and β. -/
abbrev toPair : SSet.{v} := PathsToFiber.obj p a z
abbrev rightPath : toPair f g η ε β α z ⟶ cylinderMappingFiber ((p).app _ z) a :=
  PathsToFiber.project p a z
def endpoint : toPair f g η ε β α z ⟶ J :=
  PathsToFiber.eval p a z ≫ (iterated f g η ε β α).inv

theorem values {K : SSet.{v}} (u : K ⟶ toPair f g η ε β α z) :
    u ≫ endpoint f g η ε β α z ≫ k =
      u ≫ PathsToFiber.path p a z ≫ fixedSourceArrowsTarget z ∧
    (cylinderMappingFiberHomEquiv _ _ (u ≫ rightPath f g η ε β α z)).val =
      (fixedSourceArrowsHomEquiv z (u ≫ PathsToFiber.path p a z)).val ≫ p := by
  refine ⟨?_, PathsToFiber.project_val p a z u⟩
  rw [endpoint, Category.assoc (PathsToFiber.eval p a z), iterated_inv_inclusion,
    PathsToFiber.eval_incl]

variable [Quasicategory (sHom Y Y)]

theorem trivial_trace : (monomorphisms SSet.{v}).rlp (rightPath f g η ε β α z) := by
  let := fibration_right f g η ε β
  exact PathsToFiber.trivial_project p a z

end

end LeanFormalizations.InfinityCosmos.AdjunctionTriangles.FiniteStage.FixedBeta
