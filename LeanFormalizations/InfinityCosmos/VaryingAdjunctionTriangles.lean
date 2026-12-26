module

public import LeanFormalizations.InfinityCosmos.VaryingTriangleBoundary
import all LeanFormalizations.Quasicategories.CylinderMappingComponents
import all LeanFormalizations.Quasicategories.KanHomotopyInverse
import LeanFormalizations.Quasicategories.KanProductComparison
import LeanFormalizations.Quasicategories.KanPullbackCospans
import LeanFormalizations.InfinityCosmos.QuasicategoryRepresentableEquivalences

/-!
# Simultaneous triangle choices over the jointly eligible representatives

For *Elements*, Definition 2.1.1 and the finite triangle data in
[A2 §1](https://github.com/higher-category-formalization/directed-type-theory/blob/f003b1d560874d6623759042babd2cec0be2ade6/okf/phase2/06-adjunction/adjunction.md),
retain both actual triangles over the same unit and counit.
The comparison is on the total spaces over the comparison of representatives.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory SimplicialCategory SSet
open CartesianMonoidalCategory (fst snd lift tensorHom_fst tensorHom_snd tensorProductIsBinaryProduct)
open scoped Simplicial SSet.modelCategoryQuillen

universe v u w

namespace LeanFormalizations.InfinityCosmos.AdjunctionTriangles.Varying

open Quasicategories HomotopyTwoCategory PrescribedTriangle

noncomputable section

private theorem fib_product {A B A' B' : SSet.{v}} (k : A ⟶ A') (l : B ⟶ B')
    (hk : Fibration k) (hl : Fibration l) : Fibration (k ⊗ₘ l) := by
  let p : ∀ i, pairFunction A B i ⟶ pairFunction A' B' i
    | .left => k
    | .right => l
  refine fibration_of_limit_fans (X := pairFunction A B)
    (Y := pairFunction A' B') (tensorProductIsBinaryProduct A B)
    (tensorProductIsBinaryProduct A' B') (k ⊗ₘ l) p ?_ ?_
  · rintro (_ | _)
    · exact tensorHom_fst k l
    · exact tensorHom_snd k l
  · rintro (_ | _)
    · exact hk
    · exact hl

private theorem pair_square {A B U W P S : SSet.{v}}
    {a : A ⟶ U} {b : B ⟶ W} {p : U ⟶ P} {q : W ⟶ S} {x : Δ[0] ⟶ P} {y : Δ[0] ⟶ S}
    (h : IsPullback a (stdSimplex.isTerminalObj₀.from _) p x)
    (k : IsPullback b (stdSimplex.isTerminalObj₀.from _) q y) :
    IsPullback (a ⊗ₘ b) (stdSimplex.isTerminalObj₀.from _) (p ⊗ₘ q) (lift x y) := by
  refine IsPullback.mk' ?_ ?_ ?_
  · apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, tensorHom_fst, ← Category.assoc, tensorHom_fst, Category.assoc,
        h.w, Category.assoc, CartesianMonoidalCategory.lift_fst, ← Category.assoc]
      exact congrArg (· ≫ x) (stdSimplex.isTerminalObj₀.hom_ext _ _)
    · rw [Category.assoc, tensorHom_snd, ← Category.assoc, tensorHom_snd, Category.assoc,
        k.w, Category.assoc, CartesianMonoidalCategory.lift_snd, ← Category.assoc]
      exact congrArg (· ≫ y) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  · intro T u v e _
    apply CartesianMonoidalCategory.hom_ext
    · apply h.hom_ext _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
      rw [Category.assoc, Category.assoc, ← tensorHom_fst a b, ← Category.assoc, e,
        Category.assoc]
    · apply k.hom_ext _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
      rw [Category.assoc, Category.assoc, ← tensorHom_snd a b, ← Category.assoc, e,
        Category.assoc]
  · intro T u v e
    have hx := congrArg (· ≫ fst _ _) e
    have hy := congrArg (· ≫ snd _ _) e
    rw [Category.assoc, Category.assoc, tensorHom_fst, CartesianMonoidalCategory.lift_fst,
      ← Category.assoc] at hx
    rw [Category.assoc, Category.assoc, tensorHom_snd, CartesianMonoidalCategory.lift_snd,
      ← Category.assoc] at hy
    refine ⟨lift (h.lift _ _ hx) (k.lift _ _ hy), ?_, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, tensorHom_fst, CartesianMonoidalCategory.lift_fst_assoc, h.lift_fst]
    · rw [Category.assoc, tensorHom_snd, CartesianMonoidalCategory.lift_snd_assoc, k.lift_fst]

theorem vertex_edge {Q : SSet.{v}} {x y : Q _⦋0⦌} (t : Δ[0] ⟶ cylinderMappingFiber x y) :
    t = Transpose.vertex (cylinderMappingFiberVertexEquiv x y (SSet.yonedaEquiv t)) := by
  let e := cylinderMappingFiberVertexEquiv x y (SSet.yonedaEquiv t)
  have h : (cylinderMappingFiberInclusion x y).app _ (SSet.yonedaEquiv t) =
      arrowVertexOfEdge e := by
    rw [arrowVertexOfEdge, show e = _ from rfl, Equiv.symm_apply_apply]
  rw [arrowVertexOfEdge_eq] at h
  apply (cylinderMappingFiberHomEquiv x y).injective
  apply Subtype.ext
  change Transpose.run t = Transpose.run (Transpose.vertex e)
  rw [Transpose.run_vertex, Transpose.run, cylinderMappingFiberHomEquiv_uncurry]
  change MonoidalClosed.uncurry (t ≫ cylinderMappingFiberInclusion x y) = _
  rw [← SSet.yonedaEquiv_comp] at h
  have ht : t ≫ cylinderMappingFiberInclusion x y =
      functionSpaceDiagramPoint (SSet.yonedaEquiv.symm e.edge) := by
    apply SSet.yonedaEquiv.injective
    rw [functionSpaceDiagramPoint, Equiv.apply_symm_apply, h]
    rfl
  rw [ht, uncurry_point]

abbrev restriction (Q R : SSet.{v}) :=
  extensionCoreRestriction (boundary 2).ι Q ⊗ₘ extensionCoreRestriction (boundary 2).ι R

private theorem fib_restriction (Q R : SSet.{v}) [Q.Quasicategory] [R.Quasicategory] :
    Fibration (restriction Q R) :=
  fib_product _ _ (fibration_extensionCoreRestriction _ _) (fibration_extensionCoreRestriction _ _)

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {X Y : C}
    (f : of X ⟶ of Y) (g : of Y ⟶ of X)
    [Quasicategory (sHom X X)] [Quasicategory (sHom Y Y)]

local notation "V" => SimplicialCategory.homEquiv'
local notation "J" => jointAdjunctionRepresentatives f g
local notation "E" => eligibleUnitRepresentatives f g
local notation "D" => eligibleCounitRepresentatives f g
local notation "R" => restriction (sHom X Y) (sHom Y X)

abbrev unit : (J : SSet.{v}) ⟶ unitMappingFiber f g :=
  (J).ι ≫ fst _ _ ≫ (E).ι
abbrev counit : (J : SSet.{v}) ⟶ counitMappingFiber f g :=
  (J).ι ≫ snd _ _ ≫ (D).ι

local instance jointKan : (J : SSet.{v}).KanComplex :=
  jointAdjunctionRepresentatives_kanComplex f g

/-- Two boundaries with a common varying pair of representatives. -/
abbrev rims := lift (leftRim f g (unit f g) (counit f g)) (rightRim f g (unit f g) (counit f g))

/-- Both full triangles over one point in the joint locus. -/
abbrev choices := Limits.pullback R (rims f g)
abbrev diagrams := pullback.fst R (rims f g)
abbrev projection := pullback.snd R (rims f g)

theorem prescribed : diagrams f g ≫ R = projection f g ≫ rims f g := pullback.condition

theorem fibration_projection [Quasicategory (sHom X Y)] [Quasicategory (sHom Y X)] :
    Fibration (projection f g) := by
  let := fib_restriction (sHom X Y) (sHom Y X)
  exact kanFibration_pullback_snd _ _

theorem kan_choices [Quasicategory (sHom X Y)] [Quasicategory (sHom Y X)] :
    (choices f g).KanComplex := by
  let := fibration_projection f g
  exact isFibrant_of_fibration (projection f g)

variable (z : Δ[0] ⟶ (jointAdjunctionRepresentatives f g : SSet))

abbrev unitEdge := cylinderMappingFiberVertexEquiv _ _ (SSet.yonedaEquiv (z ≫ unit f g))
abbrev counitEdge := cylinderMappingFiberVertexEquiv _ _ (SSet.yonedaEquiv (z ≫ counit f g))

local notation "η" => unitEdge f g z
local notation "ε" => counitEdge f g z

/-- At every joint representative, retain precisely the product of the
two prescribed triangle spaces, with the actual diagram projections. -/
theorem fiber :
    ∃ i : leftSpace f g η ε ⊗ rightSpace f g η ε ⟶ choices f g,
      IsPullback i (stdSimplex.isTerminalObj₀.from _) (projection f g) z ∧
      i ≫ diagrams f g = leftDiagram f g η ε ⊗ₘ rightDiagram f g η ε := by
  have l := left_point f g (unit f g) (counit f g) η ε z (vertex_edge _) (vertex_edge _)
  have r := right_point f g (unit f g) (counit f g) η ε z (vertex_edge _) (vertex_edge _)
  have sq : IsPullback (leftDiagram f g η ε ⊗ₘ rightDiagram f g η ε)
      (stdSimplex.isTerminalObj₀.from _) R (z ≫ rims f g) := by
    rw [rims, CartesianMonoidalCategory.comp_lift, l, r]
    exact pair_square (isPullback_forget _ _ _) (isPullback_forget _ _ _)
  have outer := IsPullback.of_hasPullback R (rims f g)
  exact ⟨_, sq.of_right' outer, outer.lift_fst _ _ _⟩

/-- Joint eligibility gives lifts at each vertex, without choosing a
section over the entire space of representatives. -/
theorem lift_point [Quasicategory (sHom X Y)] [Quasicategory (sHom Y X)] :
    ∃ a : Δ[0] ⟶ choices f g, a ≫ projection f g = z := by
  have h := (factors_jointAdjunctionRepresentatives_iff_fillers f g (J).ι).mp
    ⟨𝟙 _, Category.id_comp _⟩ (SSet.yonedaEquiv z)
  have e : Nonempty (LeftFiller f g η ε × RightFiller f g η ε) := by
    unfold unitEdge counitEdge
    rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp]
    exact h
  obtain ⟨a, b⟩ := e
  obtain ⟨i, sq, _⟩ := fiber f g z
  let v := lift (SSet.yonedaEquiv.symm (leftVertexEquiv f g η ε a))
    (SSet.yonedaEquiv.symm (rightVertexEquiv f g η ε b))
  exact ⟨v ≫ i, by rw [Category.assoc, sq.w, ← Category.assoc,
    stdSimplex.isTerminalObj₀.hom_ext (v ≫ _) (𝟙 _), Category.id_comp]⟩

section Comparison

variable {C' : Type w} [Category.{v} C'] [SimplicialCategory C']
  (F : EnrichedFunctor SSet.{v} C C')
  [Quasicategory (sHom X Y)] [Quasicategory (sHom Y X)]
  [Quasicategory (sHom (F.obj X) (F.obj X))] [Quasicategory (sHom (F.obj X) (F.obj Y))]
  [Quasicategory (sHom (F.obj Y) (F.obj X))] [Quasicategory (sHom (F.obj Y) (F.obj Y))]
  (hXX : categoricalEquivalences (F.map X X))
  (hXY : categoricalEquivalences (F.map X Y))
  (hYX : categoricalEquivalences (F.map Y X))
  (hYY : categoricalEquivalences (F.map Y Y))

local notation "Ff" => imageArrow F f
local notation "Fg" => imageArrow F g
local notation "k" => jointAdjunctionRepresentativesMap f g F hXX hXY hYX hYY
local notation "m" => F.map X Y
local notation "n" => F.map Y X

theorem unit_map : k ≫ unit Ff Fg = unit f g ≫ unitMappingFiberMap F f g := by
  unfold unit
  rw [← Category.assoc, jointAdjunctionRepresentativesMap_ι, Category.assoc,
    ← Category.assoc (_ ⊗ₘ _), tensorHom_fst, Category.assoc,
    eligibleUnitRepresentativesMap_ι F f g hXX hXY hYX hYY,
    Category.assoc, Category.assoc]

theorem counit_map : k ≫ counit Ff Fg = counit f g ≫ counitMappingFiberMap F f g := by
  unfold counit
  rw [← Category.assoc, jointAdjunctionRepresentativesMap_ι, Category.assoc,
    ← Category.assoc (_ ⊗ₘ _), tensorHom_snd, Category.assoc,
    eligibleCounitRepresentativesMap_ι F f g hXX hXY hYX hYY,
    Category.assoc, Category.assoc]

abbrev post (A : SSet.{v}) := extensionCorePostcomp A m ⊗ₘ extensionCorePostcomp A n

theorem rims_map :
    rims f g ≫ post (X := X) (Y := Y) F ∂Δ[2] = k ≫ rims Ff Fg := by
  have a := unit_map f g F hXX hXY hYX hYY
  have b := counit_map f g F hXX hXY hYX hYY
  apply CartesianMonoidalCategory.hom_ext
  · rw [Category.assoc, post, tensorHom_fst, Category.assoc, rims, rims,
      CartesianMonoidalCategory.lift_fst_assoc, CartesianMonoidalCategory.lift_fst]
    exact left_natural f g _ _ F _ _ _ a b
  · rw [Category.assoc, post, tensorHom_snd, Category.assoc, rims, rims,
      CartesianMonoidalCategory.lift_snd_assoc, CartesianMonoidalCategory.lift_snd]
    exact right_natural f g _ _ F _ _ _ a b

local notation "A₂" => post (X := X) (Y := Y) F Δ[2]
local notation "A₀" => post (X := X) (Y := Y) F ∂Δ[2]

private theorem restriction_map {P S P' S' : SSet.{v}} (d : P ⟶ P') (e : S ⟶ S') :
    restriction P S ≫ (extensionCorePostcomp ∂Δ[2] d ⊗ₘ extensionCorePostcomp ∂Δ[2] e) =
      (extensionCorePostcomp Δ[2] d ⊗ₘ extensionCorePostcomp Δ[2] e) ≫ restriction P' S' := by
  unfold restriction
  rw [tensorHom_comp_tensorHom, tensorHom_comp_tensorHom,
    extensionCoreRestriction_naturality, extensionCoreRestriction_naturality]

/-- Postcompose the two triangles over the existing joint comparison. -/
def compare : choices f g ⟶ choices Ff Fg :=
  pullback.map _ _ _ _ A₂ k A₀ (restriction_map m n)
    (rims_map f g F hXX hXY hYX hYY)

local notation "M" => compare f g F hXX hXY hYX hYY

theorem compare_diagrams :
    M ≫ diagrams Ff Fg = diagrams f g ≫ A₂ := by
  simp only [compare, pullback.map, diagrams, pullback.lift_fst]

theorem compare_projection :
    M ≫ projection Ff Fg = projection f g ≫ k := by
  simp only [compare, pullback.map, projection, pullback.lift_snd]

private theorem kan_pair (A P S : SSet.{v}) [P.Quasicategory] [S.Quasicategory] :
    (extensionCore A P ⊗ extensionCore A S).KanComplex := by
  let : (extensionCore A P).KanComplex := kanComplex_equivalenceCore _
  let : (extensionCore A S).KanComplex := kanComplex_equivalenceCore _
  exact kanComplex_binaryProduct _ _

omit [Quasicategory (sHom X X)] [Quasicategory (sHom Y Y)]
    [Quasicategory (sHom (F.obj X) (F.obj X))] [Quasicategory (sHom (F.obj Y) (F.obj Y))] in
include hXY hYX in
private theorem post_inverse (A : SSet.{v}) :
    HasSimplicialHomotopyInverse (post (X := X) (Y := Y) F A) :=
  hasSimplicialHomotopyInverse_binaryProduct _ _
    (hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences (hXY.ihom_map A))
    (hasSimplicialHomotopyInverse_equivalenceCoreMap_of_categoricalEquivalences (hYX.ihom_map A))

/-- A local equivalence compares the full space with η, ε and both triangles varying. -/
theorem compare_inverse : HasSimplicialHomotopyInverse M := by
  let := kan_pair Δ[2] (sHom X Y) (sHom Y X)
  let := kan_pair ∂Δ[2] (sHom X Y) (sHom Y X)
  let := kan_pair Δ[2] (sHom (F.obj X) (F.obj Y)) (sHom (F.obj Y) (F.obj X))
  let := kan_pair ∂Δ[2] (sHom (F.obj X) (F.obj Y)) (sHom (F.obj Y) (F.obj X))
  let := fib_restriction (sHom X Y) (sHom Y X)
  let := fib_restriction (sHom (F.obj X) (F.obj Y)) (sHom (F.obj Y) (F.obj X))
  exact hasSimplicialHomotopyInverse_pullbackMap_of_kanCospans k A₂ A₀
    (rims_map f g F hXX hXY hYX hYY).symm (restriction_map m n).symm
    (hasSimplicialHomotopyInverse_jointAdjunctionRepresentativesMap f g F hXX hXY hYX hYY)
    (post_inverse F hXY hYX _) (post_inverse F hXY hYX _)

end Comparison
end
end LeanFormalizations.InfinityCosmos.AdjunctionTriangles.Varying
