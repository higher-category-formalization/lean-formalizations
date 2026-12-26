module

public import LeanFormalizations.InfinityCosmos.VaryingAdjunctionTriangles
public import LeanFormalizations.InfinityCosmos.CounitTriangleChoices
import all LeanFormalizations.InfinityCosmos.CounitTriangleChoices
import all LeanFormalizations.InfinityCosmos.PrescribedTrianglePaths
import all LeanFormalizations.InfinityCosmos.AdjunctionTransposeHomotopy
import all LeanFormalizations.InfinityCosmos.AdjunctionTransposePaths
import LeanFormalizations.Quasicategories.KanVertexFiberCriterion

/-!
# Right triangles over the space of eligible units

For [Adjunction lifts §1](https://github.com/higher-category-formalization/directed-type-theory/blob/f003b1d560874d6623759042babd2cec0be2ade6/okf/phase2/06-adjunction/adjunction-lifts.md)
and *Elements* Definition 2.1.1, let the unit vary in U. Pull back along
the boundary with sides ηg, gε and the identity of g. Initially allow
every counit. The strict unit fibers recover the fixed-unit calculation,
which gives eligibility of ε and relative lifting over U.
-/

public section

open CategoryTheory SimplicialCategory Limits HomotopicalAlgebra MorphismProperty SSet
open MonoidalCategory MonoidalClosed
open CartesianMonoidalCategory (lift fst snd)
open scoped Simplicial SSet.modelCategoryQuillen

universe v u

namespace LeanFormalizations.InfinityCosmos.AdjunctionTriangles.UnitChoices

open HomotopyTwoCategory Quasicategories PrescribedTriangle Transpose

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {X Y : C}
local notation "V" => SimplicialCategory.homEquiv'
variable (f : of X ⟶ of Y) (g : of Y ⟶ of X)
  [Quasicategory (sHom X X)] [Quasicategory (sHom Y Y)]

local notation "U" => (eligibleUnitRepresentatives f g : SSet)
local notation "K₀" => counitMappingFiber f g
local notation "B" => (K₀ ⊗ U)
local notation "E" => eligibleUnitRepresentatives f g
abbrev restriction (Q : SSet.{v}) := (pre (boundary 2).ι).app Q
local notation "R" => restriction (sHom Y X)

local instance unitsKan : (U).KanComplex := eligibleUnitRepresentatives_kanComplex f g
local instance counitsKan : (K₀).KanComplex := cylinderMappingFiber_kanComplex _ _
local instance baseKan : (B).KanComplex := kanComplex_binaryProduct _ _

abbrev boundaryMap := Varying.rightRim f g (snd K₀ U ≫ (E).ι) (fst _ _) ≫ underlying _ _

/-- A varying eligible unit, an unrestricted counit and a whole right triangle. -/
abbrev obj := Limits.pullback R (boundaryMap f g)
abbrev triangle := pullback.fst R (boundaryMap f g)
abbrev pair := pullback.snd R (boundaryMap f g)
abbrev unit := pair f g ≫ snd _ _
abbrev counit := pair f g ≫ fst _ _

/-- All three sides are prescribed even for non-Kan parameters. -/
theorem faces {T : SSet.{v}} (a : T ⟶ obj f g) :
    stdSimplex.δ 2 ▷ T ≫ uncurry (a ≫ triangle f g) =
      run (a ≫ unit f g ≫ (E).ι) ≫ eHomWhiskerRight SSet (show Y ⟶ X from g) X ∧
    stdSimplex.δ 0 ▷ T ≫ uncurry (a ≫ triangle f g) =
      run (a ≫ counit f g) ≫ eHomWhiskerLeft SSet Y (show Y ⟶ X from g) ∧
    stdSimplex.δ 1 ▷ T ≫ uncurry (a ≫ triangle f g) = fixed T (Edge.id (V Y X g)) := by
  obtain ⟨p, q, r⟩ := (Varying.right_sides f g (snd K₀ U ≫ (E).ι) (fst _ _)).pre (a ≫ pair f g)
  have h : (a ≫ pair f g) ≫ boundaryMap f g = (a ≫ triangle f g) ≫ R := by
    rw [Category.assoc, pair, ← pullback.condition, Category.assoc, triangle]
  rw [← Category.assoc, ← run_naturality] at p q
  rw [fixed, CartesianMonoidalCategory.whiskerLeft_fst_assoc] at r
  rw [boundaryMap] at h
  simp only [Category.assoc _ (Varying.rightRim _ _ _ _) _, h, uncurry_pre_app,
    ← Category.assoc, ← comp_whiskerRight, boundary.ι_ι] at p q r
  simpa only [unit, counit, Category.assoc] using And.intro p (And.intro q r)

variable (z : Δ[0] ⟶ (eligibleUnitRepresentatives f g : SSet.{v}))

abbrev edge : (sHom X X).Edge (V X X (𝟙 (of X))) (V X X (f ≫ g)) :=
  cylinderMappingFiberVertexEquiv _ _ (SSet.yonedaEquiv (z ≫ (E).ι))
local notation "η" => edge f g z

omit [Quasicategory (sHom Y Y)] in
theorem eligible_unit : ∃ adj : Bicategory.Adjunction f g, adj.unit = edgeTwoCell η := by
  have h := (factors_eligibleUnitRepresentatives_iff f g (E).ι).mp
    ⟨𝟙 _, Category.id_comp _⟩ (SSet.yonedaEquiv z)
  unfold edge
  rw [SSet.yonedaEquiv_comp]
  exact h

private abbrev over : K₀ ⟶ B := lift (𝟙 K₀) (stdSimplex.isTerminalObj₀.from _ ≫ z)

private theorem restricted :
    over f g z ≫ boundaryMap f g = CounitChoices.prescribed f g η := by
  obtain ⟨p, q, r⟩ := (Varying.right_sides f g (snd K₀ U ≫ (E).ι) (fst _ _)).pre (over f g z)
  obtain ⟨a, b, c⟩ := CounitChoices.prescribed_edges f g η (𝟙 _)
  rw [← Category.assoc, ← run_naturality, ← Category.assoc, over,
    CartesianMonoidalCategory.lift_snd, Category.assoc _ z, Varying.vertex_edge (z ≫ (E).ι),
    run_naturality, run_vertex, fixed, CartesianMonoidalCategory.whiskerLeft_fst_assoc,
    Category.assoc (fst _ _), SSet.yonedaEquiv_symm_comp] at p
  erw [pre_edge g η] at p
  rw [← Category.assoc, ← run_naturality, over, CartesianMonoidalCategory.lift_fst] at q
  rw [fixed, CartesianMonoidalCategory.whiskerLeft_fst_assoc] at r
  rw [Category.id_comp] at a b c
  apply uncurry_injective
  rw [boundaryMap, ← Category.assoc]
  exact boundary_ext (p.trans a.symm) (q.trans b.symm) (r.trans c.symm)

omit [Quasicategory (sHom Y Y)] in
private theorem over_square :
    IsPullback (over f g z) (stdSimplex.isTerminalObj₀.from _) (snd _ _) z := by
  refine IsPullback.mk' (CartesianMonoidalCategory.lift_snd _ _) ?_ ?_
  · intro T a b h _
    simpa only [over, Category.assoc, CartesianMonoidalCategory.lift_fst,
      Category.comp_id] using congrArg (· ≫ fst _ _) h
  · intro T a b h
    refine ⟨a ≫ fst _ _, ?_, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, over, CartesianMonoidalCategory.lift_fst, Category.comp_id]
    · rw [Category.assoc, over, CartesianMonoidalCategory.lift_snd, ← Category.assoc,
        stdSimplex.isTerminalObj₀.hom_ext ((a ≫ fst _ _) ≫ stdSimplex.isTerminalObj₀.from _) b, h]

/-- The strict fiber at a unit retains the entire diagram and the original counit. -/
theorem fiber :
    ∃ j : CounitChoices.obj f g η ⟶ obj f g,
      IsPullback j (stdSimplex.isTerminalObj₀.from _) (unit f g) z ∧
      j ≫ counit f g = CounitChoices.counit f g η ∧
      j ≫ triangle f g = CounitChoices.triangle f g η := by
  have h : IsPullback (CounitChoices.triangle f g η) (CounitChoices.counit f g η)
      R (over f g z ≫ boundaryMap f g) := by
    rw [restricted]
    exact CounitChoices.square f g η
  have s := IsPullback.of_hasPullback R (boundaryMap f g)
  have k := h.of_right' s
  have t := k.paste_vert (over_square f g z)
  rw [stdSimplex.isTerminalObj₀.hom_ext (_ ≫ _) (stdSimplex.isTerminalObj₀.from _)] at t
  refine ⟨_, t, ?_, s.lift_fst _ _ _⟩
  · rw [counit, ← Category.assoc, pair, k.w, Category.assoc, over,
      CartesianMonoidalCategory.lift_fst, Category.comp_id]

variable [Quasicategory (sHom Y X)] [Quasicategory (sHom X Y)]

omit [Quasicategory (sHom X Y)] in
theorem fibration_unit : Fibration (unit f g) := by
  have hp : Fibration (snd K₀ U) := (modelCategoryQuillen.fibration_iff _).2
    (modelCategoryQuillen.J.rlp.of_isPullback
      (IsPullback.of_isLimit_binaryFan_of_isTerminal
        (CartesianMonoidalCategory.tensorProductIsBinaryProduct K₀ U) terminalIsTerminal)
      ((modelCategoryQuillen.fibration_iff (terminal.from K₀)).1 inferInstance))
  have h : Fibration (pair f g) := CounitChoices.fibration_boundary (boundaryMap f g)
  unfold unit
  infer_instance

/-- Relative extension for any varying eligible unit, including an empty base. -/
theorem trivial_unit : (monomorphisms SSet.{v}).rlp (unit f g) := by
  let := fibration_unit f g
  apply rlp_monomorphisms_of_fibration_of_trivial_vertexFibers
  intro x
  obtain ⟨_, h, _⟩ := fiber f g x
  rw [← terminal.hom_ext (h.isoPullback.inv ≫ terminal.from _) (terminal.from _)]
  exact (monomorphisms SSet).rlp.comp_mem _ _ (rlp_of_isIso _ _)
    (CounitChoices.contractible f g _ (eligible_unit f g x))

/-- Eligibility of the counit is a consequence, even for a varying family. -/
theorem eligible_counit :
    ∃ l : obj f g ⟶ (eligibleCounitRepresentatives f g : SSet),
      l ≫ (eligibleCounitRepresentatives f g).ι = counit f g := by
  apply (factors_eligibleCounitRepresentatives_iff f g _).mpr
  intro x
  let a := SSet.yonedaEquiv.symm x
  let u := a ≫ unit f g
  obtain ⟨j, h, hc, _⟩ := fiber f g u
  have eq : a ≫ unit f g = 𝟙 _ ≫ u := (Category.id_comp _).symm
  let b := h.lift a (𝟙 _) eq
  have hb : b ≫ CounitChoices.counit f g (edge f g u) = a ≫ counit f g := by
    rw [← hc, ← Category.assoc, show b ≫ j = a from h.lift_fst _ _ _]
  have p := (factors_eligibleCounitRepresentatives_iff f g _).mp
    (CounitChoices.eligible f g _ (eligible_unit f g u)) (SSet.yonedaEquiv b)
  rw [← SSet.yonedaEquiv_comp, hb, SSet.yonedaEquiv_comp, show SSet.yonedaEquiv a = x from
    Equiv.apply_symm_apply _ _] at p
  exact p

end

end LeanFormalizations.InfinityCosmos.AdjunctionTriangles.UnitChoices
