module

public import LeanFormalizations.InfinityCosmos.UnitSectionComponents
public import LeanFormalizations.InfinityCosmos.FixedCounitFiber
import all LeanFormalizations.InfinityCosmos.FixedCounitFiber
import all LeanFormalizations.InfinityCosmos.CounitTriangleChoices
import all LeanFormalizations.InfinityCosmos.PrescribedTrianglePaths
import all LeanFormalizations.InfinityCosmos.AdjunctionTransposeHomotopy
import all LeanFormalizations.InfinityCosmos.AdjunctionTransposePaths
import LeanFormalizations.Quasicategories.KanVertexFiberCriterion

/-!
# The other projection of the space of right triangles

For the one-triangle construction of adjunction-lifts §§1–2 (the right
identity of *Elements* Definition 2.1.1), project to eligible counits.
The fixed-counit model allows every unit. Its eligibility theorem lets us
restrict the base without changing the space of triangles.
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

local notation "E" => eligibleUnitRepresentatives f g
local notation "W" => eligibleCounitRepresentatives f g
local notation "U" => (eligibleUnitRepresentatives f g : SSet)
local notation "K₀" => counitMappingFiber f g
local notation "R" => restriction (sHom Y X)

local instance unitSpaceKan : (U).KanComplex := eligibleUnitRepresentatives_kanComplex f g
local instance counitFiberKan : (K₀).KanComplex := cylinderMappingFiber_kanComplex _ _
local instance pairSpaceKan : (K₀ ⊗ U).KanComplex := kanComplex_binaryProduct _ _

variable (z : Δ[0] ⟶ (eligibleCounitRepresentatives f g : SSet.{v}))

/-- The actual edge represented by an eligible counit vertex. -/
abbrev counitEdge : (sHom Y Y).Edge (V Y Y (g ≫ f)) (V Y Y (𝟙 (of Y))) :=
  cylinderMappingFiberVertexEquiv _ _ (SSet.yonedaEquiv (z ≫ (W).ι))
local notation "ε" => counitEdge f g z

omit [Quasicategory (sHom X X)] in
theorem counitEdge_eligible : ∃ a : Bicategory.Adjunction f g, a.counit = edgeTwoCell ε := by
  have h := (factors_eligibleCounitRepresentatives_iff f g (W).ι).mp
    ⟨𝟙 _, Category.id_comp _⟩ (SSet.yonedaEquiv z)
  unfold counitEdge
  rw [SSet.yonedaEquiv_comp]
  exact h

private abbrev atCounit : U ⟶ K₀ ⊗ U :=
  lift (stdSimplex.isTerminalObj₀.from _ ≫ z ≫ (W).ι) (𝟙 _)

private theorem rim_atCounit :
    atCounit f g z ≫ boundaryMap f g = (E).ι ≫ FixedCounitFiber.prescribed f g ε := by
  obtain ⟨p, q, r⟩ := (Varying.right_sides f g (snd K₀ U ≫ (E).ι) (fst _ _)).pre
    (atCounit f g z)
  obtain ⟨a, b, c⟩ := FixedCounitFiber.prescribed_edges f g ε (E).ι
  rw [← Category.assoc, ← run_naturality, ← Category.assoc, atCounit,
    CartesianMonoidalCategory.lift_snd, Category.id_comp] at p
  have hz : atCounit f g z ≫ fst _ _ = stdSimplex.isTerminalObj₀.from _ ≫ z ≫ (W).ι :=
    CartesianMonoidalCategory.lift_fst _ _
  rw [← Category.assoc, ← run_naturality, hz,
    Varying.vertex_edge (z ≫ (W).ι), run_naturality, run_vertex, fixed,
    CartesianMonoidalCategory.whiskerLeft_fst_assoc, Category.assoc (fst _ _),
    SSet.yonedaEquiv_symm_comp] at q
  erw [post_edge ε g] at q
  rw [fixed, CartesianMonoidalCategory.whiskerLeft_fst_assoc] at r
  apply uncurry_injective
  rw [boundaryMap, ← Category.assoc]
  exact boundary_ext (p.trans a.symm) (q.trans b.symm) (r.trans c.symm)

private theorem atCounit_square :
    IsPullback (atCounit f g z) (stdSimplex.isTerminalObj₀.from _) (fst _ _) (z ≫ (W).ι) := by
  refine IsPullback.mk' (CartesianMonoidalCategory.lift_fst _ _) ?_ ?_
  · intro T a b h _
    simpa only [atCounit, Category.assoc, CartesianMonoidalCategory.lift_snd,
      Category.comp_id] using congrArg (· ≫ snd _ _) h
  · intro T a b h
    refine ⟨a ≫ snd _ _, ?_, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, atCounit, CartesianMonoidalCategory.lift_fst, ← Category.assoc,
        stdSimplex.isTerminalObj₀.hom_ext ((a ≫ snd _ _) ≫ stdSimplex.isTerminalObj₀.from _) b, h]
    · rw [Category.assoc, atCounit, CartesianMonoidalCategory.lift_snd, Category.comp_id]

/-- Restricting the unit coordinate to eligible units loses no triangles. -/
private theorem eligible_square {l : FixedCounitFiber.obj f g ε ⟶ U}
    (hl : l ≫ (E).ι = FixedCounitFiber.unit f g ε) :
    IsPullback (FixedCounitFiber.triangle f g ε) l R
      (atCounit f g z ≫ boundaryMap f g) := by
  rw [rim_atCounit]
  have s := FixedCounitFiber.square f g ε
  refine IsPullback.mk' (by rw [← Category.assoc, hl]; exact s.w) ?_ ?_
  · intro T a b h k
    exact s.hom_ext h (by rw [← hl, ← Category.assoc, k, Category.assoc])
  · intro T a b h
    rw [← Category.assoc] at h
    refine ⟨s.lift a (b ≫ (E).ι) h, s.lift_fst _ _ _, ?_⟩
    rw [← cancel_mono (E).ι, Category.assoc, hl, s.lift_snd]

variable [Quasicategory (sHom Y X)] [Quasicategory (sHom X Y)]

/-- The strict counit fiber, over the original unit and the entire right triangle. -/
theorem counitFiber :
    ∃ j : FixedCounitFiber.obj f g ε ⟶ obj f g,
      IsPullback j (stdSimplex.isTerminalObj₀.from _) (toCounit f g) z ∧
      j ≫ unit f g ≫ (E).ι = FixedCounitFiber.unit f g ε ∧
      j ≫ triangle f g = FixedCounitFiber.triangle f g ε := by
  obtain ⟨l, hl⟩ := FixedCounitFiber.eligible f g ε (counitEdge_eligible f g z)
  have s := IsPullback.of_hasPullback R (boundaryMap f g)
  have k := (eligible_square f g z hl).of_right' s
  have t := k.paste_vert (atCounit_square f g z)
  rw [stdSimplex.isTerminalObj₀.hom_ext (_ ≫ _) (stdSimplex.isTerminalObj₀.from _)] at t
  have m : IsPullback z (𝟙 _) (W).ι (z ≫ (W).ι) :=
    IsPullback.of_vert_isIso_mono ⟨(Category.id_comp _).symm⟩
  change IsPullback _ _ (counit f g) _ at t
  rw [← toCounit_ι, ← Category.comp_id (stdSimplex.isTerminalObj₀.from _)] at t
  refine ⟨_, t.of_bot ?_ m, ?_, s.lift_fst _ _ _⟩
  · rw [← cancel_mono (W).ι, Category.assoc, Category.assoc]
    simpa only [Category.comp_id] using t.w
  · rw [unit, ← Category.assoc, ← Category.assoc, pair, k.w, Category.assoc l,
      atCounit, CartesianMonoidalCategory.lift_snd, Category.comp_id, hl]

theorem fibration_toCounit : Fibration (toCounit f g) := by
  have hp : Fibration (fst K₀ U) := (modelCategoryQuillen.fibration_iff _).2
    (modelCategoryQuillen.J.rlp.of_isPullback
      (IsPullback.of_isLimit_binaryFan_of_isTerminal
        (CartesianMonoidalCategory.tensorProductIsBinaryProduct K₀ U) terminalIsTerminal).flip
      ((modelCategoryQuillen.fibration_iff (terminal.from U)).1 inferInstance))
  have h : Fibration (pair f g) := CounitChoices.fibration_boundary (boundaryMap f g)
  have p : IsPullback (𝟙 _) (toCounit f g) (counit f g) (W).ι :=
    IsPullback.of_horiz_isIso_mono ⟨by rw [Category.id_comp, toCounit_ι]⟩
  exact (modelCategoryQuillen.fibration_iff _).2
    (modelCategoryQuillen.J.rlp.of_isPullback p
      ((modelCategoryQuillen.fibration_iff _).1 (show Fibration (counit f g) by
        unfold counit
        infer_instance)))

/-- Relative extension over the whole eligible counit space. Together with
`trivial_unit` this gives a span of trivial fibrations on the same triples. -/
theorem trivial_toCounit : (monomorphisms SSet.{v}).rlp (toCounit f g) := by
  let := fibration_toCounit f g
  apply rlp_monomorphisms_of_fibration_of_trivial_vertexFibers
  intro x
  obtain ⟨_, h, _⟩ := counitFiber f g x
  rw [← terminal.hom_ext (h.isoPullback.inv ≫ terminal.from _) (terminal.from _)]
  exact (monomorphisms SSet).rlp.comp_mem _ _ (rlp_of_isIso _ _)
    (FixedCounitFiber.contractible f g _ (counitEdge_eligible f g x))

end

end LeanFormalizations.InfinityCosmos.AdjunctionTriangles.UnitChoices
