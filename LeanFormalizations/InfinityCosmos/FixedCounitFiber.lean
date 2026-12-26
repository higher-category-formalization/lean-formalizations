module

public import LeanFormalizations.InfinityCosmos.FixedCounitSection
public import LeanFormalizations.InfinityCosmos.UnitFamilyRetraction
public import LeanFormalizations.InfinityCosmos.VaryingUnitChoices
import all LeanFormalizations.InfinityCosmos.CounitTriangleChoices
import all LeanFormalizations.InfinityCosmos.VaryingTriangleBoundary
import all LeanFormalizations.InfinityCosmos.PrescribedTransposeHomotopy
import all LeanFormalizations.Quasicategories.KanHomotopyInverse
import all LeanFormalizations.Quasicategories.SimplicialCategoryGeneratingLifts
import all LeanFormalizations.Quasicategories.CylinderMappingComponents
import all LeanFormalizations.InfinityCosmos.PrescribedTrianglePaths
import all LeanFormalizations.InfinityCosmos.AdjunctionTransposePaths
import all LeanFormalizations.Quasicategories.InverseKanHomotopyInvariance
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence
import LeanFormalizations.Quasicategories.CylinderMappingFiberKan

/-!
# Right triangles over a fixed eligible counit

For [Adjunction lifts §§1–2](https://github.com/higher-category-formalization/directed-type-theory/blob/f003b1d560874d6623759042babd2cec0be2ade6/okf/phase2/06-adjunction/adjunction-lifts.md),
first let both the unit and the long edge of the right triangle vary.
As in `CounitTriangleChoices`, the projection to the varying short-edge
parameter is trivial by the inner horn property. Here its section reads
off the fixed-counit transpose. Use both transpose homotopies to make
the long edge projection trivial, then take the fiber over the identity.
-/

public section

open CategoryTheory SimplicialCategory Limits HomotopicalAlgebra MorphismProperty SSet
open MonoidalCategory MonoidalClosed
open CartesianMonoidalCategory (lift fst snd)
open scoped Simplicial SSet.modelCategoryQuillen

universe v u

namespace LeanFormalizations.InfinityCosmos.AdjunctionTriangles.FixedCounitFiber

open HomotopyTwoCategory Quasicategories PrescribedTriangle Transpose Transpose.FixedCounit

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {X Y : C}
local notation "V" => SimplicialCategory.homEquiv'
variable (f : of X ⟶ of Y) (g : of Y ⟶ of X)
  (η : (sHom X X).Edge (V X X (𝟙 (of X))) (V X X (f ≫ g)))
  (ε : (sHom Y Y).Edge (V Y Y (g ≫ f)) (V Y Y (𝟙 (of Y))))
  {T : SSet.{v}}


private abbrev whisker := eHomWhiskerRight (C := C) SSet (g : Y ⟶ X) X

private theorem first_endpoints (k : T ⟶ M f g) :
    leftCylinderEndpoint 0 T ≫ run k ≫ whisker g = SSet.const (V Y X g) ∧
    leftCylinderEndpoint 1 T ≫ run k ≫ whisker g = SSet.const (V Y X ((g ≫ f) ≫ g)) := by
  have h := (cylinderMappingFiberHomEquiv _ _ k).property
  constructor
  · rw [← Category.assoc, run, h.1, SSet.const_comp]
    exact congrArg SSet.const ((Varying.pre_vertex g (𝟙 (of X))).trans
      (congrArg (V Y X) (Category.comp_id g)))
  · rw [← Category.assoc, run, h.2, SSet.const_comp]
    exact congrArg SSet.const ((Varying.pre_vertex g (f ≫ g)).trans
      (congrArg (V Y X) (Category.assoc g f g).symm))

private theorem exists_boundary (k : T ⟶ M f g) (l : T ⟶ L g) :
    ∃ b : (∂Δ[2] : SSet) ⊗ T ⟶ sHom Y X,
      boundary.ι 2 ▷ T ≫ b = run k ≫ whisker g ∧
      boundary.ι 0 ▷ T ≫ b = fixed T (rightSecond f g ε) ∧ boundary.ι 1 ▷ T ≫ b = run l := by
  obtain ⟨p, q⟩ := first_endpoints f g k
  have h := (cylinderMappingFiberHomEquiv _ _ l).property
  let a := familyEdge p q
  let b := familyEdge (fixed_start T (rightSecond f g ε)) (fixed_end _ _)
  let c := familyEdge h.1 h.2
  obtain ⟨r, hr⟩ := transpose_surjective (rim a b c)
  refine ⟨r, ?_, ?_, ?_⟩ <;> apply transpose_injective <;> rw [← transpose_pre, hr]
  · rw [rim₂ a b c]
    exact Equiv.symm_apply_apply SSet.yonedaEquiv _
  · rw [rim₀ a b c]
    exact Equiv.symm_apply_apply SSet.yonedaEquiv _
  · rw [rim₁ a b c]
    exact Equiv.symm_apply_apply SSet.yonedaEquiv _

private def rims : M f g ⊗ L g ⟶ (ihom (∂Δ[2] : SSet)).obj (sHom Y X) :=
  curry (exists_boundary f g ε (fst _ _) (snd _ _)).choose

private theorem faces (h : T ⟶ M f g ⊗ L g) :
    boundary.ι 2 ▷ T ≫ uncurry (h ≫ rims f g ε) = run (h ≫ fst _ _) ≫ whisker g ∧
    boundary.ι 0 ▷ T ≫ uncurry (h ≫ rims f g ε) = fixed T (rightSecond f g ε) ∧
    boundary.ι 1 ▷ T ≫ uncurry (h ≫ rims f g ε) = run (h ≫ snd _ _) := by
  obtain ⟨a, b, c⟩ := (exists_boundary f g ε (fst _ _) (snd _ _)).choose_spec
  rw [rims, uncurry_natural_left, uncurry_curry, ← whisker_exchange_assoc,
    ← whisker_exchange_assoc, ← whisker_exchange_assoc, a, b, c, run_naturality,
    run_naturality]
  refine ⟨(Category.assoc _ _ _).symm, ?_, rfl⟩
  rw [fixed, CartesianMonoidalCategory.whiskerLeft_fst_assoc]

private abbrev res (Q : SSet.{v}) := (pre (boundary 2).ι).app Q

private abbrev allTriangles : SSet.{v} := Limits.pullback (res (sHom Y X)) (rims f g ε)
private abbrev data := pullback.snd (res (sHom Y X)) (rims f g ε)
private abbrev cells := pullback.fst (res (sHom Y X)) (rims f g ε)
private abbrev base := data f g ε ≫ fst _ _
private abbrev long := data f g ε ≫ snd _ _

private theorem edges (a : T ⟶ allTriangles f g ε) :
    stdSimplex.δ 2 ▷ T ≫ uncurry (a ≫ cells f g ε) = run (a ≫ base f g ε) ≫ whisker g ∧
    stdSimplex.δ 0 ▷ T ≫ uncurry (a ≫ cells f g ε) = fixed T (rightSecond f g ε) ∧
    stdSimplex.δ 1 ▷ T ≫ uncurry (a ≫ cells f g ε) = run (a ≫ long f g ε) := by
  have h := faces f g ε (a ≫ data f g ε)
  rw [Category.assoc a, data, ← pullback.condition, ← Category.assoc a, uncurry_pre_app] at h
  simp only [← Category.assoc, ← comp_whiskerRight, boundary.ι_ι] at h
  simpa only [base, long, data, cells, Category.assoc] using h

private theorem lift_cells (k : T ⟶ M f g) (l : T ⟶ L g) (d : Δ[2] ⊗ T ⟶ sHom Y X)
    (h₂ : stdSimplex.δ 2 ▷ T ≫ d = run k ≫ whisker g)
    (h₀ : stdSimplex.δ 0 ▷ T ≫ d = fixed T (rightSecond f g ε))
    (h₁ : stdSimplex.δ 1 ▷ T ≫ d = run l) :
    ∃ w : T ⟶ allTriangles f g ε, w ≫ base f g ε = k ∧ w ≫ long f g ε = l ∧
      uncurry (w ≫ cells f g ε) = d := by
  have h : curry d ≫ res (sHom Y X) = lift k l ≫ rims f g ε := by
    apply uncurry_injective
    rw [res, uncurry_pre_app, uncurry_curry]
    obtain ⟨p, q, r⟩ := faces f g ε (lift k l)
    apply boundary_ext
    · rw [← Category.assoc, ← comp_whiskerRight, boundary.ι_ι, h₂, p,
        CartesianMonoidalCategory.lift_fst]
    · rw [← Category.assoc, ← comp_whiskerRight, boundary.ι_ι, h₀, q]
    · rw [← Category.assoc, ← comp_whiskerRight, boundary.ι_ι, h₁, r,
        CartesianMonoidalCategory.lift_snd]
  refine ⟨pullback.lift _ _ h, ?_, ?_, ?_⟩
  · rw [base, data, pullback.lift_snd_assoc, CartesianMonoidalCategory.lift_fst]
  · rw [long, data, pullback.lift_snd_assoc, CartesianMonoidalCategory.lift_snd]
  · rw [cells, pullback.lift_fst, uncurry_curry]

private theorem ext {a b : T ⟶ allTriangles f g ε} (hk : a ≫ base f g ε = b ≫ base f g ε)
    (hd : uncurry (a ≫ cells f g ε) = uncurry (b ≫ cells f g ε)) : a = b := by
  apply pullback.hom_ext (uncurry_injective hd)
  apply CartesianMonoidalCategory.hom_ext
  · simpa only [base, data, Category.assoc] using hk
  rw [Category.assoc, Category.assoc]
  apply (cylinderMappingFiberHomEquiv _ _).injective
  apply Subtype.ext
  change run (a ≫ long f g ε) = run (b ≫ long f g ε)
  rw [← (edges f g ε a).2.2, hd, (edges f g ε b).2.2]

private theorem trivial_base [Quasicategory (sHom Y X)] :
    (monomorphisms SSet.{v}).rlp (base f g ε) := by
  intro A B i hi
  let : Mono i := hi
  constructor
  intro a k sq
  obtain ⟨p, q, _⟩ := edges f g ε a
  obtain ⟨s, t⟩ := first_endpoints f g k
  obtain ⟨d, hd, u, w⟩ := exists_relative_triangle_from_edges i (uncurry (a ≫ cells f g ε))
    (run k ≫ whisker g) (fixed B (rightSecond f g ε))
    (by rw [p, sq.w, run_naturality, Category.assoc])
    (by rw [q, fixed, CartesianMonoidalCategory.whiskerLeft_fst_assoc])
    (by rw [t, fixed_start])
  obtain ⟨l, hl⟩ := exists_diagonal s (fixed_end _ _) d u w
  obtain ⟨x, hx, _, h⟩ := lift_cells f g ε k l d u w hl
  refine ⟨⟨⟨x, ext f g ε ?_ ?_, hx⟩⟩⟩
  · rw [Category.assoc, hx, sq.w]
  · rw [Category.assoc, uncurry_natural_left, h, hd]

private theorem fibration_long [Quasicategory (sHom Y X)] [Quasicategory (sHom X X)] :
    Fibration (long f g ε) := by
  let := cylinderMappingFiber_kanComplex (V X X (𝟙 (of X))) (V X X (f ≫ g))
  let := cylinderMappingFiber_kanComplex (V Y X g) (V Y X g)
  have hp : Fibration (snd (M f g) (L g)) := (modelCategoryQuillen.fibration_iff _).2
    (modelCategoryQuillen.J.rlp.of_isPullback
      (IsPullback.of_isLimit_binaryFan_of_isTerminal
        (CartesianMonoidalCategory.tensorProductIsBinaryProduct (M f g) (L g)) terminalIsTerminal)
      ((modelCategoryQuillen.fibration_iff (terminal.from (M f g))).1 inferInstance))
  let : (M f g ⊗ L g).KanComplex := isFibrant_of_fibration (snd (M f g) (L g))
  have hd : Fibration (data f g ε) := CounitChoices.fibration_boundary (rims f g ε)
  unfold long
  infer_instance

variable [Quasicategory (sHom Y X)] [Quasicategory (sHom X X)]

private theorem trivial_long (α : RightFiller f g η ε) (β : LeftFiller f g η ε) :
    (monomorphisms SSet.{v}).rlp (long f g ε) := by
  let := cylinderMappingFiber_kanComplex (V X X (𝟙 (of X))) (V X X (f ≫ g))
  let := cylinderMappingFiber_kanComplex (V Y X g) (V Y X g)
  let := fibration_long f g ε
  let : (allTriangles f g ε).KanComplex := isFibrant_of_fibration (long f g ε)
  obtain ⟨m, n⟩ := FixedCounit.choices f g η ε
  obtain ⟨s, h, k, _⟩ := lift_cells f g ε (𝟙 _) m.map m.triangle m.first m.second m.diagonal
  have hs := InverseLimitMatching.homotopyInverse_of_comp_right s (base f g ε)
    (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ (trivial_base f g ε))
    (by rw [h]; exact hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ (rlp_of_isIso _ _))
  obtain ⟨i, ⟨a⟩, ⟨b⟩⟩ := InverseLimitMatching.homotopyInverse_of_comp_left s (long f g ε)
    hs (by rw [k]; exact ⟨n.map, UnitFamily.retraction f g η ε β m n,
      FixedCounit.section_homotopy f g η ε α m n⟩)
  exact rlp_monomorphisms_of_fibration_of_homotopyInverse _ i a b

private abbrev identityPair : M f g ⟶ M f g ⊗ L g :=
  lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _ ≫ Transpose.vertex (Edge.id (V Y X g)))

private abbrev prescribed := identityPair f g ≫ rims f g ε

/-- The space of actual units and right triangle fillers at ε. -/
def obj : SSet.{v} := Limits.pullback (res (sHom Y X)) (prescribed f g ε)

/-- Forget the right triangle. -/
def unit : obj f g ε ⟶ M f g := pullback.snd _ (prescribed f g ε)

/-- The entire triangle diagram in the hom from Y to X. -/
def triangle : obj f g ε ⟶ (ihom Δ[2]).obj (sHom Y X) :=
  pullback.fst (res (sHom Y X)) (prescribed f g ε)

omit [Quasicategory (sHom Y X)] [Quasicategory (sHom X X)] in
private theorem square :
    IsPullback (triangle f g ε) (unit f g ε) (res (sHom Y X)) (prescribed f g ε) :=
  IsPullback.of_hasPullback _ _

omit [Quasicategory (sHom Y X)] [Quasicategory (sHom X X)] in
private theorem id_square :
    IsPullback (identityPair f g) (stdSimplex.isTerminalObj₀.from _) (snd _ _)
      (Transpose.vertex (Edge.id (V Y X g))) := by
  refine IsPullback.mk' (CartesianMonoidalCategory.lift_snd _ _) ?_ ?_
  · intro T a b h _
    simpa only [identityPair, Category.assoc, CartesianMonoidalCategory.lift_fst,
      Category.comp_id] using congrArg (· ≫ fst _ _) h
  · intro T a b h
    refine ⟨a ≫ fst _ _, ?_, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, identityPair, CartesianMonoidalCategory.lift_fst, Category.comp_id]
    · rw [Category.assoc, identityPair, CartesianMonoidalCategory.lift_snd, ← Category.assoc,
        stdSimplex.isTerminalObj₀.hom_ext ((a ≫ fst _ _) ≫ stdSimplex.isTerminalObj₀.from _) b, h]

private theorem trivial_of_fillers (α : RightFiller f g η ε) (β : LeftFiller f g η ε) :
    (monomorphisms SSet.{v}).rlp (terminal.from (obj f g ε)) := by
  have t : IsPullback (cells f g ε) (data f g ε) (res (sHom Y X)) (rims f g ε) :=
    IsPullback.of_hasPullback _ _
  have p := (square f g ε).of_right' t
  have r := p.paste_vert (id_square f g)
  have q := (monomorphisms SSet.{v}).rlp.of_isPullback r (trivial_long f g η ε α β)
  have e := stdSimplex.isTerminalObj₀.uniqueUpToIso terminalIsTerminal
  have h := (monomorphisms SSet.{v}).rlp.comp_mem _ e.hom q (rlp_of_isIso _ _)
  rwa [terminal.hom_ext ((unit f g ε ≫ stdSimplex.isTerminalObj₀.from _) ≫ e.hom)
    (terminal.from (obj f g ε))] at h

omit [Quasicategory (sHom Y X)] [Quasicategory (sHom X X)] in
private theorem prescribed_edges (k : T ⟶ M f g) :
    boundary.ι 2 ▷ T ≫ uncurry (k ≫ prescribed f g ε) = run k ≫ whisker g ∧
    boundary.ι 0 ▷ T ≫ uncurry (k ≫ prescribed f g ε) = fixed T (rightSecond f g ε) ∧
    boundary.ι 1 ▷ T ≫ uncurry (k ≫ prescribed f g ε) = fixed T (Edge.id (V Y X g)) := by
  obtain ⟨a, b, c⟩ := faces f g ε (k ≫ identityPair f g)
  rw [Category.assoc k _ (fst _ _), identityPair, CartesianMonoidalCategory.lift_fst,
    Category.comp_id] at a
  rw [Category.assoc k _ (snd _ _), identityPair, CartesianMonoidalCategory.lift_snd,
    ← Category.assoc k _ (Transpose.vertex _), run_naturality, run_vertex, fixed,
    CartesianMonoidalCategory.whiskerLeft_fst_assoc] at c
  exact ⟨a, b, c⟩

omit [Quasicategory (sHom Y X)] [Quasicategory (sHom X X)] in
/-- Read all three edges of an arbitrary family without choosing a presentation. -/
theorem faces_of_map (a : T ⟶ obj f g ε) :
    stdSimplex.δ 2 ▷ T ≫ uncurry (a ≫ triangle f g ε) =
      run (a ≫ unit f g ε) ≫ eHomWhiskerRight (C := C) SSet (g : Y ⟶ X) X ∧
    stdSimplex.δ 0 ▷ T ≫ uncurry (a ≫ triangle f g ε) =
      fixed T (rightSecond f g ε) ∧
    stdSimplex.δ 1 ▷ T ≫ uncurry (a ≫ triangle f g ε) = fixed T (Edge.id (V Y X g)) := by
  have h := prescribed_edges f g ε (a ≫ unit f g ε)
  rw [Category.assoc, ← (square f g ε).w, ← Category.assoc, uncurry_pre_app] at h
  simp only [← Category.assoc, ← comp_whiskerRight, boundary.ι_ι] at h
  simpa only [Category.assoc] using h

omit [Quasicategory (sHom Y X)] [Quasicategory (sHom X X)] in
/-- Ordinary simplicial parameters keep all three sides, including the
whiskering of the varying unit cylinder. -/
theorem diagrams (k : T ⟶ M f g) (d : Δ[2] ⊗ T ⟶ sHom Y X) :
    (∃! a : T ⟶ obj f g ε, a ≫ unit f g ε = k ∧ uncurry (a ≫ triangle f g ε) = d) ↔
      stdSimplex.δ 2 ▷ T ≫ d = run k ≫ eHomWhiskerRight (C := C) SSet (g : Y ⟶ X) X ∧
      stdSimplex.δ 0 ▷ T ≫ d = fixed T (rightSecond f g ε) ∧
      stdSimplex.δ 1 ▷ T ≫ d = fixed T (Edge.id (V Y X g)) := by
  constructor
  · rintro ⟨a, ⟨rfl, rfl⟩, _⟩
    exact faces_of_map f g ε a
  · rintro ⟨p, q, r⟩
    have h : curry d ≫ res (sHom Y X) = k ≫ prescribed f g ε := by
      apply uncurry_injective
      rw [res, uncurry_pre_app, uncurry_curry]
      obtain ⟨a, b, c⟩ := prescribed_edges f g ε k
      apply boundary_ext
      · rw [← Category.assoc, ← comp_whiskerRight, boundary.ι_ι, p, a]
      · rw [← Category.assoc, ← comp_whiskerRight, boundary.ι_ι, q, b]
      · rw [← Category.assoc, ← comp_whiskerRight, boundary.ι_ι, r, c]
    refine ⟨(square f g ε).lift _ _ h, ⟨IsPullback.lift_snd _ _ _ _, ?_⟩, ?_⟩
    · rw [IsPullback.lift_fst, uncurry_curry]
    · rintro w ⟨a, b⟩
      apply (square f g ε).hom_ext
      · apply uncurry_injective
        rw [IsPullback.lift_fst, uncurry_curry, b]
      · rw [IsPullback.lift_snd, a]

omit [Quasicategory (sHom Y X)] [Quasicategory (sHom X X)] in
private theorem prescribed_at :
    Transpose.vertex η ≫ prescribed f g ε = functionSpaceDiagramPoint
      (rim (rightFirst f g η) (rightSecond f g ε) (Edge.id (V Y X g))) := by
  obtain ⟨p, q, r⟩ := prescribed_edges f g ε (Transpose.vertex η)
  apply uncurry_injective
  have h := uncurry_functionSpaceDiagramPoint
    (rim (rightFirst f g η) (rightSecond f g ε) (Edge.id (V Y X g))) Δ[0]
  rw [stdSimplex.isTerminalObj₀.hom_ext
    (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[0]) (𝟙 _), Category.id_comp] at h
  rw [h]
  apply boundary_ext
  · erw [p, run_vertex, whisker, preUnit,
      CartesianMonoidalCategory.whiskerRight_fst_assoc, rim₂]
  · erw [q, CartesianMonoidalCategory.whiskerRight_fst_assoc, rim₀]
    rfl
  · erw [r, CartesianMonoidalCategory.whiskerRight_fst_assoc, rim₁]

omit [Quasicategory (sHom X X)] in
/-- Specifying a unit leaves precisely the old right triangle space,
preserving its entire triangle. -/
theorem fiber :
    ∃ j : rightSpace f g η ε ⟶ obj f g ε,
      j ≫ triangle f g ε = rightDiagram f g η ε ≫ underlying _ _ ∧
      IsPullback j (stdSimplex.isTerminalObj₀.from _) (unit f g ε) (Transpose.vertex η) := by
  have h : IsPullback (rightDiagram f g η ε ≫ underlying _ _) (stdSimplex.isTerminalObj₀.from _)
      (res (sHom Y X)) (Transpose.vertex η ≫ prescribed f g ε) := by
    rw [prescribed_at]
    exact triangle_square _ _ _
  exact ⟨_, (square f g ε).lift_fst _ _ _, h.of_right' (square f g ε)⟩

theorem fibration_unit : Fibration (unit f g ε) := by
  let := cylinderMappingFiber_kanComplex (V X X (𝟙 (of X))) (V X X (f ≫ g))
  exact CounitChoices.fibration_boundary (prescribed f g ε)

theorem kan : (obj f g ε).KanComplex := by
  let := cylinderMappingFiber_kanComplex (V X X (𝟙 (of X))) (V X X (f ≫ g))
  let := fibration_unit f g ε
  exact isFibrant_of_fibration (unit f g ε)


variable [Quasicategory (sHom X Y)]

private theorem witnesses (h : ∃ a : Bicategory.Adjunction f g, a.counit = edgeTwoCell ε) :
    ∃ e : (sHom X X).Edge (V X X (𝟙 (of X))) (V X X (f ≫ g)),
      Nonempty (LeftFiller f g e ε × RightFiller f g e ε) := by
  obtain ⟨adj, u⟩ := h
  obtain ⟨e, he⟩ := exists_edge adj.unit
  refine ⟨e, (exists_adjunction_iff f g e ε).mp ⟨adj, ?_, u⟩⟩
  apply twoCellEquiv.injective
  exact he.symm.trans (twoCellEquiv_edgeTwoCell e).symm

/-- Arbitrary families of units and right triangles extend over monomorphisms. -/
theorem contractible (h : ∃ a : Bicategory.Adjunction f g, a.counit = edgeTwoCell ε) :
    (monomorphisms SSet.{v}).rlp (terminal.from (obj f g ε)) := by
  obtain ⟨e, ⟨β, α⟩⟩ := witnesses f g ε h
  exact trivial_of_fillers f g e ε α β

/-- Every resulting unit is eligible without restricting the unit parameter. -/
theorem eligible (h : ∃ a : Bicategory.Adjunction f g, a.counit = edgeTwoCell ε) :
    ∃ l : obj f g ε ⟶ (eligibleUnitRepresentatives f g : SSet),
      l ≫ (eligibleUnitRepresentatives f g).ι = unit f g ε := by
  obtain ⟨e, ⟨β, α⟩⟩ := witnesses f g ε h
  obtain ⟨adj, he, _⟩ := (exists_adjunction_iff f g e ε).mpr ⟨β, α⟩
  obtain ⟨j, _, p⟩ := fiber f g e ε
  let z := SSet.yonedaEquiv.symm (rightVertexEquiv f g e ε α) ≫ j
  have hz : z ≫ unit f g ε = Transpose.vertex e := by
    unfold z
    rw [Category.assoc, p.w, ← Category.assoc,
      stdSimplex.isTerminalObj₀.hom_ext (_ ≫ _) (𝟙 _), Category.id_comp]
  have inj := (SimplicialCategoryGenerators.bijective_mapπ₀
    (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ (contractible f g ε h))).injective
  rw [eligibleUnitRepresentatives, factors_componentSubcomplex_iff]
  intro t
  refine ⟨adj, ?_⟩
  have ht : π₀.mk t = π₀.mk (SSet.yonedaEquiv z) := by
    apply inj
    change π₀.mk _ = π₀.mk _
    rw [← Equiv.apply_symm_apply SSet.yonedaEquiv t, ← SSet.yonedaEquiv_comp,
      ← SSet.yonedaEquiv_comp, terminal.hom_ext (_ ≫ _) (z ≫ _)]
  rw [← mapπ₀_mk, ht, mapπ₀_mk, ← SSet.yonedaEquiv_comp, hz, CounitChoices.edge_vertex]
  exact he.trans (unitMappingComponentsEquiv_edgeComponent f g e).symm

end

end LeanFormalizations.InfinityCosmos.AdjunctionTriangles.FixedCounitFiber
