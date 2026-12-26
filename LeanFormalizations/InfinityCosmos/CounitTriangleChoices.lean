module

public import LeanFormalizations.InfinityCosmos.PrescribedTrianglePaths
public import LeanFormalizations.InfinityCosmos.AdjunctionTriangleSpaces
import all LeanFormalizations.Quasicategories.KanHomotopyInverse
import all LeanFormalizations.Quasicategories.SimplicialCategoryGeneratingLifts
import all LeanFormalizations.Quasicategories.CylinderMappingComponents
import all LeanFormalizations.InfinityCosmos.PrescribedTrianglePaths
import all LeanFormalizations.InfinityCosmos.AdjunctionTransposePaths
import LeanFormalizations.InfinityCosmos.PrescribedTransposeHomotopy
import all LeanFormalizations.Quasicategories.InverseKanHomotopyInvariance
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence
import LeanFormalizations.Quasicategories.CylinderMappingFiberKan
import LeanFormalizations.Quasicategories.EquivalenceCoreUniversalProperty
import LeanFormalizations.Quasicategories.FunctionSpaceRestrictionIsomorphisms
import LeanFormalizations.Quasicategories.SectionSpaceRestriction
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import LeanFormalizations.Quasicategories.CylinderMappingFiberEquivalence

/-!
# Counits and right triangles over an eligible unit

[Adjunction lifts §§1–2](https://github.com/higher-category-formalization/directed-type-theory/blob/f003b1d560874d6623759042babd2cec0be2ade6/okf/phase2/06-adjunction/adjunction-lifts.md)
considers the fiber of Pα → U. First allow the long edge of α to vary.
Forgetting the triangle retains the counit and has the lifting property
of inner horn restriction. A section followed by reading the long edge
is the transpose at g and the identity. For an eligible unit this makes
the long edge projection a trivial Kan fibration. Take its fiber at 1_g.
-/

public section

open CategoryTheory SimplicialCategory Limits HomotopicalAlgebra MorphismProperty SSet
open MonoidalCategory MonoidalClosed
open CartesianMonoidalCategory (lift fst snd)
open scoped Simplicial SSet.modelCategoryQuillen

universe v u

namespace LeanFormalizations.InfinityCosmos.AdjunctionTriangles.CounitChoices

open HomotopyTwoCategory Quasicategories PrescribedTriangle Transpose

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {X Y : C}
local notation "V" => SimplicialCategory.homEquiv'
variable (f : of X ⟶ of Y) (g : of Y ⟶ of X)
  (η : (sHom X X).Edge (V X X (𝟙 (of X))) (V X X (f ≫ g)))
  (ε : (sHom Y Y).Edge (V Y Y (g ≫ f)) (V Y Y (𝟙 (of Y))))
  {T : SSet.{v}}

private abbrev post := eHomWhiskerLeft SSet Y (show Y ⟶ X from g)

private theorem second_endpoints (k : T ⟶ K f g) :
    leftCylinderEndpoint 0 T ≫ run k ≫ post g = SSet.const (V Y X ((g ≫ f) ≫ g)) ∧
    leftCylinderEndpoint 1 T ≫ run k ≫ post g = SSet.const (V Y X g) := by
  have h := (cylinderMappingFiberHomEquiv _ _ k).property
  constructor
  · rw [← Category.assoc, run, h.1, SSet.const_comp]
    exact congrArg SSet.const (post_vertex (g ≫ f) g)
  · rw [← Category.assoc, run, h.2, SSet.const_comp, post, post_vertex (𝟙 (of Y)) g]
    exact congrArg SSet.const (congrArg (V Y X) (Category.id_comp g))

private theorem exists_boundary (k : T ⟶ K f g) (l : T ⟶ L g) :
    ∃ b : (∂Δ[2] : SSet) ⊗ T ⟶ sHom Y X,
      boundary.ι 2 ▷ T ≫ b = fixed T (rightFirst f g η) ∧
      boundary.ι 0 ▷ T ≫ b = run k ≫ post g ∧ boundary.ι 1 ▷ T ≫ b = run l := by
  obtain ⟨p, q⟩ := second_endpoints f g k
  have h := (cylinderMappingFiberHomEquiv _ _ l).property
  let a := familyEdge (fixed_start T (rightFirst f g η)) (fixed_end _ _)
  let b := familyEdge p q
  let c := familyEdge h.1 h.2
  obtain ⟨r, hr⟩ := transpose_surjective (rim a b c)
  refine ⟨r, ?_, ?_, ?_⟩ <;> apply transpose_injective <;> rw [← transpose_pre, hr]
  · rw [rim₂ a b c]
    exact Equiv.symm_apply_apply SSet.yonedaEquiv _
  · rw [rim₀ a b c]
    exact Equiv.symm_apply_apply SSet.yonedaEquiv _
  · rw [rim₁ a b c]
    exact Equiv.symm_apply_apply SSet.yonedaEquiv _

private def rims : K f g ⊗ L g ⟶ (ihom (∂Δ[2] : SSet)).obj (sHom Y X) :=
  curry (exists_boundary f g η (fst _ _) (snd _ _)).choose

private theorem faces (h : T ⟶ K f g ⊗ L g) :
    boundary.ι 2 ▷ T ≫ uncurry (h ≫ rims f g η) = fixed T (rightFirst f g η) ∧
    boundary.ι 0 ▷ T ≫ uncurry (h ≫ rims f g η) = run (h ≫ fst _ _) ≫ post g ∧
    boundary.ι 1 ▷ T ≫ uncurry (h ≫ rims f g η) = run (h ≫ snd _ _) := by
  obtain ⟨a, b, c⟩ := (exists_boundary f g η (fst _ _) (snd _ _)).choose_spec
  rw [rims, uncurry_natural_left, uncurry_curry, ← whisker_exchange_assoc,
    ← whisker_exchange_assoc, ← whisker_exchange_assoc, a, b, c, run_naturality,
    run_naturality]
  refine ⟨?_, (Category.assoc _ _ _).symm, rfl⟩
  rw [fixed, CartesianMonoidalCategory.whiskerLeft_fst_assoc]

private abbrev res (Q : SSet.{v}) := (pre (boundary 2).ι).app Q

private abbrev allTriangles : SSet.{v} := Limits.pullback (res (sHom Y X)) (rims f g η)
private abbrev data := pullback.snd (res (sHom Y X)) (rims f g η)
private abbrev cells := pullback.fst (res (sHom Y X)) (rims f g η)
private abbrev base := data f g η ≫ fst _ _
private abbrev long := data f g η ≫ snd _ _

private theorem edges (a : T ⟶ allTriangles f g η) :
    stdSimplex.δ 2 ▷ T ≫ uncurry (a ≫ cells f g η) = fixed T (rightFirst f g η) ∧
    stdSimplex.δ 0 ▷ T ≫ uncurry (a ≫ cells f g η) = run (a ≫ base f g η) ≫ post g ∧
    stdSimplex.δ 1 ▷ T ≫ uncurry (a ≫ cells f g η) = run (a ≫ long f g η) := by
  have h := faces f g η (a ≫ data f g η)
  rw [Category.assoc a, data, ← pullback.condition, ← Category.assoc a, uncurry_pre_app] at h
  simp only [← Category.assoc, ← comp_whiskerRight, boundary.ι_ι] at h
  simpa only [base, long, data, cells, Category.assoc] using h

private theorem lift_cells (k : T ⟶ K f g) (l : T ⟶ L g) (d : Δ[2] ⊗ T ⟶ sHom Y X)
    (h₂ : stdSimplex.δ 2 ▷ T ≫ d = fixed T (rightFirst f g η))
    (h₀ : stdSimplex.δ 0 ▷ T ≫ d = run k ≫ post g)
    (h₁ : stdSimplex.δ 1 ▷ T ≫ d = run l) :
    ∃ w : T ⟶ allTriangles f g η, w ≫ base f g η = k ∧ w ≫ long f g η = l ∧
      uncurry (w ≫ cells f g η) = d := by
  have h : curry d ≫ res (sHom Y X) = lift k l ≫ rims f g η := by
    apply uncurry_injective
    rw [res, uncurry_pre_app, uncurry_curry]
    obtain ⟨p, q, r⟩ := faces f g η (lift k l)
    apply boundary_ext
    · rw [← Category.assoc, ← comp_whiskerRight, boundary.ι_ι, h₂, p]
    · rw [← Category.assoc, ← comp_whiskerRight, boundary.ι_ι, h₀, q,
        CartesianMonoidalCategory.lift_fst]
    · rw [← Category.assoc, ← comp_whiskerRight, boundary.ι_ι, h₁, r,
        CartesianMonoidalCategory.lift_snd]
  refine ⟨pullback.lift _ _ h, ?_, ?_, ?_⟩
  · rw [base, data, pullback.lift_snd_assoc, CartesianMonoidalCategory.lift_fst]
  · rw [long, data, pullback.lift_snd_assoc, CartesianMonoidalCategory.lift_snd]
  · rw [cells, pullback.lift_fst, uncurry_curry]

private theorem ext {a b : T ⟶ allTriangles f g η} (hk : a ≫ base f g η = b ≫ base f g η)
    (hd : uncurry (a ≫ cells f g η) = uncurry (b ≫ cells f g η)) : a = b := by
  apply pullback.hom_ext (uncurry_injective hd)
  apply CartesianMonoidalCategory.hom_ext
  · simpa only [base, data, Category.assoc] using hk
  rw [Category.assoc, Category.assoc]
  apply (cylinderMappingFiberHomEquiv _ _).injective
  apply Subtype.ext
  change run (a ≫ long f g η) = run (b ≫ long f g η)
  rw [← (edges f g η a).2.2, hd, (edges f g η b).2.2]

private theorem trivial_base [Quasicategory (sHom Y X)] :
    (monomorphisms SSet.{v}).rlp (base f g η) := by
  intro A B i hi
  let : Mono i := hi
  constructor
  intro a k sq
  obtain ⟨p, q, _⟩ := edges f g η a
  obtain ⟨s, t⟩ := second_endpoints f g k
  obtain ⟨d, hd, u, w⟩ := exists_relative_triangle_from_edges i (uncurry (a ≫ cells f g η))
    (fixed B (rightFirst f g η)) (run k ≫ post g)
    (by rw [p, fixed, CartesianMonoidalCategory.whiskerLeft_fst_assoc])
    (by rw [q, sq.w, run_naturality, Category.assoc])
    (by rw [s, fixed_end]; rfl)
  obtain ⟨l, hl⟩ := exists_diagonal (fixed_start _ _) t d u w
  obtain ⟨x, hx, _, h⟩ := lift_cells f g η k l d u w hl
  refine ⟨⟨⟨x, ext f g η ?_ ?_, hx⟩⟩⟩
  · rw [Category.assoc, hx, sq.w]
  · rw [Category.assoc, uncurry_natural_left, h, hd]

private theorem fibration_boundary {Q : SSet.{v}} [Q.Quasicategory] [T.KanComplex]
    (b : T ⟶ (ihom (∂Δ[2] : SSet)).obj Q) : Fibration (pullback.snd (res Q) b) := by
  let p := (equivalenceCoreLiftEquiv _ _).symm b
  let := PointwiseIsomorphisms.reflectsIsomorphisms_mapHomotopyCategory_boundary_pre
    (X := Q) 1
  have sq : IsPullback (pullback.fst (res Q) b) (pullback.snd (res Q) b) (res Q)
      (p ≫ underlying _ _) := by
    rw [show p ≫ underlying _ _ = b from
      (equivalenceCoreLiftEquiv _ _).apply_symm_apply _]
    exact IsPullback.of_hasPullback _ _
  have top := sq.of_right' (isPullback_core_of_reflectsIsomorphisms (res Q))
  exact (modelCategoryQuillen.fibration_iff _).2
    (modelCategoryQuillen.J.rlp.of_isPullback top
      ((modelCategoryQuillen.fibration_iff _).1
        (fibration_extensionCoreRestriction (boundary 2).ι Q)))

private theorem fibration_long [Quasicategory (sHom Y X)] [Quasicategory (sHom Y Y)] :
    Fibration (long f g η) := by
  let := cylinderMappingFiber_kanComplex (V Y Y (g ≫ f)) (V Y Y (𝟙 (of Y)))
  let := cylinderMappingFiber_kanComplex (V Y X g) (V Y X g)
  have hp : Fibration (snd (K f g) (L g)) := (modelCategoryQuillen.fibration_iff _).2
    (modelCategoryQuillen.J.rlp.of_isPullback
      (IsPullback.of_isLimit_binaryFan_of_isTerminal
        (CartesianMonoidalCategory.tensorProductIsBinaryProduct (K f g) (L g)) terminalIsTerminal)
      ((modelCategoryQuillen.fibration_iff (terminal.from (K f g))).1 inferInstance))
  let : (K f g ⊗ L g).KanComplex := isFibrant_of_fibration (snd (K f g) (L g))
  have hd : Fibration (data f g η) := fibration_boundary (rims f g η)
  unfold long
  infer_instance

variable [Quasicategory (sHom Y X)] [Quasicategory (sHom Y Y)]

private theorem trivial_long (α : RightFiller f g η ε) (β : LeftFiller f g η ε) :
    (monomorphisms SSet.{v}).rlp (long f g η) := by
  let := cylinderMappingFiber_kanComplex (V Y Y (g ≫ f)) (V Y Y (𝟙 (of Y)))
  let := cylinderMappingFiber_kanComplex (V Y X g) (V Y X g)
  let := fibration_long f g η
  let : (allTriangles f g η).KanComplex := isFibrant_of_fibration (long f g η)
  obtain ⟨m, n⟩ := choices f g η ε
  obtain ⟨s, h, k, _⟩ := lift_cells f g η (𝟙 _) m.map m.triangle m.first m.second m.diagonal
  have hs := InverseLimitMatching.homotopyInverse_of_comp_right s (base f g η)
    (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ (trivial_base f g η))
    (by rw [h]; exact hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ (rlp_of_isIso _ _))
  obtain ⟨i, ⟨a⟩, ⟨b⟩⟩ := InverseLimitMatching.homotopyInverse_of_comp_left s (long f g η)
    hs (by rw [k]; exact (transpose_inverse α β m n).1)
  exact rlp_monomorphisms_of_fibration_of_homotopyInverse _ i a b

private abbrev identityPair : K f g ⟶ K f g ⊗ L g :=
  lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _ ≫ vertex (Edge.id (V Y X g)))

private abbrev prescribed := identityPair f g ≫ rims f g η

/-- The space of actual counits and right triangle fillers at η. -/
def obj : SSet.{v} := Limits.pullback (res (sHom Y X)) (prescribed f g η)

/-- Forget the right triangle. -/
def counit : obj f g η ⟶ K f g := pullback.snd _ (prescribed f g η)

/-- The entire triangle diagram in the hom from Y to X. -/
def triangle : obj f g η ⟶ (ihom Δ[2]).obj (sHom Y X) :=
  pullback.fst (res (sHom Y X)) (prescribed f g η)

omit [Quasicategory (sHom Y X)] [Quasicategory (sHom Y Y)] in
private theorem square :
    IsPullback (triangle f g η) (counit f g η) (res (sHom Y X)) (prescribed f g η) :=
  IsPullback.of_hasPullback _ _

omit [Quasicategory (sHom Y X)] [Quasicategory (sHom Y Y)] in
private theorem id_square :
    IsPullback (identityPair f g) (stdSimplex.isTerminalObj₀.from _) (snd _ _)
      (vertex (Edge.id (V Y X g))) := by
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
    (monomorphisms SSet.{v}).rlp (terminal.from (obj f g η)) := by
  have t : IsPullback (cells f g η) (data f g η) (res (sHom Y X)) (rims f g η) :=
    IsPullback.of_hasPullback _ _
  have p := (square f g η).of_right' t
  have r := p.paste_vert (id_square f g)
  have q := (monomorphisms SSet.{v}).rlp.of_isPullback r (trivial_long f g η ε α β)
  have e := stdSimplex.isTerminalObj₀.uniqueUpToIso terminalIsTerminal
  have h := (monomorphisms SSet.{v}).rlp.comp_mem _ e.hom q (rlp_of_isIso _ _)
  rwa [terminal.hom_ext ((counit f g η ≫ stdSimplex.isTerminalObj₀.from _) ≫ e.hom)
    (terminal.from (obj f g η))] at h

omit [Quasicategory (sHom Y X)] [Quasicategory (sHom Y Y)] in
private theorem prescribed_edges (k : T ⟶ K f g) :
    boundary.ι 2 ▷ T ≫ uncurry (k ≫ prescribed f g η) = fixed T (rightFirst f g η) ∧
    boundary.ι 0 ▷ T ≫ uncurry (k ≫ prescribed f g η) = run k ≫ post g ∧
    boundary.ι 1 ▷ T ≫ uncurry (k ≫ prescribed f g η) = fixed T (Edge.id (V Y X g)) := by
  obtain ⟨a, b, c⟩ := faces f g η (k ≫ identityPair f g)
  rw [Category.assoc k _ (fst _ _), identityPair, CartesianMonoidalCategory.lift_fst,
    Category.comp_id] at b
  rw [Category.assoc k _ (snd _ _), identityPair, CartesianMonoidalCategory.lift_snd,
    ← Category.assoc k _ (vertex _), run_naturality, run_vertex, fixed,
    CartesianMonoidalCategory.whiskerLeft_fst_assoc] at c
  exact ⟨a, b, c⟩

omit [Quasicategory (sHom Y X)] [Quasicategory (sHom Y Y)] in
/-- Read all three edges of an arbitrary family without choosing a presentation. -/
theorem faces_of_map (a : T ⟶ obj f g η) :
    stdSimplex.δ 2 ▷ T ≫ uncurry (a ≫ triangle f g η) = fixed T (rightFirst f g η) ∧
    stdSimplex.δ 0 ▷ T ≫ uncurry (a ≫ triangle f g η) =
      run (a ≫ counit f g η) ≫ eHomWhiskerLeft SSet Y (show Y ⟶ X from g) ∧
    stdSimplex.δ 1 ▷ T ≫ uncurry (a ≫ triangle f g η) = fixed T (Edge.id (V Y X g)) := by
  have h := prescribed_edges f g η (a ≫ counit f g η)
  rw [Category.assoc, ← (square f g η).w, ← Category.assoc, uncurry_pre_app] at h
  simp only [← Category.assoc, ← comp_whiskerRight, boundary.ι_ι] at h
  simpa only [Category.assoc] using h

omit [Quasicategory (sHom Y X)] [Quasicategory (sHom Y Y)] in
/-- Ordinary simplicial parameters keep all three sides, including the
whiskering of the varying counit cylinder. -/
theorem diagrams (k : T ⟶ K f g) (d : Δ[2] ⊗ T ⟶ sHom Y X) :
    (∃! a : T ⟶ obj f g η, a ≫ counit f g η = k ∧ uncurry (a ≫ triangle f g η) = d) ↔
      stdSimplex.δ 2 ▷ T ≫ d = fixed T (rightFirst f g η) ∧
      stdSimplex.δ 0 ▷ T ≫ d = run k ≫ eHomWhiskerLeft SSet Y (show Y ⟶ X from g) ∧
      stdSimplex.δ 1 ▷ T ≫ d = fixed T (Edge.id (V Y X g)) := by
  constructor
  · rintro ⟨a, ⟨rfl, rfl⟩, _⟩
    exact faces_of_map f g η a
  · rintro ⟨p, q, r⟩
    have h : curry d ≫ res (sHom Y X) = k ≫ prescribed f g η := by
      apply uncurry_injective
      rw [res, uncurry_pre_app, uncurry_curry]
      obtain ⟨a, b, c⟩ := prescribed_edges f g η k
      apply boundary_ext
      · rw [← Category.assoc, ← comp_whiskerRight, boundary.ι_ι, p, a]
      · rw [← Category.assoc, ← comp_whiskerRight, boundary.ι_ι, q, b]
      · rw [← Category.assoc, ← comp_whiskerRight, boundary.ι_ι, r, c]
    refine ⟨(square f g η).lift _ _ h, ⟨IsPullback.lift_snd _ _ _ _, ?_⟩, ?_⟩
    · rw [IsPullback.lift_fst, uncurry_curry]
    · rintro w ⟨a, b⟩
      apply (square f g η).hom_ext
      · apply uncurry_injective
        rw [IsPullback.lift_fst, uncurry_curry, b]
      · rw [IsPullback.lift_snd, a]

omit [Quasicategory (sHom Y X)] [Quasicategory (sHom Y Y)] in
private theorem prescribed_at :
    vertex ε ≫ prescribed f g η = functionSpaceDiagramPoint
      (rim (rightFirst f g η) (rightSecond f g ε) (Edge.id (V Y X g))) := by
  obtain ⟨p, q, r⟩ := prescribed_edges f g η (vertex ε)
  have t := atCounit f g ε
  rw [← Category.assoc, ← run_naturality, Category.comp_id] at t
  apply uncurry_injective
  have h := uncurry_functionSpaceDiagramPoint
    (rim (rightFirst f g η) (rightSecond f g ε) (Edge.id (V Y X g))) Δ[0]
  rw [stdSimplex.isTerminalObj₀.hom_ext
    (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[0]) (𝟙 _), Category.id_comp] at h
  rw [h]
  apply boundary_ext
  · erw [p, CartesianMonoidalCategory.whiskerRight_fst_assoc, rim₂]
  · erw [q, post, t, CartesianMonoidalCategory.whiskerRight_fst_assoc, rim₀]
    rfl
  · erw [r, CartesianMonoidalCategory.whiskerRight_fst_assoc, rim₁]

omit [Quasicategory (sHom Y Y)] in
/-- Specifying a counit leaves precisely the old right triangle space,
preserving its entire triangle. -/
theorem fiber :
    ∃ j : rightSpace f g η ε ⟶ obj f g η,
      j ≫ triangle f g η = rightDiagram f g η ε ≫ underlying _ _ ∧
      IsPullback j (stdSimplex.isTerminalObj₀.from _) (counit f g η) (vertex ε) := by
  have h : IsPullback (rightDiagram f g η ε ≫ underlying _ _) (stdSimplex.isTerminalObj₀.from _)
      (res (sHom Y X)) (vertex ε ≫ prescribed f g η) := by
    rw [prescribed_at]
    exact triangle_square _ _ _
  exact ⟨_, (square f g η).lift_fst _ _ _, h.of_right' (square f g η)⟩

theorem fibration_counit : Fibration (counit f g η) := by
  let := cylinderMappingFiber_kanComplex (V Y Y (g ≫ f)) (V Y Y (𝟙 (of Y)))
  exact fibration_boundary (prescribed f g η)

theorem kan : (obj f g η).KanComplex := by
  let := cylinderMappingFiber_kanComplex (V Y Y (g ≫ f)) (V Y Y (𝟙 (of Y)))
  let := fibration_counit f g η
  exact isFibrant_of_fibration (counit f g η)

variable [Quasicategory (sHom X Y)]

private theorem witnesses (h : ∃ a : Bicategory.Adjunction f g, a.unit = edgeTwoCell η) :
    ∃ e : (sHom Y Y).Edge (V Y Y (g ≫ f)) (V Y Y (𝟙 (of Y))),
      Nonempty (LeftFiller f g η e × RightFiller f g η e) := by
  obtain ⟨adj, u⟩ := h
  obtain ⟨e, he⟩ := exists_edge adj.counit
  refine ⟨e, (exists_adjunction_iff f g η e).mp ⟨adj, u, ?_⟩⟩
  apply twoCellEquiv.injective
  exact he.symm.trans (twoCellEquiv_edgeTwoCell e).symm

/-- Extend compatible (ε,α) data along any simplicial monomorphism. -/
theorem contractible (h : ∃ a : Bicategory.Adjunction f g, a.unit = edgeTwoCell η) :
    (monomorphisms SSet.{v}).rlp (terminal.from (obj f g η)) := by
  obtain ⟨e, ⟨β, α⟩⟩ := witnesses f g η h
  exact trivial_of_fillers f g η e α β

omit [Quasicategory (sHom X Y)]
  [Quasicategory (sHom Y X)] [Quasicategory (sHom Y Y)] in
private theorem edge_vertex {Q : SSet.{v}} {x y : Q _⦋0⦌} (e : Q.Edge x y) :
    SSet.yonedaEquiv (vertex e) = (cylinderMappingFiberVertexEquiv x y).symm e := by
  let a := (cylinderMappingFiberVertexEquiv x y).symm e
  have t : SSet.yonedaEquiv.symm a ≫ cylinderMappingFiberInclusion x y =
      functionSpaceDiagramPoint (SSet.yonedaEquiv.symm e.edge) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, functionSpaceDiagramPoint,
      Equiv.apply_symm_apply]
    exact arrowVertexOfEdge_eq e
  apply (Equiv.eq_symm_apply _).mp
  apply (cylinderMappingFiberHomEquiv _ _).injective
  apply Subtype.ext
  change run (vertex e) = run (SSet.yonedaEquiv.symm a)
  rw [run_vertex, run, cylinderMappingFiberHomEquiv_uncurry]
  change _ = uncurry (SSet.yonedaEquiv.symm a ≫ cylinderMappingFiberInclusion x y)
  rw [t, uncurry_point]

/-- Every family lands in the eligible counits. All vertices
lie in the same component as a counit for the specified unit. -/
theorem eligible (h : ∃ a : Bicategory.Adjunction f g, a.unit = edgeTwoCell η) :
    ∃ l : obj f g η ⟶ (eligibleCounitRepresentatives f g : SSet),
      l ≫ (eligibleCounitRepresentatives f g).ι = counit f g η := by
  obtain ⟨e, ⟨β, α⟩⟩ := witnesses f g η h
  obtain ⟨adj, _, he⟩ := (exists_adjunction_iff f g η e).mpr ⟨β, α⟩
  obtain ⟨j, _, p⟩ := fiber f g η e
  let z := SSet.yonedaEquiv.symm (rightVertexEquiv f g η e α) ≫ j
  have hz : z ≫ counit f g η = vertex e := by
    unfold z
    rw [Category.assoc, p.w, ← Category.assoc,
      stdSimplex.isTerminalObj₀.hom_ext (_ ≫ _) (𝟙 _), Category.id_comp]
  have inj := (SimplicialCategoryGenerators.bijective_mapπ₀
    (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ (contractible f g η h))).injective
  rw [eligibleCounitRepresentatives, factors_componentSubcomplex_iff]
  intro t
  refine ⟨adj, ?_⟩
  have ht : π₀.mk t = π₀.mk (SSet.yonedaEquiv z) := by
    apply inj
    change π₀.mk _ = π₀.mk _
    rw [← Equiv.apply_symm_apply SSet.yonedaEquiv t, ← SSet.yonedaEquiv_comp,
      ← SSet.yonedaEquiv_comp, terminal.hom_ext (_ ≫ _) (z ≫ _)]
  rw [← mapπ₀_mk, ht, mapπ₀_mk, ← SSet.yonedaEquiv_comp, hz, edge_vertex]
  exact he.trans (counitMappingComponentsEquiv_edgeComponent f g e).symm

end

end LeanFormalizations.InfinityCosmos.AdjunctionTriangles.CounitChoices
