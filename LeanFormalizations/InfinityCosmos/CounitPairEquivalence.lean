module

public import LeanFormalizations.InfinityCosmos.AdjunctionTriangleSpaces
public import LeanFormalizations.InfinityCosmos.TransposeTrianglePairs
import all LeanFormalizations.InfinityCosmos.TransposeTrianglePairs
import all LeanFormalizations.InfinityCosmos.CounitTriangleChoices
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

/-!
# The counit endpoint q as a map of spaces

In [A2 §3](https://github.com/higher-category-formalization/directed-type-theory/blob/f003b1d560874d6623759042babd2cec0be2ade6/okf/phase2/06-adjunction/adjunction.md#3-comparing-the-next-path)
the first triangle of q varies while the second repeats the source of ε.
To keep the first triangle arbitrary we contract the space of possible
second triangles with first edge fm and long edge ε. We use the reverse
transpose and the boundary fibration from CounitTriangleChoices.
-/


public section

open CategoryTheory SimplicialCategory Limits HomotopicalAlgebra MorphismProperty SSet
open MonoidalCategory MonoidalClosed
open CartesianMonoidalCategory (lift fst snd)
open scoped Simplicial SSet.modelCategoryQuillen

universe v u

namespace LeanFormalizations.InfinityCosmos.AdjunctionTriangles.Transpose.AtCounit

open HomotopyTwoCategory Quasicategories PrescribedTriangle Transpose

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {X Y : C}
local notation "V" => SimplicialCategory.homEquiv'
variable (f : of X ⟶ of Y) (g : of Y ⟶ of X)
  (η : (sHom X X).Edge (V X X (𝟙 (of X))) (V X X (f ≫ g)))
  (ε : (sHom Y Y).Edge (V Y Y (g ≫ f)) (V Y Y (𝟙 (of Y))))
  {T : SSet.{v}}

private abbrev post := eHomWhiskerLeft SSet Y (show X ⟶ Y from f)

private theorem endpoints (k : T ⟶ L g) :
    leftCylinderEndpoint 0 T ≫ run k ≫ post f = SSet.const (V Y Y (g ≫ f)) ∧
    leftCylinderEndpoint 1 T ≫ run k ≫ post f = SSet.const (V Y Y (g ≫ f)) := by
  have h := (cylinderMappingFiberHomEquiv _ _ k).property
  constructor
  · rw [← Category.assoc, run, h.1, SSet.const_comp, post_vertex]
  · rw [← Category.assoc, run, h.2, SSet.const_comp, post_vertex]

private theorem exists_boundary (k : T ⟶ L g) (l : T ⟶ K f g) :
    ∃ b : (∂Δ[2] : SSet) ⊗ T ⟶ sHom Y Y,
      boundary.ι 2 ▷ T ≫ b = run k ≫ post f ∧
      boundary.ι 0 ▷ T ≫ b = fixed T ε ∧ boundary.ι 1 ▷ T ≫ b = run l := by
  obtain ⟨p, q⟩ := endpoints f g k
  have h := (cylinderMappingFiberHomEquiv _ _ l).property
  let a := familyEdge p q
  let b := familyEdge (fixed_start T ε) (fixed_end _ _)
  let c := familyEdge h.1 h.2
  obtain ⟨r, hr⟩ := transpose_surjective (rim a b c)
  refine ⟨r, ?_, ?_, ?_⟩ <;> apply transpose_injective <;> rw [← transpose_pre, hr]
  · rw [rim₂ a b c]
    exact Equiv.symm_apply_apply SSet.yonedaEquiv _
  · rw [rim₀ a b c]
    exact Equiv.symm_apply_apply SSet.yonedaEquiv _
  · rw [rim₁ a b c]
    exact Equiv.symm_apply_apply SSet.yonedaEquiv _

private def rims : L g ⊗ K f g ⟶ (ihom (∂Δ[2] : SSet)).obj (sHom Y Y) :=
  curry (exists_boundary f g ε (fst _ _) (snd _ _)).choose

private theorem faces (h : T ⟶ L g ⊗ K f g) :
    boundary.ι 2 ▷ T ≫ uncurry (h ≫ rims f g ε) = run (h ≫ fst _ _) ≫ post f ∧
    boundary.ι 0 ▷ T ≫ uncurry (h ≫ rims f g ε) = fixed T ε ∧
    boundary.ι 1 ▷ T ≫ uncurry (h ≫ rims f g ε) = run (h ≫ snd _ _) := by
  obtain ⟨a, b, c⟩ := (exists_boundary f g ε (fst _ _) (snd _ _)).choose_spec
  rw [rims, uncurry_natural_left, uncurry_curry, ← whisker_exchange_assoc,
    ← whisker_exchange_assoc, ← whisker_exchange_assoc, a, b, c, run_naturality,
    run_naturality]
  refine ⟨(Category.assoc _ _ _).symm, ?_, rfl⟩
  rw [fixed, CartesianMonoidalCategory.whiskerLeft_fst_assoc]

private abbrev res (Q : SSet.{v}) := (pre (boundary 2).ι).app Q

private abbrev allTriangles : SSet.{v} := Limits.pullback (res (sHom Y Y)) (rims f g ε)
private abbrev data := pullback.snd (res (sHom Y Y)) (rims f g ε)
private abbrev cells := pullback.fst (res (sHom Y Y)) (rims f g ε)
private abbrev base := data f g ε ≫ fst _ _
private abbrev long := data f g ε ≫ snd _ _

private theorem edges (a : T ⟶ allTriangles f g ε) :
    stdSimplex.δ 2 ▷ T ≫ uncurry (a ≫ cells f g ε) = run (a ≫ base f g ε) ≫ post f ∧
    stdSimplex.δ 0 ▷ T ≫ uncurry (a ≫ cells f g ε) = fixed T ε ∧
    stdSimplex.δ 1 ▷ T ≫ uncurry (a ≫ cells f g ε) = run (a ≫ long f g ε) := by
  have h := faces f g ε (a ≫ data f g ε)
  rw [Category.assoc a, data, ← pullback.condition, ← Category.assoc a, uncurry_pre_app] at h
  simp only [← Category.assoc, ← comp_whiskerRight, boundary.ι_ι] at h
  simpa only [base, long, data, cells, Category.assoc] using h

private theorem lift_cells (k : T ⟶ L g) (l : T ⟶ K f g) (d : Δ[2] ⊗ T ⟶ sHom Y Y)
    (h₂ : stdSimplex.δ 2 ▷ T ≫ d = run k ≫ post f)
    (h₀ : stdSimplex.δ 0 ▷ T ≫ d = fixed T ε)
    (h₁ : stdSimplex.δ 1 ▷ T ≫ d = run l) :
    ∃ w : T ⟶ allTriangles f g ε, w ≫ base f g ε = k ∧ w ≫ long f g ε = l ∧
      uncurry (w ≫ cells f g ε) = d := by
  have h : curry d ≫ res (sHom Y Y) = lift k l ≫ rims f g ε := by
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

private theorem trivial_base [Quasicategory (sHom Y Y)] :
    (monomorphisms SSet.{v}).rlp (base f g ε) := by
  intro A B i hi
  let : Mono i := hi
  constructor
  intro a k sq
  obtain ⟨p, q, _⟩ := edges f g ε a
  obtain ⟨s, t⟩ := endpoints f g k
  obtain ⟨d, hd, u, w⟩ := exists_relative_triangle_from_edges i (uncurry (a ≫ cells f g ε))
    (run k ≫ post f) (fixed B ε)
    (by rw [p, sq.w, run_naturality, Category.assoc])
    (by rw [q, fixed, CartesianMonoidalCategory.whiskerLeft_fst_assoc])
    (by rw [t, fixed_start])
  obtain ⟨l, hl⟩ := exists_diagonal s (fixed_end _ _) d u w
  obtain ⟨x, hx, _, h⟩ := lift_cells f g ε k l d u w hl
  refine ⟨⟨⟨x, ext f g ε ?_ ?_, hx⟩⟩⟩
  · rw [Category.assoc, hx, sq.w]
  · rw [Category.assoc, uncurry_natural_left, h, hd]

private theorem fibration_long [Quasicategory (sHom Y X)] [Quasicategory (sHom Y Y)] :
    Fibration (long f g ε) := by
  let := cylinderMappingFiber_kanComplex (V Y Y (g ≫ f)) (V Y Y (𝟙 (of Y)))
  let := cylinderMappingFiber_kanComplex (V Y X g) (V Y X g)
  have hp : Fibration (snd (L g) (K f g)) := (modelCategoryQuillen.fibration_iff _).2
    (modelCategoryQuillen.J.rlp.of_isPullback
      (IsPullback.of_isLimit_binaryFan_of_isTerminal
        (CartesianMonoidalCategory.tensorProductIsBinaryProduct (L g) (K f g)) terminalIsTerminal)
      ((modelCategoryQuillen.fibration_iff (terminal.from (L g))).1 inferInstance))
  let : (L g ⊗ K f g).KanComplex := isFibrant_of_fibration (snd (L g) (K f g))
  have hd : Fibration (data f g ε) := CounitChoices.fibration_boundary (rims f g ε)
  unfold long
  infer_instance

variable [Quasicategory (sHom Y X)] [Quasicategory (sHom Y Y)]

private theorem trivial_long (α : RightFiller f g η ε) (β : LeftFiller f g η ε) :
    (monomorphisms SSet.{v}).rlp (long f g ε) := by
  let := cylinderMappingFiber_kanComplex (V Y Y (g ≫ f)) (V Y Y (𝟙 (of Y)))
  let := cylinderMappingFiber_kanComplex (V Y X g) (V Y X g)
  let := fibration_long f g ε
  let : (allTriangles f g ε).KanComplex := isFibrant_of_fibration (long f g ε)
  obtain ⟨m, n⟩ := choices f g η ε
  obtain ⟨s, h, k, _⟩ := lift_cells f g ε (𝟙 _) n.map n.triangle n.first n.second n.diagonal
  have hs := InverseLimitMatching.homotopyInverse_of_comp_right s (base f g ε)
    (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ (trivial_base f g ε))
    (by rw [h]; exact hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ (rlp_of_isIso _ _))
  obtain ⟨i, ⟨a⟩, ⟨b⟩⟩ := InverseLimitMatching.homotopyInverse_of_comp_left s (long f g ε)
    hs (by rw [k]; exact (transpose_inverse α β m n).2)
  exact rlp_monomorphisms_of_fibration_of_homotopyInverse _ i a b

local notation "I" => Edge.id (V Y X g)
local notation "Q" => sHom Y Y
local notation "E" => rightFirst f g η
local notation "D" => rightSecond f g ε
local notation "π" => diagonal E D
local notation "P" => Pairs.pairs f g η ε ε
local notation "p" => Pairs.gamma f g η ε ε
local notation "q" => Pairs.delta f g η ε ε

private abbrev fixedPair : L g ⟶ L g ⊗ K f g :=
  lift (𝟙 _) (stdSimplex.isTerminalObj₀.from _ ≫ vertex ε)

private abbrev prescribed := fixedPair f g ε ≫ rims f g ε

/-- Pairs (m,δ) with sides fm, ε, ε. The arrow m is a loop at g. -/
def seconds := Limits.pullback (res (Q)) (prescribed f g ε)
def firstEdge : seconds f g ε ⟶ L g := pullback.snd (res (Q)) (prescribed f g ε)
def diagram : seconds f g ε ⟶ (ihom Δ[2]).obj (Q) := pullback.fst (res (Q)) (prescribed f g ε)

local notation "S" => seconds f g ε
local notation "l" => firstEdge f g ε
local notation "δ₀" => diagram f g ε

omit [Quasicategory (sHom Y X)] [Quasicategory (sHom Y Y)] in
private theorem square : IsPullback δ₀ l (res (Q)) (prescribed f g ε) :=
  IsPullback.of_hasPullback (res (Q)) (prescribed f g ε)

omit [Quasicategory (sHom Y X)] [Quasicategory (sHom Y Y)] in
private theorem id_square :
    IsPullback (fixedPair f g ε) (stdSimplex.isTerminalObj₀.from _) (snd _ _)
      (vertex ε) := by
  refine IsPullback.mk' (CartesianMonoidalCategory.lift_snd _ _) ?_ ?_
  · intro T a b h _
    simpa only [fixedPair, Category.assoc, CartesianMonoidalCategory.lift_fst,
      Category.comp_id] using congrArg (· ≫ fst _ _) h
  · intro T a b h
    refine ⟨a ≫ fst _ _, ?_, stdSimplex.isTerminalObj₀.hom_ext _ _⟩
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, fixedPair, CartesianMonoidalCategory.lift_fst, Category.comp_id]
    · rw [Category.assoc, fixedPair, CartesianMonoidalCategory.lift_snd, ← Category.assoc,
        stdSimplex.isTerminalObj₀.hom_ext ((a ≫ fst _ _) ≫ stdSimplex.isTerminalObj₀.from _) b, h]

theorem contractible (α : RightFiller f g η ε) (β : LeftFiller f g η ε) :
    (monomorphisms SSet.{v}).rlp (terminal.from (seconds f g ε)) := by
  have t : IsPullback (cells f g ε) (data f g ε) (res (sHom Y Y)) (rims f g ε) :=
    IsPullback.of_hasPullback _ _
  have hp := (square f g ε).of_right' t
  have r := hp.paste_vert (id_square f g ε)
  have hq := (monomorphisms SSet.{v}).rlp.of_isPullback r (trivial_long f g η ε α β)
  have e := stdSimplex.isTerminalObj₀.uniqueUpToIso terminalIsTerminal
  have h := (monomorphisms SSet.{v}).rlp.comp_mem _ e.hom hq (rlp_of_isIso _ _)
  rwa [terminal.hom_ext ((firstEdge f g ε ≫ stdSimplex.isTerminalObj₀.from _) ≫ e.hom)
    (terminal.from (seconds f g ε))] at h

omit [Quasicategory (sHom Y X)] [Quasicategory (sHom Y Y)] in
private theorem prescribed_edges (k : T ⟶ L g) :
    boundary.ι 2 ▷ T ≫ uncurry (k ≫ prescribed f g ε) = run k ≫ post f ∧
    boundary.ι 0 ▷ T ≫ uncurry (k ≫ prescribed f g ε) = fixed T ε ∧
    boundary.ι 1 ▷ T ≫ uncurry (k ≫ prescribed f g ε) = fixed T ε := by
  obtain ⟨a, b, c⟩ := faces f g ε (k ≫ fixedPair f g ε)
  rw [Category.assoc k _ (fst _ _), fixedPair, CartesianMonoidalCategory.lift_fst,
    Category.comp_id] at a
  rw [Category.assoc k _ (snd _ _), fixedPair, CartesianMonoidalCategory.lift_snd,
    ← Category.assoc k _ (vertex _), run_naturality, run_vertex, fixed,
    CartesianMonoidalCategory.whiskerLeft_fst_assoc] at c
  exact ⟨a, b, c⟩

private theorem pair_square :
    ∃ z : P ⟶ S, z ≫ δ₀ = q ∧ IsPullback p z π l := by
  have hr : π ≫ prescribed f g ε = Pairs.rims f g η ε ε ≫ underlying _ _ := by
    apply uncurry_injective
    obtain ⟨a, b, c⟩ := prescribed_edges f g ε π
    obtain ⟨x, y, z⟩ := Pairs.rims_faces f g η ε ε (𝟙 _)
    rw [Category.id_comp, Category.id_comp] at x
    rw [Category.id_comp] at y z
    apply boundary_ext
    · exact a.trans x.symm
    · exact b.trans y.symm
    · exact c.trans z.symm
  have h : IsPullback q p (res (Q)) (π ≫ prescribed f g ε) := by
    rw [hr]
    exact Pairs.square f g η ε ε
  have h' := h.of_right' (square f g ε)
  exact ⟨_, IsPullback.lift_fst .., h'.flip⟩

local notation "d₀" => SSet.yonedaEquiv.symm (Edge.CompStruct.simplex (Edge.CompStruct.idComp ε))

omit [Quasicategory (sHom Y X)] [Quasicategory (sHom Y Y)] in
private theorem endpoint :
    ∃ c : Δ[0] ⟶ S, c ≫ l = vertex I ∧ uncurry (c ≫ δ₀) = fst _ _ ≫ d₀ := by
  have h : curry (fst _ Δ[0] ≫ d₀) ≫ res (Q) = vertex I ≫ prescribed f g ε := by
    apply uncurry_injective
    rw [res, uncurry_pre_app, uncurry_curry]
    obtain ⟨a, b, c⟩ := prescribed_edges f g ε (vertex I)
    let t := Edge.CompStruct.idComp ε
    apply boundary_ext <;> rw [← Category.assoc, ← comp_whiskerRight, boundary.ι_ι]
    · rw [a, fixed_side t.d₂]
      have e := atIdentity f g
      rw [← Category.assoc, ← run_naturality, Category.comp_id] at e
      exact e.symm
    · rw [b, fixed_side t.d₀]
    · rw [c, fixed_side t.d₁]
  refine ⟨(square f g ε).lift _ _ h, IsPullback.lift_snd .., ?_⟩
  rw [IsPullback.lift_fst, uncurry_curry]

local notation "c₀" => Classical.choose (endpoint f g ε)
local notation "R" => rightSpace f g η ε
local notation "j" => Classical.choose (diagonal_square E D I)
local notation "z" => Classical.choose (pair_square f g η ε)
local notation "t" => stdSimplex.isTerminalObj₀.from R

/-- At q the loop m is the identity. The first triangle is the input α,
and the second is the source degeneracy of ε. -/
def toPairs : R ⟶ P :=
  (pair_square f g η ε).choose_spec.2.lift j (t ≫ c₀) (by
    rw [Category.assoc t c₀ l, (endpoint f g ε).choose_spec.1, ← edgePoint_eq]
    exact (diagonal_square E D I).choose_spec.2.w)

local notation "N" => toPairs f g η ε

private theorem first : N ≫ p = j := by
  unfold toPairs
  exact IsPullback.lift_fst ..

private theorem next : N ≫ z = t ≫ c₀ := by
  unfold toPairs
  exact IsPullback.lift_snd ..

/-- The two ordinary triangle diagrams over any simplicial parameter. -/
theorem diagrams (a : T ⟶ R) :
    uncurry ((a ≫ N) ≫ p ≫ triangles E D) =
      uncurry (a ≫ rightDiagram f g η ε ≫ underlying Δ[2] (sHom Y X)) ∧
    uncurry ((a ≫ N) ≫ q) = fst _ _ ≫ d₀ := by
  constructor
  · have hj : j ≫ triangles E D = rightDiagram f g η ε ≫ underlying Δ[2] (sHom Y X) :=
      (diagonal_square E D I).choose_spec.1
    rw [Category.assoc a, ← Category.assoc N, first]
    exact congrArg uncurry (congrArg (a ≫ ·) hj)
  · rw [← (pair_square f g η ε).choose_spec.1, Category.assoc a, ← Category.assoc N,
      next, Category.assoc t, uncurry_natural_left, uncurry_natural_left,
      (endpoint f g ε).choose_spec.2, CartesianMonoidalCategory.whiskerLeft_fst_assoc,
      CartesianMonoidalCategory.whiskerLeft_fst_assoc]

private theorem fiber_square : IsPullback t N c₀ z := by
  have h : IsPullback (N ≫ p) t π (c₀ ≫ l) := by
    rw [first, (endpoint f g ε).choose_spec.1, ← edgePoint_eq]
    exact (diagonal_square E D I).choose_spec.2
  exact (h.of_right (next f g η ε) (pair_square f g η ε).choose_spec.2).flip

/-- An adjunction on the prescribed edges suffices. The input to the
map may vary independently of the two triangles witnessing this. -/
theorem equivalence (α : RightFiller f g η ε) (β : LeftFiller f g η ε) :
    HasSimplicialHomotopyInverse N := by
  let : (Δ[0] : SSet.{v}).KanComplex := kanComplex_standardPoint
  let := Pairs.kan_pairs f g η ε ε
  let := kanComplex_rightSpace f g η ε
  let := fibration_diagonal E D
  let : Fibration z := (modelCategoryQuillen.fibration_iff _).2
    (modelCategoryQuillen.J.rlp.of_isPullback (pair_square f g η ε).choose_spec.2
      ((modelCategoryQuillen.fibration_iff _).1 (fibration_diagonal E D)))
  have h := contractible f g η ε α β
  let : Fibration (terminal.from S) := (modelCategoryQuillen.fibration_iff _).2
    (antitone_rlp modelCategoryQuillen.J_le_monomorphisms _ h)
  let : KanComplex (⊤_ SSet.{v}) := (isFibrant_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 inferInstance
  let : KanComplex S := isFibrant_of_fibration (terminal.from S)
  have hc : HasSimplicialHomotopyInverse c₀ := by
    apply InverseLimitMatching.homotopyInverse_of_comp_right c₀ (terminal.from S)
      (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ h)
    rw [terminal.hom_ext (c₀ ≫ _) (stdSimplex.isTerminalObj₀.uniqueUpToIso terminalIsTerminal).hom]
    exact hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ (rlp_of_isIso _ _)
  let e := (fiber_square f g η ε).isoPullback
  let : (Limits.pullback c₀ z).KanComplex := isFibrant_of_fibration e.inv
  exact hasSimplicialHomotopyInverse_of_iso_square (pullback.snd c₀ z) N e.inv (𝟙 P)
    ((Category.comp_id _).trans (fiber_square f g η ε).isoPullback_inv_snd.symm)
    (hasSimplicialHomotopyInverse_pullback_snd_of_fibration c₀ z hc)

end

end LeanFormalizations.InfinityCosmos.AdjunctionTriangles.Transpose.AtCounit
