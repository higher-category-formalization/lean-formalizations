module

public import LeanFormalizations.InfinityCosmos.PrescribedTrianglePaths
import all LeanFormalizations.InfinityCosmos.PrescribedTransposeHomotopy
import all LeanFormalizations.InfinityCosmos.TransposeHigherPaths
import all LeanFormalizations.InfinityCosmos.PrescribedTrianglePaths
import all LeanFormalizations.InfinityCosmos.AdjunctionTransposePaths
import all LeanFormalizations.InfinityCosmos.AdjunctionTransposeHomotopy
import all LeanFormalizations.Quasicategories.InverseKanHomotopyInvariance
import LeanFormalizations.Quasicategories.CylinderMappingFiberKan
import LeanFormalizations.Quasicategories.EquivalenceCoreUniversalProperty
import LeanFormalizations.Quasicategories.FunctionSpaceRestrictionIsomorphisms

/-!
# Pairs of transpose triangles

In [A2 §3](https://github.com/higher-category-formalization/directed-type-theory/blob/f003b1d560874d6623759042babd2cec0be2ade6/okf/phase2/06-adjunction/adjunction.md#3-comparing-the-next-path)
fix the objects at a = u, b = 1 and fix the actual arrow k. The
diagonal of γ is free. Its image under f gives the first side of δ.
The last side of δ is k, even when k is different from ε.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty SSet SimplicialCategory
open MonoidalCategory MonoidalClosed
open CartesianMonoidalCategory (fst snd)
open scoped Simplicial SSet.modelCategoryQuillen

universe v u

namespace LeanFormalizations.InfinityCosmos.AdjunctionTriangles.Transpose.Pairs

open HomotopyTwoCategory Quasicategories PrescribedTriangle

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {X Y : C}

local notation "V" => SimplicialCategory.homEquiv'

variable (f : of X ⟶ of Y) (g : of Y ⟶ of X)
  (η : (sHom X X).Edge (V X X (𝟙 (of X))) (V X X (f ≫ g)))
  (ε k : (sHom Y Y).Edge (V Y Y (g ≫ f)) (V Y Y (𝟙 (of Y))))
  {T : SSet.{v}}

local notation "Q" => sHom Y Y
local notation "W" => eHomWhiskerLeft SSet Y (f : X ⟶ Y)
local notation "E" => rightFirst f g η
local notation "D" => rightSecond f g k
local notation "G" => total E D
local notation "π" => diagonal E D
local notation "R" => extensionCoreRestriction (Subcomplex.ι (boundary 2)) Q

/-- The prescribed three edges of δ, including the actual image of m. -/
def Boundary (x : T ⟶ G) (b : Δ[2] ⊗ T ⟶ Q) : Prop :=
  stdSimplex.δ 2 ▷ T ≫ b = run (x ≫ π) ≫ W ∧
  stdSimplex.δ 0 ▷ T ≫ b = fixed T ε ∧
  stdSimplex.δ 1 ▷ T ≫ b = fixed T k

private theorem boundary_exists :
    ∃ b : (∂Δ[2] : SSet) ⊗ G ⟶ Q,
      boundary.ι 2 ▷ G ≫ b = run π ≫ W ∧
      boundary.ι 0 ▷ G ≫ b = fixed G ε ∧
      boundary.ι 1 ▷ G ≫ b = fixed G k := by
  have h := (cylinderMappingFiberHomEquiv _ _ π).property
  have h₀ : leftCylinderEndpoint 0 G ≫ run π ≫ W = SSet.const (V Y Y (g ≫ f)) := by
    rw [← Category.assoc, run, h.1, SSet.const_comp, post_vertex]
  have h₁ : leftCylinderEndpoint 1 G ≫ run π ≫ W = SSet.const (V Y Y (g ≫ f)) := by
    rw [← Category.assoc, run, h.2, SSet.const_comp, post_vertex]
  let a := familyEdge h₀ h₁
  let d := familyEdge (fixed_start G ε) (fixed_end G ε)
  let c := familyEdge (fixed_start G k) (fixed_end G k)
  obtain ⟨b, hb⟩ := transpose_surjective (rim a d c)
  refine ⟨b, ?_, ?_, ?_⟩ <;> apply PrescribedTriangle.transpose_injective
  · rw [← transpose_pre, hb, rim₂]
    exact Equiv.symm_apply_apply SSet.yonedaEquiv _
  · rw [← transpose_pre, hb, rim₀]
    exact Equiv.symm_apply_apply SSet.yonedaEquiv _
  · rw [← transpose_pre, hb, rim₁]
    exact Equiv.symm_apply_apply SSet.yonedaEquiv _

variable [Quasicategory (sHom Y X)]

def rims : G ⟶ extensionCore (∂Δ[2] : SSet) Q := by
  let := kan_total E D
  exact (equivalenceCoreLiftEquiv _ _).symm (curry (boundary_exists f g η ε k).choose)

local notation "r" => rims f g η ε k

/-- P at a fixed k. -/
abbrev pairs := Limits.pullback R r

abbrev gamma := pullback.snd R r
abbrev delta := pullback.fst R r ≫ underlying Δ[2] Q

local notation "P" => pairs f g η ε k
local notation "p" => gamma f g η ε k
local notation "q" => delta f g η ε k

theorem rims_faces (x : T ⟶ G) :
    boundary.ι 2 ▷ T ≫ uncurry (x ≫ r ≫ underlying _ _) = run (x ≫ π) ≫ W ∧
    boundary.ι 0 ▷ T ≫ uncurry (x ≫ r ≫ underlying _ _) = fixed T ε ∧
    boundary.ι 1 ▷ T ≫ uncurry (x ≫ r ≫ underlying _ _) = fixed T k := by
  let := kan_total E D
  have h : r ≫ underlying _ _ = curry (boundary_exists f g η ε k).choose :=
    (equivalenceCoreLiftEquiv _ _).apply_symm_apply _
  obtain ⟨a, d, c⟩ := (boundary_exists f g η ε k).choose_spec
  rw [h, uncurry_natural_left, uncurry_curry, ← whisker_exchange_assoc,
    ← whisker_exchange_assoc, ← whisker_exchange_assoc, a, d, c, run_naturality]
  simp only [fixed, Category.assoc, CartesianMonoidalCategory.whiskerLeft_fst_assoc, and_self]

variable [Quasicategory (sHom Y Y)]

theorem fibration_gamma : Fibration p := by
  let := fibration_extensionCoreRestriction (boundary 2).ι Q
  exact kanFibration_pullback_snd R r

theorem kan_pairs : KanComplex P := by
  let := fibration_gamma f g η ε k
  let := kan_total E D
  exact isFibrant_of_fibration p

theorem square :
    IsPullback q p ((pre (boundary 2).ι).app Q) (r ≫ underlying _ _) := by
  let := PointwiseIsomorphisms.reflectsIsomorphisms_mapHomotopyCategory_boundary_pre (X := Q) 1
  exact (IsPullback.of_hasPullback R r).paste_horiz
    (isPullback_core_of_reflectsIsomorphisms ((pre (boundary 2).ι).app Q))

omit [Quasicategory (sHom Y Y)] in
theorem boundary_iff (x : T ⟶ G) (b : Δ[2] ⊗ T ⟶ Q) :
    Boundary f g η ε k x b ↔
      curry b ≫ (pre (boundary 2).ι).app Q = x ≫ r ≫ underlying _ _ := by
  obtain ⟨a, d, c⟩ := rims_faces f g η ε k x
  constructor
  · rintro ⟨u, v, w⟩
    apply uncurry_injective
    rw [uncurry_pre_app, uncurry_curry]
    apply boundary_ext <;> rw [← Category.assoc, ← comp_whiskerRight, boundary.ι_ι]
    · rw [u, a]
    · rw [v, d]
    · rw [w, c]
  · intro h
    rw [← h, uncurry_pre_app, uncurry_curry] at a d c
    simp only [← Category.assoc, ← comp_whiskerRight, boundary.ι_ι] at a d c
    exact ⟨by simpa only [Category.assoc] using a, d, c⟩

/-- The first coordinate classifies γ by its short edges, the second
is an ordinary triangle δ with the stated sides. -/
@[expose] def diagramEquiv (T : SSet.{v}) :
    (T ⟶ P) ≃ {z : (T ⟶ G) × (Δ[2] ⊗ T ⟶ Q) // Boundary f g η ε k z.1 z.2} where
  toFun a := ⟨(a ≫ p, uncurry (a ≫ q)), (boundary_iff f g η ε k (a ≫ p) (uncurry (a ≫ q))).mpr (by
    rw [curry_uncurry, Category.assoc, (square f g η ε k).w]
    exact (Category.assoc _ _ _).symm)⟩
  invFun z := (square f g η ε k).lift _ _ ((boundary_iff f g η ε k _ _).mp z.property)
  left_inv a := by
    apply (square f g η ε k).hom_ext <;> simp only [IsPullback.lift_fst,
      IsPullback.lift_snd, curry_uncurry]
  right_inv z := by
    apply Subtype.ext
    simp only [IsPullback.lift_fst, IsPullback.lift_snd, uncurry_curry]

theorem diagramEquiv_val (a : T ⟶ P) :
    (diagramEquiv f g η ε k T a).val = (a ≫ p, uncurry (a ≫ q)) := rfl

/-- A pair of ordinary diagrams. The two long edges have different
roles. The first feeds the next triangle, the second is fixed at k. -/
abbrev Diagrams (T : SSet.{v}) :=
  {z : (Δ[2] ⊗ T ⟶ sHom Y X) × (Δ[2] ⊗ T ⟶ Q) //
    stdSimplex.δ 2 ▷ T ≫ z.1 = fixed T E ∧
    stdSimplex.δ 0 ▷ T ≫ z.1 = fixed T D ∧
    stdSimplex.δ 2 ▷ T ≫ z.2 = (stdSimplex.δ 1 ▷ T ≫ z.1) ≫ W ∧
    stdSimplex.δ 0 ▷ T ≫ z.2 = fixed T ε ∧
    stdSimplex.δ 1 ▷ T ≫ z.2 = fixed T k}

private def ordinary (z : T ⟶ P) : Diagrams f g η ε k T := by
  obtain ⟨a, b, c⟩ := triangle_edges E D (z ≫ p)
  have h := (diagramEquiv f g η ε k T z).property
  rw [diagramEquiv_val] at h
  refine ⟨(uncurry ((z ≫ p) ≫ triangles E D), uncurry (z ≫ q)), a, b, ?_, h.2⟩
  exact h.1.trans (congrArg (· ≫ W) c.symm)

private theorem ordinary_bijective (T : SSet.{v}) :
    Function.Bijective (ordinary f g η ε k (T := T)) := by
  constructor
  · intro z z' h
    obtain ⟨a, b⟩ := Prod.mk.inj (congrArg Subtype.val h)
    apply (diagramEquiv f g η ε k T).injective
    apply Subtype.ext
    rw [diagramEquiv_val, diagramEquiv_val]
    exact Prod.ext (triangles_injective E D (uncurry_injective a)) b
  · rintro ⟨⟨A, B⟩, a, b, c, h⟩
    obtain ⟨x, hx⟩ := lift_triangle E D A a b
    have hb : Boundary f g η ε k x B := by
      refine ⟨c.trans ?_, h⟩
      rw [← hx, (triangle_edges E D x).2.2]
    obtain ⟨z, hz⟩ := (diagramEquiv f g η ε k T).surjective ⟨(x, B), hb⟩
    have eq := congrArg Subtype.val hz
    rw [diagramEquiv_val] at eq
    obtain ⟨u, v⟩ := Prod.mk.inj eq
    refine ⟨z, Subtype.ext (Prod.ext ?_ v)⟩
    change uncurry ((z ≫ p) ≫ triangles E D) = A
    rwa [u]

def families (T : SSet.{v}) : (T ⟶ P) ≃ Diagrams f g η ε k T :=
  Equiv.ofBijective _ (ordinary_bijective f g η ε k T)

theorem families_val (z : T ⟶ P) :
    (families f g η ε k T z).val =
      (uncurry (z ≫ p ≫ triangles E D), uncurry (z ≫ q)) := by
  rw [← Category.assoc]
  rfl

variable (m : (sHom Y X).Edge (V Y X g) (V Y X g))
  (s : Edge.CompStruct (rightFirst f g η) (rightSecond f g k) m)

local notation "fm" => horizontal m (Edge.id (V X Y f))
local notation "j" => ContractibleLegPaths.pt (center E D m s)
local notation "B" => PrescribedTriangle.space fm ε k

omit [Quasicategory (sHom Y X)] [Quasicategory (sHom Y Y)] in
private theorem fm_eq : fixed Δ[0] m ≫ W = fixed Δ[0] fm := by
  rw [fixed, fixed, Category.assoc, SSet.yonedaEquiv_symm_comp]
  have h := NatTrans.naturality_apply (eHomEquiv SSet.{v} (show X ⟶ Y from f))
    (SimplexCategory.σ (0 : Fin 1)).op PUnit.unit
  exact congrArg (fun t ↦ fst _ _ ≫ SSet.yonedaEquiv.symm t)
    ((horizontal_edge m (Edge.id (V X Y f))).trans
      (congrArg (fun y ↦ (sHomComp Y X Y).app _ (m.edge, y)) h.symm)).symm

omit [Quasicategory (sHom Y Y)] in
theorem center_map : j ≫ π = vertex m := by
  rw [ContractibleLegPaths.pt, ← SSet.yonedaEquiv_symm_zero,
    SSet.yonedaEquiv_symm_comp, center_diagonal E D m s, edgePoint, Equiv.symm_apply_apply]

omit [Quasicategory (sHom Y Y)] in
theorem center_rim : j ≫ r = point _ _ (rim fm ε k) := by
  apply (cancel_mono (underlying _ _)).mp
  rw [Category.assoc, underlying, point_ι]
  apply uncurry_injective
  have h := uncurry_functionSpaceDiagramPoint (rim fm ε k) Δ[0]
  rw [stdSimplex.isTerminalObj₀.hom_ext
    (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[0]) (𝟙 _), Category.id_comp] at h
  rw [show SSet.yonedaEquiv.symm (functionSpaceVertexEquiv _ _ (rim fm ε k)) =
    functionSpaceDiagramPoint (rim fm ε k) from rfl, h]
  obtain ⟨a, d, c⟩ := rims_faces f g η ε k j
  apply boundary_ext
  · rw [a, center_map, run_vertex, fm_eq, CartesianMonoidalCategory.whiskerRight_fst_assoc, rim₂]
  · rw [d, CartesianMonoidalCategory.whiskerRight_fst_assoc, rim₀]
  · rw [c, CartesianMonoidalCategory.whiskerRight_fst_assoc, rim₁]

/-- Insert a specified γ and leave every simplex of δ intact. -/
def inclusion : B ⟶ P :=
  pullback.map R (point _ _ (rim fm ε k)) R r (𝟙 _) j (𝟙 _)
    (by rw [Category.id_comp, Category.comp_id])
    (by rw [center_rim, Category.comp_id])

local notation "I" => inclusion f g η ε k m s

omit [Quasicategory (sHom Y Y)] in
theorem inclusion_gamma :
    I ≫ p = stdSimplex.isTerminalObj₀.from B ≫ j := by
  unfold inclusion gamma pullback.map
  refine (pullback.lift_snd ..).trans ?_
  exact congrArg (· ≫ j) (stdSimplex.isTerminalObj₀.hom_ext _ _)

omit [Quasicategory (sHom Y Y)] in
theorem inclusion_delta :
    I ≫ q = PrescribedTriangle.forget fm ε k ≫ underlying Δ[2] Q := by
  unfold inclusion delta pullback.map
  refine (pullback.lift_fst_assoc ..).trans ?_
  exact congrArg (· ≫ underlying Δ[2] Q) (Category.comp_id _)

private theorem id_inverse (Z : SSet.{v}) : HasSimplicialHomotopyInverse (𝟙 Z) :=
  hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ (MorphismProperty.rlp_of_isIso _ _)

omit [Quasicategory (sHom Y Y)] in
private theorem center_inverse : HasSimplicialHomotopyInverse j := by
  let : (Δ[0] : SSet.{v}).KanComplex := kanComplex_standardPoint
  let := kan_total E D
  let t := stdSimplex.isTerminalObj₀.from G
  have ht : (monomorphisms SSet.{v}).rlp t := by
    intro A B' i hi
    constructor
    intro a b sq
    have h := trivial_total E D i hi
    have c : CommSq a i (terminal.from G) (terminal.from B') := ⟨terminal.hom_ext _ _⟩
    exact ⟨⟨⟨c.lift, c.fac_left, stdSimplex.isTerminalObj₀.hom_ext _ _⟩⟩⟩
  apply InverseLimitMatching.homotopyInverse_of_comp_right j t
    (hasSimplicialHomotopyInverse_of_rlp_monomorphisms t ht)
  rw [stdSimplex.isTerminalObj₀.hom_ext (j ≫ t) (𝟙 _)]
  exact id_inverse _

theorem inclusion_equivalence : HasSimplicialHomotopyInverse I := by
  let : (Δ[0] : SSet.{v}).KanComplex := kanComplex_standardPoint
  let := kan_total E D
  let : (extensionCore (∂Δ[2] : SSet) Q).KanComplex := kanComplex_equivalenceCore _
  let : (extensionCore Δ[2] Q).KanComplex := kanComplex_equivalenceCore _
  let : Fibration R := fibration_extensionCoreRestriction _ _
  exact hasSimplicialHomotopyInverse_pullbackMap_of_kanCospans
    («p» := R) (t := point _ _ (rim fm ε k)) (p' := R) (t' := r)
    j (𝟙 _) (𝟙 _) (by rw [center_rim, Category.comp_id])
    (by rw [Category.id_comp, Category.comp_id])
    (center_inverse f g η k m s) (id_inverse _) (id_inverse _)

private theorem vertex_triangle {Z : SSet.{v}} {x y z : Z _⦋0⦌}
    (a : Z.Edge x y) (d : Z.Edge y z) (l : Δ[0] ⟶ cylinderMappingFiber x z)
    (H : Δ[2] ⊗ Δ[0] ⟶ Z) (u : stdSimplex.δ 2 ▷ Δ[0] ≫ H = fixed _ a)
    (v : stdSimplex.δ 0 ▷ Δ[0] ≫ H = fixed _ d)
    (w : stdSimplex.δ 1 ▷ Δ[0] ≫ H = run l) :
    ∃ (c : Z.Edge x z) (b : Edge.CompStruct a d c),
      vertex c = l ∧ fst _ Δ[0] ≫ SSet.yonedaEquiv.symm b.simplex = H := by
  let t := atVertex (𝟙 _) H
  have ht : fst _ Δ[0] ≫ t = H := by
    have h := (atVertex_eq (𝟙 _) H t).mp rfl
    simpa using h.symm
  have ha : stdSimplex.δ 2 ≫ t = SSet.yonedaEquiv.symm a.edge := by
    rw [show t = atVertex (𝟙 _) H from rfl, atVertex_pre, u, atVertex, fixed,
      CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]
  have hd : stdSimplex.δ 0 ≫ t = SSet.yonedaEquiv.symm d.edge := by
    rw [show t = atVertex (𝟙 _) H from rfl, atVertex_pre, v, atVertex, fixed,
      CartesianMonoidalCategory.lift_fst_assoc, Category.id_comp]
  have h₀ : Z.δ 1 (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ t)) = x := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, dsimp% stdSimplex.δ_comp_δ_self_assoc (n := 0) (i := 1),
      ha, stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply, a.src_eq]
  have h₁ : Z.δ 0 (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ t)) = z := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, dsimp% stdSimplex.δ_comp_δ_assoc (n := 0)
      (i := 0) («j» := 0) (by decide), hd, stdSimplex.yonedaEquiv_δ_comp,
      Equiv.apply_symm_apply, d.tgt_eq]
  let c := Edge.mk _ h₀ h₁
  have u' : Z.δ 2 (SSet.yonedaEquiv t) = a.edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ha, Equiv.apply_symm_apply]
  have v' : Z.δ 0 (SSet.yonedaEquiv t) = d.edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, hd, Equiv.apply_symm_apply]
  refine ⟨c, Edge.CompStruct.mk (SSet.yonedaEquiv t) u' v'
    (stdSimplex.yonedaEquiv_δ_comp t 1).symm, ?_, ?_⟩
  · apply (cylinderMappingFiberHomEquiv _ _).injective
    apply Subtype.ext
    change run _ = run _
    rw [run_vertex, fixed, ← w, ← ht, CartesianMonoidalCategory.whiskerRight_fst_assoc]
    exact congrArg (fst _ _ ≫ ·) (Equiv.symm_apply_apply SSet.yonedaEquiv _)
  · change fst _ _ ≫ SSet.yonedaEquiv.symm (SSet.yonedaEquiv t) = _
    rwa [Equiv.symm_apply_apply]

omit [Quasicategory (sHom Y X)] [Quasicategory (sHom Y Y)] in
theorem unit_value (a : UnitChoice f g η) :
    ∃ (l : (sHom Y X).Edge (V Y X g) (V Y X g)) (b : Edge.CompStruct E D l),
      vertex l = vertex k ≫ a.map ∧
      fst _ Δ[0] ≫ SSet.yonedaEquiv.symm b.simplex = Δ[2] ◁ vertex k ≫ a.triangle := by
  apply vertex_triangle E D _ (Δ[2] ◁ vertex k ≫ a.triangle)
  · rw [← whisker_exchange_assoc, a.first, fixed, CartesianMonoidalCategory.whiskerLeft_fst_assoc]
  · rw [← whisker_exchange_assoc, a.second]
    exact atCounit f g k
  · rw [← whisker_exchange_assoc, a.diagonal, run_naturality]

omit [Quasicategory (sHom Y X)] [Quasicategory (sHom Y Y)] in
theorem counit_value (b : CounitChoice f g ε) :
    ∃ h : (total fm ε) _⦋0⦌,
      (diagonal fm ε).app _ h = SSet.yonedaEquiv (vertex m ≫ b.map) ∧
      uncurry (SSet.yonedaEquiv.symm h ≫ triangles fm ε) = Δ[2] ◁ vertex m ≫ b.triangle := by
  obtain ⟨z, hz⟩ := lift_triangle fm ε (Δ[2] ◁ vertex m ≫ b.triangle)
    (by rw [← whisker_exchange_assoc, b.first, ← Category.assoc, ← run_naturality,
      Category.comp_id, run_vertex, fm_eq])
    (by rw [← whisker_exchange_assoc, b.second, fixed,
      CartesianMonoidalCategory.whiskerLeft_fst_assoc])
  refine ⟨SSet.yonedaEquiv z, ?_, by rwa [Equiv.symm_apply_apply]⟩
  rw [← SSet.yonedaEquiv_comp]
  apply congrArg SSet.yonedaEquiv
  apply (cylinderMappingFiberHomEquiv _ _).injective
  apply Subtype.ext
  change run _ = run _
  rw [← (triangle_edges fm ε z).2.2, hz, ← whisker_exchange_assoc, b.diagonal,
    run_naturality]

/-- With a specified first triangle, the endpoint in P keeps the
second triangle from the lifted path. The other map remembers its
whole path of long edges. -/
theorem fixed_comparison (h : (total fm ε) _⦋0⦌) :
    HasSimplicialHomotopyInverse (endpointTriangle fm ε k h ≫ I) ∧
      HasSimplicialHomotopyInverse (pathOfDiagonals fm ε k h) := by
  let := kan_pairs f g η ε k
  let := kan_toDiagonal fm ε k h
  let := kanComplex_space fm ε k
  obtain ⟨a, b⟩ := path_comparison fm ε k h
  exact ⟨composeInverse a (inclusion_equivalence f g η ε k m s), b⟩

/-- The span for any choices of both compositions at the fixed k.
No path back to k is assumed. Its first triangle is exactly the chosen
unit composition at k. -/
theorem comparison (a : UnitChoice f g η) (b : CounitChoice f g ε) :
    ∃ (U : SSet.{v}) (u : U ⟶ P)
      (v : U ⟶ cylinderMappingFiber (SSet.yonedaEquiv (vertex k ≫ a.map ≫ b.map)) (edgePoint k)),
      HasSimplicialHomotopyInverse u ∧ HasSimplicialHomotopyInverse v ∧
      uncurry (u ≫ p ≫ triangles E D) =
        Δ[2] ◁ (stdSimplex.isTerminalObj₀.from U ≫ vertex k) ≫ a.triangle := by
  obtain ⟨l, t, hl, ht⟩ := unit_value f g η k a
  obtain ⟨h, hh, _⟩ := counit_value f g ε l b
  obtain ⟨hu, hv⟩ := fixed_comparison f g η ε k l t h
  rw [hl, Category.assoc] at hh
  rw [← hh]
  refine ⟨_, _, _, hu, hv, ?_⟩
  have eq : ContractibleLegPaths.pt (center E D l t) ≫ triangles E D =
      functionSpaceDiagramPoint (SSet.yonedaEquiv.symm t.simplex) := by
    rw [ContractibleLegPaths.pt, ← SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_symm_comp,
      center_triangle E D l t]
  rw [Category.assoc, ← Category.assoc (inclusion f g η ε k l t),
    inclusion_gamma, Category.assoc, eq, ← Category.assoc,
    stdSimplex.isTerminalObj₀.hom_ext (_ ≫ _) (stdSimplex.isTerminalObj₀.from _),
    whiskerLeft_comp_assoc, ← ht, CartesianMonoidalCategory.whiskerLeft_fst_assoc]
  rw [stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from _)
    (SSet.const (stdSimplex.obj₀Equiv.symm 0))]
  exact uncurry_functionSpaceDiagramPoint _ _

/-- At the counit take γ = α and repeat the source of ε in δ.
We give both actual 2-simplices of q. -/
theorem at_counit_pair (α : RightFiller f g η ε) :
    ∃ z : Δ[0] ⟶ pairs f g η ε ε,
      uncurry (z ≫ gamma f g η ε ε ≫ triangles E (rightSecond f g ε)) =
        fst _ _ ≫ SSet.yonedaEquiv.symm α.simplex ∧
      uncurry (z ≫ delta f g η ε ε) =
        fst _ _ ≫ SSet.yonedaEquiv.symm (Edge.CompStruct.idComp ε).simplex := by
  let t := Edge.CompStruct.idComp ε
  let c := ContractibleLegPaths.pt (center E (rightSecond f g ε) _ α)
  let d := fst _ Δ[0] ≫ SSet.yonedaEquiv.symm t.simplex
  have h : Boundary f g η ε ε c d := by
    refine ⟨?_, fixed_side t.d₀, fixed_side t.d₁⟩
    rw [center_map f g η ε _ α, fixed_side t.d₂]
    have a := atIdentity f g
    rw [← Category.assoc, ← run_naturality, Category.comp_id] at a
    exact a.symm
  let z := (diagramEquiv f g η ε ε Δ[0]).symm ⟨(c, d), h⟩
  have hz : (z ≫ gamma f g η ε ε, uncurry (z ≫ delta f g η ε ε)) = (c, d) := by
    unfold z
    rw [← diagramEquiv_val, Equiv.apply_symm_apply]
  refine ⟨z, ?_, (Prod.mk.inj hz).2⟩
  rw [← Category.assoc, (Prod.mk.inj hz).1]
  have eq : c ≫ triangles E (rightSecond f g ε) =
      functionSpaceDiagramPoint (SSet.yonedaEquiv.symm α.simplex) := by
    unfold c
    rw [ContractibleLegPaths.pt, ← SSet.yonedaEquiv_symm_zero, SSet.yonedaEquiv_symm_comp,
      center_triangle E (rightSecond f g ε) _ α]
  rw [eq]
  have h₀ := uncurry_functionSpaceDiagramPoint (SSet.yonedaEquiv.symm α.simplex) Δ[0]
  rwa [stdSimplex.isTerminalObj₀.hom_ext
    (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[0]) (𝟙 _), Category.id_comp] at h₀

end

end LeanFormalizations.InfinityCosmos.AdjunctionTriangles.Transpose.Pairs
