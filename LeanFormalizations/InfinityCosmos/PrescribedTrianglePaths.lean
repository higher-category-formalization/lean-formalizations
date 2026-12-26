module

public import LeanFormalizations.InfinityCosmos.PrescribedExtensionFamilies
public import LeanFormalizations.InfinityCosmos.AdjunctionTransposePaths
public import LeanFormalizations.Quasicategories.PathsToFiber
import all LeanFormalizations.InfinityCosmos.AdjunctionTransposeHomotopy
import all LeanFormalizations.InfinityCosmos.AdjunctionTransposePaths
import LeanFormalizations.Quasicategories.CylinderMappingFiberKan
import LeanFormalizations.Quasicategories.EquivalenceCoreUniversalProperty
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import LeanFormalizations.Quasicategories.CylinderMappingFiberEquivalence
import LeanFormalizations.Quasicategories.FunctionSpaceRestrictionIsomorphisms
import all LeanFormalizations.Quasicategories.CoherentZeroTriangles
import LeanFormalizations.Quasicategories.SectionSpaceRestriction

/-!
# Triangles on a fixed pair and paths from a chosen composite

[A2 §2](https://github.com/higher-category-formalization/directed-type-theory/blob/f003b1d560874d6623759042babd2cec0be2ade6/okf/phase2/06-adjunction/adjunction.md#2-the-maps-through-the-triangles)
uses the comparison on the full spaces, including degenerate short edges.
Use the universal long edge in the cylinder mapping fiber to prescribe
a family of boundaries. The same total space is a fiber over the inner
horn. A prescribed triangle is a point in a strict fiber of the former
projection. Paths to the fiber remember both their endpoint triangle
and the path of diagonals.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty SSet
open MonoidalCategory MonoidalClosed
open CartesianMonoidalCategory (fst snd)
open scoped Simplicial SSet.modelCategoryQuillen

universe v

namespace LeanFormalizations.Quasicategories.PrescribedTriangle

open InfinityCosmos.AdjunctionTriangles.Transpose

noncomputable section

variable {Q T : SSet.{v}} {x y z : Q _⦋0⦌}

private abbrev constantVertex (T : SSet.{v}) (x : Q _⦋0⦌) :=
  yonedaEquiv (transpose (snd Δ[0] T ≫ SSet.const x))

private def familyEdge {a : Δ[1] ⊗ T ⟶ Q}
    (h : leftCylinderEndpoint 0 T ≫ a = SSet.const x)
    (k : leftCylinderEndpoint 1 T ≫ a = SSet.const y) :
    ((ihom T).obj Q).Edge (constantVertex T x) (constantVertex T y) where
  edge := yonedaEquiv (transpose a)
  src_eq := by
    change ((ihom T).obj Q).δ 1 (yonedaEquiv (transpose a)) = _
    rw [← stdSimplex.yonedaEquiv_δ_comp, transpose_pre, face,
      ite_eq_left rfl, Category.assoc, h]
  tgt_eq := by
    change ((ihom T).obj Q).δ 0 (yonedaEquiv (transpose a)) = _
    rw [← stdSimplex.yonedaEquiv_δ_comp, transpose_pre, face,
      ite_eq_right (by decide), Category.assoc, k]

private theorem transpose_injective {A : SSet.{v}} {a b : A ⊗ T ⟶ Q}
    (h : transpose a = transpose b) : a = b :=
  (cancel_epi (β_ T A).hom).mp (curry_injective h)

private theorem transpose_surjective {A : SSet.{v}} (a : A ⟶ (ihom T).obj Q) :
    ∃ b : A ⊗ T ⟶ Q, transpose b = a := by
  refine ⟨(β_ A T).hom ≫ uncurry a, ?_⟩
  rw [transpose, SymmetricCategory.symmetry_assoc, curry_uncurry]

variable (e : Q.Edge x y) (d : Q.Edge y z) (c : Q.Edge x z)

private theorem completeBoundary (l : T ⟶ cylinderMappingFiber x z) :
    ∃ b : (∂Δ[2] : SSet) ⊗ T ⟶ Q, boundary.ι 2 ▷ _ ≫ b = fixed T e ∧
      boundary.ι 0 ▷ _ ≫ b = fixed T d ∧ boundary.ι 1 ▷ _ ≫ b = run l := by
  have h := (cylinderMappingFiberHomEquiv _ _ l).property
  let a := familyEdge (fixed_start T e) (fixed_end T e)
  let b := familyEdge (fixed_start T d) (fixed_end T d)
  let k := familyEdge h.1 h.2
  obtain ⟨r, hr⟩ := transpose_surjective (rim a b k)
  refine ⟨r, ?_, ?_, ?_⟩
  · apply transpose_injective
    rw [← transpose_pre, hr, rim₂]
    exact Equiv.symm_apply_apply yonedaEquiv _
  · apply transpose_injective
    rw [← transpose_pre, hr, rim₀]
    exact Equiv.symm_apply_apply yonedaEquiv _
  · apply transpose_injective
    rw [← transpose_pre, hr, rim₁]
    exact Equiv.symm_apply_apply yonedaEquiv _

/-- The long edge varies over the full cylinder mapping fiber. -/
def variableRim : cylinderMappingFiber x z ⟶ (ihom (∂Δ[2] : SSet)).obj Q :=
  curry (completeBoundary e d (𝟙 _)).choose

theorem variableRim_faces (l : T ⟶ cylinderMappingFiber x z) :
    boundary.ι 2 ▷ _ ≫ uncurry (l ≫ variableRim e d) = fixed T e ∧
    boundary.ι 0 ▷ _ ≫ uncurry (l ≫ variableRim e d) = fixed T d ∧
    boundary.ι 1 ▷ _ ≫ uncurry (l ≫ variableRim e d) = run l := by
  obtain ⟨ha, hb, hk⟩ := (completeBoundary e d (𝟙 _)).choose_spec
  rw [variableRim, uncurry_natural_left, uncurry_curry, ← whisker_exchange_assoc,
    ← whisker_exchange_assoc, ← whisker_exchange_assoc, ha, hb, hk,
    ← run_naturality, Category.comp_id]
  simp only [fixed, CartesianMonoidalCategory.whiskerLeft_fst_assoc, and_self]

private theorem boundary_ext {a b : (∂Δ[2] : SSet) ⊗ T ⟶ Q}
    (h₂ : boundary.ι 2 ▷ _ ≫ a = boundary.ι 2 ▷ _ ≫ b)
    (h₀ : boundary.ι 0 ▷ _ ≫ a = boundary.ι 0 ▷ _ ≫ b)
    (h₁ : boundary.ι 1 ▷ _ ≫ a = boundary.ι 1 ▷ _ ≫ b) : a = b := by
  apply transpose_injective
  apply boundary.hom_ext
  intro i
  rw [transpose_pre, transpose_pre]
  obtain rfl | rfl | rfl : i = 0 ∨ i = 1 ∨ i = 2 := by revert i; decide
  · rw [h₀]
  · rw [h₁]
  · rw [h₂]

theorem variableRim_vertex :
    vertex c ≫ variableRim e d = functionSpaceDiagramPoint (rim e d c) := by
  obtain ⟨h₂, h₀, h₁⟩ := variableRim_faces e d (vertex c)
  apply uncurry_injective
  have h := uncurry_functionSpaceDiagramPoint (rim e d c) Δ[0]
  rw [stdSimplex.isTerminalObj₀.hom_ext
    (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[0]) (𝟙 _),
    Category.id_comp] at h
  rw [h]
  apply boundary_ext
  · rw [h₂, CartesianMonoidalCategory.whiskerRight_fst_assoc, rim₂]
  · rw [h₀, CartesianMonoidalCategory.whiskerRight_fst_assoc, rim₀]
  · rw [h₁, run_vertex, CartesianMonoidalCategory.whiskerRight_fst_assoc, rim₁]

private abbrev restrict (Q : SSet.{v}) := (pre (boundary 2).ι).app Q

/-- All triangles with the two given short edges and a variable long edge. -/
def total : SSet.{v} := pullback (restrict Q) (variableRim e d)

/-- Restriction of the universal triangle to face 1. -/
def diagonal : total e d ⟶ cylinderMappingFiber x z :=
  pullback.snd (restrict Q) (variableRim e d)

/-- The underlying family of 2-simplices. -/
def triangles : total e d ⟶ (ihom Δ[2]).obj Q :=
  pullback.fst (restrict Q) (variableRim e d)

theorem boundary_square :
    IsPullback (triangles e d) (diagonal e d) ((pre (boundary 2).ι).app Q) (variableRim e d) :=
  IsPullback.of_hasPullback _ _

/-- The family of rims factors through the core because the mapping
fiber is Kan. Boundary restriction detects equivalences and therefore
its pullback agrees with the pullback on cores. -/
theorem fibration_diagonal [Q.Quasicategory] : Fibration (diagonal e d) := by
  let := cylinderMappingFiber_kanComplex x z
  let p := (equivalenceCoreLiftEquiv _ _).symm (variableRim e d)
  let := PointwiseIsomorphisms.reflectsIsomorphisms_mapHomotopyCategory_boundary_pre (X := Q) 1
  have sq : IsPullback (triangles e d) (diagonal e d) (restrict Q)
      (p ≫ underlying _ _) := by
    rw [show p ≫ underlying _ _ = variableRim e d from
      (equivalenceCoreLiftEquiv _ _).apply_symm_apply _]
    exact boundary_square e d
  have top := sq.of_right' (isPullback_core_of_reflectsIsomorphisms (restrict Q))
  exact (modelCategoryQuillen.fibration_iff _).2 (modelCategoryQuillen.J.rlp.of_isPullback top
    ((modelCategoryQuillen.fibration_iff _).1
      (fibration_extensionCoreRestriction (boundary 2).ι Q)))

theorem triangle_edges (a : T ⟶ total e d) :
    stdSimplex.δ 2 ▷ _ ≫ uncurry (a ≫ triangles e d) = fixed T e ∧
    stdSimplex.δ 0 ▷ _ ≫ uncurry (a ≫ triangles e d) = fixed T d ∧
    stdSimplex.δ 1 ▷ _ ≫ uncurry (a ≫ triangles e d) = run (a ≫ diagonal e d) := by
  have h := variableRim_faces e d (a ≫ diagonal e d)
  rw [Category.assoc a, ← (boundary_square e d).w, ← Category.assoc a, uncurry_pre_app] at h
  simp only [← Category.assoc, ← comp_whiskerRight, boundary.ι_ι] at h
  exact h

theorem triangles_injective {a b : T ⟶ total e d}
    (h : a ≫ triangles e d = b ≫ triangles e d) : a = b := by
  apply (boundary_square e d).hom_ext h
  apply (cylinderMappingFiberHomEquiv _ _).injective
  apply Subtype.ext
  change run _ = run _
  rw [← (triangle_edges e d a).2.2, h, (triangle_edges e d b).2.2]

theorem lift_triangle (a : Δ[2] ⊗ T ⟶ Q)
    (h₂ : stdSimplex.δ 2 ▷ T ≫ a = fixed T e)
    (h₀ : stdSimplex.δ 0 ▷ T ≫ a = fixed T d) :
    ∃ w : T ⟶ total e d, uncurry (w ≫ triangles e d) = a := by
  obtain ⟨l, hl⟩ := exists_diagonal (fixed_start _ e) (fixed_end _ d) a h₂ h₀
  have h : curry a ≫ (pre (boundary 2).ι).app Q = l ≫ variableRim e d := by
    apply uncurry_injective
    rw [uncurry_pre_app, uncurry_curry]
    obtain ⟨p, q, r⟩ := variableRim_faces e d l
    apply boundary_ext
    · rw [← Category.assoc, ← comp_whiskerRight, boundary.ι_ι, h₂, p]
    · rw [← Category.assoc, ← comp_whiskerRight, boundary.ι_ι, h₀, q]
    · rw [← Category.assoc, ← comp_whiskerRight, boundary.ι_ι, hl, r]
  refine ⟨(boundary_square e d).lift _ _ h, ?_⟩
  rw [IsPullback.lift_fst, uncurry_curry]

/-- Relative inner horn filling, including the choice of the composite. -/
theorem trivial_total [Q.Quasicategory] :
    (monomorphisms SSet.{v}).rlp (terminal.from (total e d)) := by
  intro A B i hi
  let : Mono i := hi
  constructor
  intro a b sq
  obtain ⟨h₂, h₀, _⟩ := triangle_edges e d a
  obtain ⟨f, hf, u, v⟩ := exists_relative_triangle_from_edges i (uncurry (a ≫ triangles e d))
    (fixed B e) (fixed B d)
    (by rw [h₂, fixed, CartesianMonoidalCategory.whiskerLeft_fst_assoc])
    (by rw [h₀, fixed, CartesianMonoidalCategory.whiskerLeft_fst_assoc])
    (by rw [fixed_end, fixed_start])
  obtain ⟨w, hw⟩ := lift_triangle e d f u v
  refine ⟨⟨⟨w, triangles_injective e d ?_, terminal.hom_ext _ _⟩⟩⟩
  apply uncurry_injective
  rw [Category.assoc, uncurry_natural_left, hw, hf]

theorem kan_total [Q.Quasicategory] : (total e d).KanComplex := by
  let := cylinderMappingFiber_kanComplex x z
  let := fibration_diagonal e d
  exact isFibrant_of_fibration (diagonal e d)

/-- The actual point in the cylinder fiber specified by the diagonal c. -/
def edgePoint := yonedaEquiv (vertex c)

theorem edgePoint_eq : ContractibleLegPaths.pt (edgePoint c) = vertex c := by
  rw [ContractibleLegPaths.pt, ← SSet.yonedaEquiv_symm_zero, edgePoint, Equiv.symm_apply_apply]

variable [Q.Quasicategory]

theorem diagonal_square :
    ∃ j : space e d c ⟶ total e d, j ≫ triangles e d = forget e d c ≫ underlying Δ[2] Q ∧
      IsPullback j (stdSimplex.isTerminalObj₀.from _) (diagonal e d)
        (ContractibleLegPaths.pt (edgePoint c)) := by
  have h : IsPullback (forget e d c ≫ underlying Δ[2] Q)
      (stdSimplex.isTerminalObj₀.from _) (restrict Q)
      (ContractibleLegPaths.pt (edgePoint c) ≫ variableRim e d) := by
    rw [edgePoint_eq, variableRim_vertex]
    exact triangle_square e d c
  have k := h.of_right' (boundary_square e d)
  exact ⟨_, (boundary_square e d).lift_fst _ _ _, k⟩

/-- Fixing the diagonal recovers the actual space of triangles with all
three edges specified. -/
def fiberIso : space e d c ≅ PathsToFiber.fiber (diagonal e d) (edgePoint c) :=
  (diagonal_square e d c).choose_spec.2.isoPullback

@[reassoc] theorem fiberIso_triangle :
    (fiberIso e d c).hom ≫ PathsToFiber.incl (diagonal e d) (edgePoint c) ≫ triangles e d =
      forget e d c ≫ underlying Δ[2] Q := by
  rw [← Category.assoc, fiberIso, PathsToFiber.incl, IsPullback.isoPullback_hom_fst]
  exact (diagonal_square e d c).choose_spec.1

@[reassoc] theorem fiberIso_inv_triangle :
    (fiberIso e d c).inv ≫ forget e d c ≫ underlying Δ[2] Q =
      PathsToFiber.incl (diagonal e d) (edgePoint c) ≫ triangles e d := by
  rw [← fiberIso_triangle, Iso.inv_hom_id_assoc]

/-- Regard a chosen filling as a center, retaining its long edge. -/
def center (s : Edge.CompStruct e d c) : (total e d) _⦋0⦌ :=
  ((fiberIso e d c).hom ≫ PathsToFiber.incl (diagonal e d) (edgePoint c)).app _
    (vertexEquiv e d c s)

theorem center_triangle (s : Edge.CompStruct e d c) :
    (triangles e d).app _ (center e d c s) =
      functionSpaceVertexEquiv _ _ (yonedaEquiv.symm s.simplex) := by
  unfold center
  rw [← NatTrans.comp_app_apply, Category.assoc, fiberIso_triangle]
  exact vertexEquiv_forget _ _ _ _

theorem center_diagonal (s : Edge.CompStruct e d c) :
    (diagonal e d).app _ (center e d c s) = edgePoint c := by
  unfold center
  rw [← NatTrans.comp_app_apply, Category.assoc, PathsToFiber.incl, pullback.condition]
  rw [← Equiv.apply_symm_apply yonedaEquiv (vertexEquiv e d c s), ← yonedaEquiv_comp,
    ← Category.assoc, ← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext
      ((SSet.yonedaEquiv.symm (vertexEquiv e d c s) ≫ (fiberIso e d c).hom) ≫
        pullback.snd _ _) (𝟙 _),
    Category.id_comp, edgePoint_eq]
  rfl

variable (a : (total e d) _⦋0⦌)

/-- Paths in the space of compositional triangles from a chosen filling
to any triangle with the given long edge. -/
abbrev toDiagonal := PathsToFiber.obj (diagonal e d) (edgePoint c) a

def endpointTriangle : toDiagonal e d c a ⟶ space e d c :=
  PathsToFiber.eval (diagonal e d) (edgePoint c) a ≫ (fiberIso e d c).inv

abbrev pathOfDiagonals : toDiagonal e d c a ⟶
    cylinderMappingFiber ((diagonal e d).app _ a) (edgePoint c) :=
  PathsToFiber.project (diagonal e d) (edgePoint c) a

abbrev liftedPath : toDiagonal e d c a ⟶ fixedSourceArrows a :=
  PathsToFiber.path (diagonal e d) (edgePoint c) a

/-- For every parameter the first comparison evaluates the endpoint
triangle and the second projects the whole path to its long edges. -/
theorem comparison_values (u : T ⟶ toDiagonal e d c a) :
    u ≫ endpointTriangle e d c a ≫ forget e d c ≫ underlying Δ[2] Q =
      u ≫ liftedPath e d c a ≫ fixedSourceArrowsTarget a ≫ triangles e d ∧
    run (u ≫ pathOfDiagonals e d c a) =
      (fixedSourceArrowsHomEquiv a (u ≫ liftedPath e d c a)).val ≫ diagonal e d := by
  refine ⟨?_, PathsToFiber.project_val _ _ _ u⟩
  rw [endpointTriangle, Category.assoc, fiberIso_inv_triangle, PathsToFiber.eval_incl_assoc]

theorem kan_toDiagonal : (toDiagonal e d c a).KanComplex := by
  let := fibration_diagonal e d
  let := kan_total e d
  exact PathsToFiber.kan _ _ _

/-- This span compares the entire spaces even for an unreachable c. -/
theorem path_comparison :
    HasSimplicialHomotopyInverse (endpointTriangle e d c a) ∧
    HasSimplicialHomotopyInverse (pathOfDiagonals e d c a) := by
  let := fibration_diagonal e d
  let := kan_total e d
  let := cylinderMappingFiber_kanComplex x z
  let := kan_toDiagonal e d c a
  let := kanComplex_space e d c
  let := PathsToFiber.kan_fiber (diagonal e d) (edgePoint c)
  have h := PathsToFiber.inverse_eval (diagonal e d) (edgePoint c) a
    (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ (trivial_total e d))
  refine ⟨?_, PathsToFiber.inverse_project _ _ _⟩
  exact hasSimplicialHomotopyInverse_of_iso_square _ _ (𝟙 _) (fiberIso e d c).inv
    (Category.id_comp _).symm h

/-- On two specified lifts, the same comparisons also compare their
full spaces of higher paths. -/
theorem higher_comparison (u v : (toDiagonal e d c a) _⦋0⦌) :
    HasSimplicialHomotopyInverse (cylinderMappingFiberMap (endpointTriangle e d c a) u v) ∧
    HasSimplicialHomotopyInverse (cylinderMappingFiberMap (pathOfDiagonals e d c a) u v) := by
  let := kan_toDiagonal e d c a
  let := kanComplex_space e d c
  let := cylinderMappingFiber_kanComplex x z
  let := cylinderMappingFiber_kanComplex ((diagonal e d).app _ a) (edgePoint c)
  obtain ⟨h, k⟩ := path_comparison e d c a
  constructor
  · exact hasSimplicialHomotopyInverse_cylinderMappingFiberMap _
      ((categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).mpr h) u v
  · exact hasSimplicialHomotopyInverse_cylinderMappingFiberMap _
      ((categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).mpr k) u v

end

end LeanFormalizations.Quasicategories.PrescribedTriangle
