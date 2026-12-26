module

public import LeanFormalizations.InfinityCosmos.AdjunctionTriangleSpaces
public import LeanFormalizations.InfinityCosmos.PrescribedTrianglePaths
public import LeanFormalizations.InfinityCosmos.PrescribedTransposeHomotopy
import all LeanFormalizations.InfinityCosmos.EligibleAdjunctionComparison
import all LeanFormalizations.InfinityCosmos.AdjunctionTriangleSpaces
import all LeanFormalizations.InfinityCosmos.AdjunctionTransposePaths
import all LeanFormalizations.InfinityCosmos.PrescribedTransposeHomotopy
import all LeanFormalizations.InfinityCosmos.PrescribedTrianglePaths
import LeanFormalizations.Quasicategories.CylinderMappingFiberEquivalence
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import LeanFormalizations.Quasicategories.CylinderMappingFiberKan
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence
import LeanFormalizations.Quasicategories.CoherentZeroTriangles

/-!
# Transposes based at the original counit and identity

For the triangle data of *Elements* Definition 2.1.1 and the calculation
of [Adjunction lifts §2](https://github.com/higher-category-formalization/directed-type-theory/blob/f003b1d560874d6623759042babd2cec0be2ade6/okf/phase2/06-adjunction/adjunction-lifts.md),
choose actual composing families extending the prescribed triangle at ε
and the unit degeneracy at the identity. The maps preserve the indicated
points strictly. The homotopy inverse assertions concern the underlying
simplicial maps.
-/

public section

open CategoryTheory SimplicialCategory Limits MonoidalCategory SSet
open CartesianMonoidalCategory (fst)
open scoped Simplicial

universe v u

namespace LeanFormalizations.InfinityCosmos.AdjunctionTriangles.Transpose

open HomotopyTwoCategory Quasicategories PrescribedTriangle

noncomputable section

private theorem point_image {P Q : SSet.{v}} {x y : P _⦋0⦌} {u v : Q _⦋0⦌}
    (a : P.Edge x y) (b : Q.Edge u v)
    (k : cylinderMappingFiber x y ⟶ cylinderMappingFiber u v)
    (h : vertex a ≫ k = vertex b) :
    k.app _ (edgePoint a) = edgePoint b := by
  rw [edgePoint, ← SSet.yonedaEquiv_comp, h, edgePoint]

section Based

variable {Q T : SSet.{v}} {x y z : Q _⦋0⦌} {a : Q.Edge x y} {b : Q.Edge y z}
  {c : Q.Edge x z}

private theorem composeAt [Q.Quasicategory] (A B : Δ[1] ⊗ T ⟶ Q)
    (i : Δ[0] ⟶ T) (t : Edge.CompStruct a b c)
    (ha : leftCylinderEndpoint 0 T ≫ A = SSet.const x)
    (hab : leftCylinderEndpoint 1 T ≫ A = leftCylinderEndpoint 0 T ≫ B)
    (hb : leftCylinderEndpoint 1 T ≫ B = SSet.const z)
    (h₂ : Δ[1] ◁ i ≫ A = fixed _ a) (h₀ : Δ[1] ◁ i ≫ B = fixed _ b) :
    ∃ m : Composite A B x z,
      Δ[2] ◁ i ≫ m.triangle = fst _ _ ≫ SSet.yonedaEquiv.symm t.simplex ∧
      i ≫ m.map = vertex c := by
  let p := fst _ (Δ[0] : SSet.{v}) ≫ SSet.yonedaEquiv.symm t.simplex
  let : Mono i := stdSimplex.isTerminalObj₀.mono_from _
  obtain ⟨d, hd, h, k⟩ := exists_relative_triangle_from_edges i p A B
    (h₂.trans (fixed_side t.d₂).symm) (h₀.trans (fixed_side t.d₀).symm) hab
  obtain ⟨l, hl⟩ := exists_diagonal ha hb d h k
  refine ⟨⟨l, d, h, k, hl⟩, hd, ?_⟩
  apply (cylinderMappingFiberHomEquiv _ _).injective
  apply Subtype.ext
  change run (i ≫ l) = run (vertex c)
  rw [run_vertex, run_naturality, ← hl, whisker_exchange_assoc, hd]
  exact fixed_side t.d₁

end Based

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {X Y : C}
local notation "V" => SimplicialCategory.homEquiv'

variable (f : of X ⟶ of Y) (g : of Y ⟶ of X)
  (η : (sHom X X).Edge (V X X (𝟙 (of X))) (V X X (f ≫ g)))
  (ε : (sHom Y Y).Edge (V Y Y (g ≫ f)) (V Y Y (𝟙 (of Y))))
  (α : RightFiller f g η ε) (β : LeftFiller f g η ε)

local notation "I" => Edge.id (V Y X g)

theorem unitAtCounit [Quasicategory (sHom Y X)] :
    ∃ m : UnitChoice f g η,
      Δ[2] ◁ vertex ε ≫ m.triangle = fst _ _ ≫ SSet.yonedaEquiv.symm α.simplex ∧
      vertex ε ≫ m.map = vertex I := by
  have h := (cylinderMappingFiberHomEquiv _ _ (𝟙 (K f g))).property
  apply composeAt _ _ _ α (fixed_start _ _) _ _ _ (atCounit f g ε)
  · rw [fixed_end, ← Category.assoc, run, h.1, SSet.const_comp]
    exact congrArg SSet.const (post_vertex (g ≫ f) g).symm
  · rw [← Category.assoc, run, h.2, SSet.const_comp, post_vertex (𝟙 (of Y)) g]
    exact congrArg SSet.const (congrArg (V Y X) (Category.id_comp g))
  · rw [fixed, CartesianMonoidalCategory.whiskerLeft_fst_assoc]

theorem counitAtIdentity [Quasicategory (sHom Y Y)] :
    ∃ n : CounitChoice f g ε,
      Δ[2] ◁ vertex I ≫ n.triangle =
        fst _ _ ≫ SSet.yonedaEquiv.symm (Edge.CompStruct.idComp ε).simplex ∧
      vertex I ≫ n.map = vertex ε := by
  have h := (cylinderMappingFiberHomEquiv _ _ (𝟙 (L g))).property
  apply composeAt _ _ _ (Edge.CompStruct.idComp ε) _ _ (fixed_end _ _) (atIdentity f g)
  · rw [fixed, CartesianMonoidalCategory.whiskerLeft_fst_assoc]
  · rw [← Category.assoc, run, h.1, SSet.const_comp, post_vertex]
  · rw [fixed_start, ← Category.assoc, run, h.2, SSet.const_comp, post_vertex]

section Constant

open ContractibleLegPaths

private theorem constant_lift {A M : SSet.{v}} (p : A ⟶ M)
    (y : M _⦋0⦌) (a : A _⦋0⦌) (h : p.app _ a = y) :
    ∃ k : Δ[0] ⟶ PathsToFiber.obj p y a,
      k ≫ PathsToFiber.eval p y a ≫ PathsToFiber.incl p y = pt a ∧
      run (k ≫ PathsToFiber.project p y a) = SSet.const y := by
  let s : Δ[0] ⟶ fixedSourceArrows a :=
    (fixedSourceArrowsHomEquiv a).symm ⟨SSet.const a, SSet.comp_const _ _⟩
  have hs : (fixedSourceArrowsHomEquiv a s).val = SSet.const a := by
    unfold s
    rw [Equiv.apply_symm_apply]
  have t : s ≫ fixedSourceArrowsTarget a = pt a := by
    rw [← fixedSourceArrowsHomEquiv_target, hs, SSet.comp_const]
  have e : s ≫ fixedSourceArrowsTarget a ≫ p = 𝟙 Δ[0] ≫ pt y := by
    rw [← Category.assoc, t, pt, SSet.const_comp, h, Category.id_comp]
  let k : Δ[0] ⟶ PathsToFiber.obj p y a := pullback.lift _ _ e
  have hk : k ≫ PathsToFiber.path p y a = s := pullback.lift_fst _ _ _
  refine ⟨k, ?_, ?_⟩
  · rw [PathsToFiber.eval_incl, ← Category.assoc, hk, t]
  · rw [run, PathsToFiber.project_val, hk, hs, SSet.const_comp, h]

private theorem center_lift {Q : SSet.{v}} [Q.Quasicategory] {x y z : Q _⦋0⦌}
    (e : Q.Edge x y) (d : Q.Edge y z) (c : Q.Edge x z) (s : Edge.CompStruct e d c) :
    ∃ k : Δ[0] ⟶ toDiagonal e d c (center e d c s),
      k ≫ endpointTriangle e d c (center e d c s) = pt (vertexEquiv e d c s) ∧
      run (k ≫ pathOfDiagonals e d c (center e d c s)) = SSet.const (edgePoint c) := by
  obtain ⟨k, h, t⟩ := constant_lift (diagonal e d) (edgePoint c)
    (center e d c s) (center_diagonal e d c s)
  refine ⟨k, ?_, t⟩
  rw [← cancel_mono (fiberIso e d c).hom, endpointTriangle, Category.assoc, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]
  apply pullback.hom_ext _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [Category.assoc, Category.assoc, SSet.const_comp]
  exact h

end Constant

variable [Quasicategory (sHom Y X)] [Quasicategory (sHom Y Y)]

include β in
/-- Use both based choices simultaneously. The two families can be chosen
independently, with no hypothesis about the two higher tetrahedra. -/
theorem based_transposes :
    ∃ (m : UnitChoice f g η) (n : CounitChoice f g ε),
      Δ[2] ◁ vertex ε ≫ m.triangle = fst _ _ ≫ SSet.yonedaEquiv.symm α.simplex ∧
      Δ[2] ◁ vertex I ≫ n.triangle =
        fst _ _ ≫ SSet.yonedaEquiv.symm (Edge.CompStruct.idComp ε).simplex ∧
      vertex ε ≫ m.map = vertex I ∧ vertex I ≫ n.map = vertex ε ∧
      HasSimplicialHomotopyInverse m.map ∧ HasSimplicialHomotopyInverse n.map := by
  obtain ⟨m, hm, p⟩ := unitAtCounit f g η ε α
  obtain ⟨n, hn, r⟩ := counitAtIdentity f g ε
  exact ⟨m, n, hm, hn, p, r, transpose_inverse α β m n⟩

section General

variable {P Q : SSet.{v}} [P.Quasicategory]
  {x y z : P _⦋0⦌} {r t : Q _⦋0⦌}
  (a : P.Edge x y) (b : P.Edge y z) (c : P.Edge x z) (s : Edge.CompStruct a b c)
  (d : Q.Edge r t) (w : cylinderMappingFiber x z ⟶ cylinderMappingFiber r t)
  (h : vertex c ≫ w = vertex d)

local notation "S" => center a b c s

include h in
private theorem image_center :
    w.app _ ((diagonal a b).app _ S) = edgePoint d := by
  rw [center_diagonal, point_image c d w h]

/-- Apply the specified map to every diagonal in the path from the given
triangle. Both projected endpoints are exactly the prescribed target point. -/
def mapDiagonals (h : vertex c ≫ w = vertex d) :
    toDiagonal a b c S ⟶ cylinderMappingFiber (edgePoint d) (edgePoint d) :=
  pathOfDiagonals a b c S ≫ fiberMapTo w _ _ (image_center a b c s d w h) (point_image c d w h)

theorem mapDiagonals_run {T : SSet.{v}} (u : T ⟶ toDiagonal a b c S) :
    run (u ≫ mapDiagonals a b c s d w h) = run (u ≫ pathOfDiagonals a b c S) ≫ w := by
  rw [mapDiagonals, ← Category.assoc]
  exact fiberMapTo_homEquiv _ _ _ _ _ _

theorem mapDiagonals_point :
    ∃ k : Δ[0] ⟶ toDiagonal a b c S,
      k ≫ endpointTriangle a b c S = ContractibleLegPaths.pt (vertexEquiv a b c s) ∧
      k ≫ mapDiagonals a b c s d w h = vertex (Edge.id (edgePoint d)) := by
  obtain ⟨k, hk, e⟩ := center_lift a b c s
  refine ⟨k, hk, ?_⟩
  apply (cylinderMappingFiberHomEquiv _ _).injective
  apply Subtype.ext
  change run _ = run _
  rw [mapDiagonals_run, e, SSet.const_comp, point_image c d w h, run_vertex, fixed_id]

theorem mapDiagonals_inverse [Q.Quasicategory] (hw : HasSimplicialHomotopyInverse w) :
    HasSimplicialHomotopyInverse (mapDiagonals a b c s d w h) := by
  let := cylinderMappingFiber_kanComplex x z
  let := cylinderMappingFiber_kanComplex r t
  let := cylinderMappingFiber_kanComplex ((diagonal a b).app _ S) (edgePoint c)
  let := cylinderMappingFiber_kanComplex (edgePoint d) (edgePoint d)
  let := kan_toDiagonal a b c S
  have k := fiberMapTo_inverse w _ _ (image_center a b c s d w h) (point_image c d w h)
    ((categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).mpr hw)
  apply (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).mp
  exact categoricalEquivalences.comp_mem _ _
    ((categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).mpr
      (path_comparison a b c S).2)
    ((categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).mpr k)

/-- The same maps compare higher paths between any specified lifts. -/
theorem mapDiagonals_higher [Q.Quasicategory] (hw : HasSimplicialHomotopyInverse w)
    (i j : (toDiagonal a b c S) _⦋0⦌) :
    HasSimplicialHomotopyInverse (cylinderMappingFiberMap (endpointTriangle a b c S) i j) ∧
    HasSimplicialHomotopyInverse (cylinderMappingFiberMap (mapDiagonals a b c s d w h) i j) := by
  let := cylinderMappingFiber_kanComplex r t
  let := cylinderMappingFiber_kanComplex (edgePoint d) (edgePoint d)
  let := kan_toDiagonal a b c S
  refine ⟨(higher_comparison a b c S i j).1, ?_⟩
  exact hasSimplicialHomotopyInverse_cylinderMappingFiberMap _
    ((categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).mpr
      (mapDiagonals_inverse a b c s d w h hw)) i j

end General

local notation "A" => rightFirst f g η
local notation "B" => rightSecond f g ε
local notation "S" => center A B I α

/-- The ambient counit loops at the actual counit. -/
abbrev counitLoops := cylinderMappingFiber (edgePoint ε) (edgePoint ε)

/-- Paths of composing triangles from the specified α to a triangle
with the same prescribed long edge. -/
abbrev triangleLifts := toDiagonal A B I S

/-- Retain the whole triangle at the endpoint. -/
def readTriangle : triangleLifts f g η ε α ⟶ rightSpace f g η ε :=
  endpointTriangle A B I S

variable (w : L g ⟶ K f g)

/-- Read the loop of transposed diagonals. -/
def readLoop (h : vertex I ≫ w = vertex ε) :
    triangleLifts f g η ε α ⟶ counitLoops f g ε :=
  mapDiagonals A B I α ε w h

omit [Quasicategory (sHom Y Y)] in
theorem readLoop_run (h : vertex I ≫ w = vertex ε) {T : SSet.{v}} (u : T ⟶ triangleLifts f g η ε α) :
    run (u ≫ readLoop f g η ε α w h) =
      (fixedSourceArrowsHomEquiv S (u ≫ liftedPath A B I S)).val ≫ diagonal A B ≫ w := by
  exact (mapDiagonals_run A B I α ε w h u).trans
    ((congrArg (· ≫ w) (comparison_values A B I S u).2).trans (Category.assoc _ _ _))

omit [Quasicategory (sHom Y Y)] in
theorem readLoop_point (h : vertex I ≫ w = vertex ε) :
    ∃ k : Δ[0] ⟶ triangleLifts f g η ε α,
      k ≫ readTriangle f g η ε α = ContractibleLegPaths.pt (rightVertexEquiv f g η ε α) ∧
      k ≫ readLoop f g η ε α w h = vertex (Edge.id (edgePoint ε)) :=
  mapDiagonals_point A B I α ε w h

/-- Postcompose by any based equivalence. The distinguished lift in
readLoop_point maps to the constant loop, so we can loop this span again. -/
theorem loop_span (h : vertex I ≫ w = vertex ε) (hw : HasSimplicialHomotopyInverse w) :
    HasSimplicialHomotopyInverse (readTriangle f g η ε α) ∧
    HasSimplicialHomotopyInverse (readLoop f g η ε α w h) ∧
    ∀ (i j : (triangleLifts f g η ε α) _⦋0⦌),
      HasSimplicialHomotopyInverse (cylinderMappingFiberMap (readTriangle f g η ε α) i j) ∧
      HasSimplicialHomotopyInverse (cylinderMappingFiberMap (readLoop f g η ε α w h) i j) :=
  ⟨(path_comparison A B I S).1, mapDiagonals_inverse A B I α ε w h hw,
    mapDiagonals_higher A B I α ε w h hw⟩

include β in
/-- The receiver is the ambient counit mapping fiber, based at ε itself.
Use a single transpose family for the entire comparison and all higher paths. -/
theorem based_triangle_loops :
    ∃ (n : CounitChoice f g ε) (h : vertex I ≫ n.map = vertex ε),
      Δ[2] ◁ vertex I ≫ n.triangle =
        fst _ _ ≫ SSet.yonedaEquiv.symm (Edge.CompStruct.idComp ε).simplex ∧
      HasSimplicialHomotopyInverse n.map ∧
      HasSimplicialHomotopyInverse (readTriangle f g η ε α) ∧
      HasSimplicialHomotopyInverse (readLoop f g η ε α n.map h) ∧
      ∃ k : Δ[0] ⟶ triangleLifts f g η ε α,
        k ≫ readTriangle f g η ε α = ContractibleLegPaths.pt (rightVertexEquiv f g η ε α) ∧
        k ≫ readLoop f g η ε α n.map h = vertex (Edge.id (edgePoint ε)) := by
  obtain ⟨_, n, _, t, _, h, _, hn⟩ := based_transposes f g η ε α β
  have e := loop_span f g η ε α n.map h hn
  exact ⟨n, h, t, hn, e.1, e.2.1, readLoop_point f g η ε α n.map h⟩

private theorem retarget {U W : SSet.{v}} (u : U ⟶ W) (k : Δ[0] ⟶ U) (v : W _⦋0⦌)
    (hk : SSet.yonedaEquiv (k ≫ u) = v)
    (hu : HasSimplicialHomotopyInverse (cylinderMappingFiberMap u
      (SSet.yonedaEquiv k) (SSet.yonedaEquiv k))) :
    ∃ d : cylinderMappingFiber (SSet.yonedaEquiv k) (SSet.yonedaEquiv k) ⟶
      cylinderMappingFiber v v, HasSimplicialHomotopyInverse d ∧
      ∀ {T : SSet.{v}} (p : T ⟶ cylinderMappingFiber (SSet.yonedaEquiv k) (SSet.yonedaEquiv k)),
        run (p ≫ d) = run p ≫ u := by
  rw [SSet.yonedaEquiv_comp] at hk
  subst v
  exact ⟨_, hu, fun p ↦ cylinderMappingFiberMap_homEquiv u _ _ p⟩

include β in
/-- Loops of the right triangle at α and double loops of the counit
mapping fiber at ε, using the two maps of the same based span. -/
theorem double_loops :
    ∃ (n : CounitChoice f g ε) (h : vertex I ≫ n.map = vertex ε)
      (z : (triangleLifts f g η ε α) _⦋0⦌)
      (l : cylinderMappingFiber z z ⟶ cylinderMappingFiber (rightVertexEquiv f g η ε α)
        (rightVertexEquiv f g η ε α))
      (r : cylinderMappingFiber z z ⟶ cylinderMappingFiber (edgePoint (Edge.id (edgePoint ε)))
        (edgePoint (Edge.id (edgePoint ε)))),
      HasSimplicialHomotopyInverse l ∧ HasSimplicialHomotopyInverse r ∧
      ∀ {T : SSet.{v}} (p : T ⟶ cylinderMappingFiber z z),
        run (p ≫ l) = run p ≫ readTriangle f g η ε α ∧
        run (p ≫ r) = run p ≫ readLoop f g η ε α n.map h := by
  obtain ⟨n, h, _, hn, _, _, k, hk, hk'⟩ := based_triangle_loops f g η ε α β
  obtain ⟨hl, hr⟩ := (loop_span f g η ε α n.map h hn).2.2 (SSet.yonedaEquiv k) (SSet.yonedaEquiv k)
  obtain ⟨l, il, el⟩ := retarget (readTriangle f g η ε α) k (rightVertexEquiv f g η ε α)
    (by rw [hk, ContractibleLegPaths.pt, SSet.yonedaEquiv_const]) hl
  obtain ⟨r, ir, er⟩ := retarget (readLoop f g η ε α n.map h) k (edgePoint (Edge.id (edgePoint ε)))
    (congrArg SSet.yonedaEquiv hk') hr
  exact ⟨n, h, _, l, r, il, ir, fun p ↦ ⟨el p, er p⟩⟩

end

end LeanFormalizations.InfinityCosmos.AdjunctionTriangles.Transpose
