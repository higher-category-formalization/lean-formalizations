module

public import LeanFormalizations.InfinityCosmos.TransposeFacePrisms
public import LeanFormalizations.InfinityCosmos.PrescribedTrianglePaths
public import LeanFormalizations.InfinityCosmos.ReverseAdjunctionTrace
import LeanFormalizations.Quasicategories.CylinderMappingFiberEquivalence
import all LeanFormalizations.InfinityCosmos.PrescribedTriangleSpaces
import LeanFormalizations.Quasicategories.KanAndOneSidedFibrations
import LeanFormalizations.Quasicategories.CylinderEndpointInnerFibration
import LeanFormalizations.Quasicategories.Cofinality
import LeanFormalizations.Quasicategories.SectionSpaceRestriction
import LeanFormalizations.Quasicategories.CylinderMappingFiberKan
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences

/-!
# Higher paths between the transported transpose values

For the fixed pair in [A2 §3](https://github.com/higher-category-formalization/directed-type-theory/blob/f003b1d560874d6623759042babd2cec0be2ade6/okf/phase2/06-adjunction/adjunction.md#3-comparing-the-next-path)
the two 013 prisms are paths of triangles with fixed short edges. Use
their common starting triangle as center. Evaluation at the other end
reads off the missing faces of τ and ω in that order. Projection to the
long edge recovers the two transported values at ε in the strict fiber.
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed SSet SimplicialCategory
open CartesianMonoidalCategory (lift fst snd)
open scoped Simplicial SSet.modelCategoryQuillen

universe v u

namespace LeanFormalizations.InfinityCosmos.AdjunctionTriangles.Transpose

open HomotopyTwoCategory Quasicategories PrescribedTriangle JointTetrahedron

noncomputable section

section Lift

variable {Q : SSet.{v}} {x y z : Q _⦋0⦌} {e : Q.Edge x y} {d : Q.Edge y z}
  {c : Q.Edge x z} {s t : Δ[2] ⟶ Q} {l : Δ[1] ⟶ cylinderMappingFiber x z}

private theorem pathOfPrism (p : FacePrism e d s t l) :
    ∃ w : Δ[1] ⟶ total e d, uncurry (w ≫ triangles e d) = p.diagram ∧
      w ≫ diagonal e d = l ∧
      (stdSimplex.δ 1 ≫ w) ≫ triangles e d = curry (fst _ _ ≫ s) ∧
      (stdSimplex.δ 0 ≫ w) ≫ triangles e d = curry (fst _ _ ≫ t) := by
  obtain ⟨w, hw⟩ := lift_triangle e d p.diagram p.first p.second
  refine ⟨w, hw, ?_, ?_, ?_⟩
  · apply (cylinderMappingFiberHomEquiv _ _).injective
    apply Subtype.ext
    exact (triangle_edges e d w).2.2.symm.trans (by rw [hw, p.diagonal])
  · apply uncurry_injective
    rw [Category.assoc, uncurry_natural_left, hw, p.start, uncurry_curry]
  · apply uncurry_injective
    rw [Category.assoc, uncurry_natural_left, hw, p.finish, uncurry_curry]

private theorem fixedPath {A : SSet.{v}} (a : A _⦋0⦌) (w : Δ[1] ⟶ A)
    (h : stdSimplex.δ 1 ≫ w = SSet.yonedaEquiv.symm a) :
    ∃ u : Δ[0] ⟶ fixedSourceArrows a,
      (fixedSourceArrowsHomEquiv a u).val = fst _ _ ≫ w ∧
      u ≫ fixedSourceArrowsTarget a = stdSimplex.δ 0 ≫ w := by
  have src : leftCylinderEndpoint 0 Δ[0] ≫ fst _ _ ≫ w = SSet.const a := by
    rw [leftCylinderEndpoint, CartesianMonoidalCategory.lift_fst_assoc,
      ← stdSimplex.δ_one_eq_const, h, SSet.yonedaEquiv_symm_zero]
  let u := (fixedSourceArrowsHomEquiv a).symm ⟨_, src⟩
  have hu : (fixedSourceArrowsHomEquiv a u).val = fst _ _ ≫ w := by
    unfold u
    rw [Equiv.apply_symm_apply]
  refine ⟨u, hu, ?_⟩
  rw [← fixedSourceArrowsHomEquiv_target, hu, leftCylinderEndpoint,
    CartesianMonoidalCategory.lift_fst_assoc, stdSimplex.δ_zero_eq_const]

variable [Q.Quasicategory]

/-- All three readings of a lift use the same prism. -/
structure Reads (p : FacePrism e d s t l) (a : (total e d) _⦋0⦌)
    (c : Q.Edge x z) (u : Δ[0] ⟶ toDiagonal e d c a) : Prop where
  diagram : ∃ w : Δ[1] ⟶ total e d, uncurry (w ≫ triangles e d) = p.diagram ∧
    (fixedSourceArrowsHomEquiv a (u ≫ liftedPath e d c a)).val = fst _ _ ≫ w
  target : u ≫ endpointTriangle e d c a ≫ forget e d c ≫ underlying Δ[2] Q =
    curry (fst _ _ ≫ t)
  projection : run (u ≫ pathOfDiagonals e d c a) = fst _ _ ≫ l

theorem liftPrism (p : FacePrism e d s t l) (a : (total e d) _⦋0⦌)
    (ha : SSet.yonedaEquiv.symm a ≫ triangles e d = curry (fst _ _ ≫ s))
    (hl : stdSimplex.δ 0 ≫ l = vertex c) :
    ∃ u : Δ[0] ⟶ toDiagonal e d c a, Reads p a c u := by
  obtain ⟨w, hw, h, h₀, h₁⟩ := pathOfPrism p
  obtain ⟨v, hv, ht⟩ := fixedPath a w (triangles_injective e d (h₀.trans ha.symm))
  have end_eq : v ≫ fixedSourceArrowsTarget a ≫ diagonal e d =
      𝟙 _ ≫ ContractibleLegPaths.pt (edgePoint c) := by
    rw [← Category.assoc, ht, Category.assoc, h, hl, Category.id_comp, edgePoint_eq]
  let u : Δ[0] ⟶ toDiagonal e d c a := pullback.lift v (𝟙 _) end_eq
  have hu : u ≫ liftedPath e d c a = v := pullback.lift_fst _ _ _
  obtain ⟨f, g⟩ := comparison_values e d c a u
  rw [hu] at g
  refine ⟨u, ⟨w, hw, by rw [hu, hv]⟩, ?_, ?_⟩
  · rw [f, ← Category.assoc u, hu, ← Category.assoc v, ht, h₁]
  · rw [g, hv, Category.assoc, h]

theorem liftBoth {t' : Δ[2] ⟶ Q} {l' : Δ[1] ⟶ cylinderMappingFiber x z}
    (p : FacePrism e d s t l) (r : FacePrism e d s t' l')
    (hl : stdSimplex.δ 0 ≫ l = vertex c) (hl' : stdSimplex.δ 0 ≫ l' = vertex c) :
    ∃ (a : (total e d) _⦋0⦌) (u v : Δ[0] ⟶ toDiagonal e d c a),
      SSet.yonedaEquiv.symm a ≫ triangles e d = curry (fst _ _ ≫ s) ∧
      Reads p a c u ∧ Reads r a c v := by
  obtain ⟨w, _, _, hw, _⟩ := pathOfPrism p
  have ha : SSet.yonedaEquiv.symm (SSet.yonedaEquiv (stdSimplex.δ 1 ≫ w)) ≫
      triangles e d = curry (fst _ _ ≫ s) := by rw [Equiv.symm_apply_apply, hw]
  obtain ⟨u, hu⟩ := liftPrism p _ ha hl
  obtain ⟨v, hv⟩ := liftPrism r _ ha hl'
  exact ⟨_, u, v, ha, hu, hv⟩

/-- The actual target simplex of this lift is the missing 013 face. -/
theorem Reads.missing {A : Δ[3] ⟶ Q}
    {S : Side (rim e d c)} (hA : (horn 3 2).ι ≫ A = S.diagram)
    {p : FacePrism e d s (stdSimplex.δ 2 ≫ A) l} {a : (total e d) _⦋0⦌}
    {u : Δ[0] ⟶ toDiagonal e d c a} (h : Reads p a c u) :
    ∃ w : (extensions S) _⦋0⦌, (endpointTriangle e d c a).app _ (SSet.yonedaEquiv u) =
      (missing S).app _ w := by
  obtain ⟨w, hw⟩ := missing_vertex S A hA
  refine ⟨w, ?_⟩
  rw [← SSet.yonedaEquiv_comp]
  apply SSet.yonedaEquiv.symm.injective
  rw [Equiv.symm_apply_apply]
  apply extPoint
  apply (cancel_mono (underlying Δ[2] Q)).mp
  rw [Category.assoc, Category.assoc u, h.target]
  change _ = (_ ≫ triangle _) ≫ _
  erw [hw, point_ι]
  apply uncurry_injective
  have j := uncurry_functionSpaceDiagramPoint (stdSimplex.δ 2 ≫ A) Δ[0]
  rw [stdSimplex.isTerminalObj₀.hom_ext
    (SSet.const (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[0]) (𝟙 _), Category.id_comp] at j
  rw [uncurry_curry]
  exact j.symm

end Lift

section PathFiber

variable {M : SSet.{v}} {a b : M _⦋0⦌}

private theorem samePaths {g : Δ[0] ⟶ M ⊗ M}
    (u v : Δ[0] ⟶ cylinderMappingFiber a b)
    (z w : Δ[0] ⟶ Limits.pullback (arrowEndpoints M) g)
    (hz : u ≫ pullback.fst _ _ = z ≫ pullback.fst _ _)
    (hw : v ≫ pullback.fst _ _ = w ≫ pullback.fst _ _) :
    cylinderMappingFiber (SSet.yonedaEquiv u) (SSet.yonedaEquiv v) =
      cylinderMappingFiber (SSet.yonedaEquiv z) (SSet.yonedaEquiv w) := by
  let f := (SSet.const (Y := M ⊗ M) (a, b) : Δ[0] ⟶ M ⊗ M)
  have h : f = g := by
    have h' := congrArg (· ≫ arrowEndpoints M) hz
    erw [Category.assoc, Category.assoc, pullback.condition, pullback.condition,
      ← Category.assoc, ← Category.assoc z,
      stdSimplex.isTerminalObj₀.hom_ext (u ≫ pullback.snd _ _) (𝟙 _),
      stdSimplex.isTerminalObj₀.hom_ext (z ≫ pullback.snd _ _) (𝟙 _),
      Category.id_comp, Category.id_comp] at h'
    exact h'
  subst g
  have h₁ : u = z := pullback.hom_ext hz (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have h₂ : v = w := pullback.hom_ext hw (stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [h₁, h₂]
  rfl

end PathFiber

/-- A comparison of paths in the actual fiber over g, with the order
of the two specified endpoints retained. -/
abbrev between {M : SSet.{v}} {g : Δ[0] ⟶ M ⊗ M}
    (z w : Δ[0] ⟶ Limits.pullback (arrowEndpoints M) g) :=
  cylinderMappingFiber (SSet.yonedaEquiv z) (SSet.yonedaEquiv w)

section Compare

variable {Q : SSet.{v}} [Q.Quasicategory]
  {x y z : Q _⦋0⦌} {e : Q.Edge x y} {d : Q.Edge y z} {c : Q.Edge x z}
  {A B : Δ[3] ⟶ Q} {S T : Side (rim e d c)} {s : Δ[2] ⟶ Q}
  {l r : Δ[1] ⟶ cylinderMappingFiber x z}
  {g : Δ[0] ⟶ cylinderMappingFiber x z ⊗ cylinderMappingFiber x z}
  (Z W : Δ[0] ⟶ Limits.pullback (arrowEndpoints (cylinderMappingFiber x z)) g)

/-- The two legs are induced by evaluating the final triangles and
projecting to the long edges. The target on the right is the original
endpoint fiber, even when presented by a different map from Δ[0]. -/
theorem higher_span
    (hA : (horn 3 2).ι ≫ A = S.diagram) (hB : (horn 3 2).ι ≫ B = T.diagram)
    (p : FacePrism e d s (stdSimplex.δ 2 ≫ A) l)
    (q : FacePrism e d s (stdSimplex.δ 2 ≫ B) r)
    (hl : stdSimplex.δ 0 ≫ l = vertex c) (hr : stdSimplex.δ 0 ≫ r = vertex c)
    (hz : Z ≫ pullback.fst _ _ = TransposePathTransport.point l)
    (hw : W ≫ pullback.fst _ _ = TransposePathTransport.point r) :
    ∃ (a : (total e d) _⦋0⦌) (u v : Δ[0] ⟶ toDiagonal e d c a)
      (i : (extensions S) _⦋0⦌) (j : (extensions T) _⦋0⦌),
      Reads p a c u ∧ Reads q a c v ∧
      (endpointTriangle e d c a).app _ (SSet.yonedaEquiv u) = (missing S).app _ i ∧
      (endpointTriangle e d c a).app _ (SSet.yonedaEquiv v) = (missing T).app _ j ∧
      cylinderMappingFiber ((pathOfDiagonals e d c a).app _ (SSet.yonedaEquiv u))
        ((pathOfDiagonals e d c a).app _ (SSet.yonedaEquiv v)) = between Z W ∧
      HasSimplicialHomotopyInverse
        (cylinderMappingFiberMap (endpointTriangle e d c a) (SSet.yonedaEquiv u)
          (SSet.yonedaEquiv v)) ∧
      HasSimplicialHomotopyInverse
        (cylinderMappingFiberMap (pathOfDiagonals e d c a) (SSet.yonedaEquiv u)
          (SSet.yonedaEquiv v)) := by
  obtain ⟨a, u, v, _, hu, hv⟩ := liftBoth p q hl hr
  obtain ⟨i, hi⟩ := hu.missing hA
  obtain ⟨j, hj⟩ := hv.missing hB
  refine ⟨a, u, v, i, j, hu, hv, hi, hj, ?_, higher_comparison e d c a _ _⟩
  rw [← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp]
  apply samePaths
  · apply uncurry_injective
    rw [hz, TransposePathTransport.point, uncurry_curry, ← cylinderMappingFiberHomEquiv_uncurry]
    exact hu.projection
  · apply uncurry_injective
    rw [hw, TransposePathTransport.point, uncurry_curry, ← cylinderMappingFiberHomEquiv_uncurry]
    exact hv.projection

private theorem composeInverse {U V W : SSet.{v}} [U.KanComplex] [V.KanComplex] [W.KanComplex]
    {f : U ⟶ V} {g : V ⟶ W}
    (h : HasSimplicialHomotopyInverse f) (k : HasSimplicialHomotopyInverse g) :
    HasSimplicialHomotopyInverse (f ≫ g) :=
  (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).mp
    (categoricalEquivalences.comp_mem _ _
      ((categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).mpr h)
      ((categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).mpr k))

private theorem traverse {U V W : SSet.{v}} [U.KanComplex] [V.KanComplex] [W.KanComplex]
    {f : V ⟶ U} {g : V ⟶ W}
    (h : HasSimplicialHomotopyInverse f) (k : HasSimplicialHomotopyInverse g) :
    ∃ t : U ⟶ W, HasSimplicialHomotopyInverse t := by
  obtain ⟨u, hu, hf⟩ := h
  exact ⟨u ≫ g, composeInverse (f := u) ⟨f, hf, hu⟩ k⟩

/-- The input has the opposite presentation order (ω,τ). Exchange the
two tetrahedra before reading the path from the τ face to the ω face. -/
theorem compareJoint
    (hA : (horn 3 2).ι ≫ A = S.diagram) (hB : (horn 3 2).ι ≫ B = T.diagram)
    (p : FacePrism e d s (stdSimplex.δ 2 ≫ A) l)
    (q : FacePrism e d s (stdSimplex.δ 2 ≫ B) r)
    (hl : stdSimplex.δ 0 ≫ l = vertex c) (hr : stdSimplex.δ 0 ≫ r = vertex c)
    (hz : Z ≫ pullback.fst _ _ = TransposePathTransport.point l)
    (hw : W ≫ pullback.fst _ _ = TransposePathTransport.point r) :
    (between Z W).KanComplex ∧ ∃ f : joint T S ⟶ between Z W,
      HasSimplicialHomotopyInverse f := by
  obtain ⟨a, u, v, i, j, _, _, hi, hj, he, H, G⟩ :=
    higher_span Z W hA hB p q hl hr hz hw
  let := kan_toDiagonal e d c a
  let := kanComplex_space e d c
  let := cylinderMappingFiber_kanComplex x z
  let := cylinderMappingFiber_kanComplex ((diagonal e d).app _ a) (edgePoint c)
  let := cylinderMappingFiber_kanComplex (SSet.yonedaEquiv u) (SSet.yonedaEquiv v)
  let := cylinderMappingFiber_kanComplex
    ((endpointTriangle e d c a).app _ (SSet.yonedaEquiv u))
    ((endpointTriangle e d c a).app _ (SSet.yonedaEquiv v))
  let := cylinderMappingFiber_kanComplex
    ((pathOfDiagonals e d c a).app _ (SSet.yonedaEquiv u))
    ((pathOfDiagonals e d c a).app _ (SSet.yonedaEquiv v))
  have k := traverse H G
  have same : cylinderMappingFiber ((endpointTriangle e d c a).app _ (SSet.yonedaEquiv u))
      ((endpointTriangle e d c a).app _ (SSet.yonedaEquiv v)) = paths S T i j := by
    rw [hi, hj]
    rfl
  rw [same, he] at k
  obtain ⟨m, hm⟩ := k
  have kw : (between Z W).KanComplex := by rw [← he]; infer_instance
  let := kan_joint S T
  let := kan_joint T S
  obtain ⟨kc, kp, h, t⟩ := path_span S T i j
  obtain ⟨n, hn⟩ := traverse h t
  have ex : HasSimplicialHomotopyInverse (exchange T S).hom :=
    hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ (MorphismProperty.rlp_of_isIso _ _)
  exact ⟨kw, _, composeInverse ex (composeInverse hn hm)⟩

end Compare

open TransposePathTransport

section Evaluate

variable {M N J : SSet.{v}} [M.KanComplex] [J.KanComplex]
    (φ : M ⟶ N) (ψ : N ⟶ M) (r : Δ[1] ⟶ M)
    (z w : Δ[0] ⟶ overUnit φ ψ r)

abbrev sectionPaths := cylinderMappingFiber (SSet.yonedaEquiv z) (SSet.yonedaEquiv w)

abbrev evaluatePaths (i : Fin 2) :=
  cylinderMappingFiberMap (edgeSectionEvaluation (arrowEndpoints M) (endpoints φ ψ r) i)
    (SSet.yonedaEquiv z) (SSet.yonedaEquiv w)

/-- Lift an equivalence at the target through the same two sections.
Both comparisons can then use one map to paths of sections. -/
private theorem throughSections
    (h : ∀ i : Fin 2, HasSimplicialHomotopyInverse (evaluatePaths φ ψ r z w i))
    (f : J ⟶ between (z ≫ edgeSectionEvaluation (arrowEndpoints M) (endpoints φ ψ r) 0)
      (w ≫ edgeSectionEvaluation (arrowEndpoints M) (endpoints φ ψ r) 0))
    (hf : HasSimplicialHomotopyInverse f) :
    ∃ k : J ⟶ sectionPaths φ ψ r z w, HasSimplicialHomotopyInverse k ∧
      ∀ i : Fin 2, HasSimplicialHomotopyInverse (k ≫ evaluatePaths φ ψ r z w i) := by
  let p := arrowEndpoints M
  let g := endpoints φ ψ r
  have hp : (leftFibrations ⊓ rightFibrations) p := by
    rw [← kanFibrations_eq_left_inf_right]
    exact (HomotopicalAlgebra.fibration_iff _).mp (fibration_arrowEndpoints M)
  let : (overUnit φ ψ r).KanComplex := kanComplex_sectionSpace_right hp.2 g
  let : KanComplex (Δ[0] : SSet.{v}) := kanComplex_standardPoint
  let := cylinderMappingFiber_kanComplex (SSet.yonedaEquiv z) (SSet.yonedaEquiv w)
  have target (i : Fin 2) :
      (cylinderMappingFiber
        ((edgeSectionEvaluation p g i).app _ (SSet.yonedaEquiv z))
        ((edgeSectionEvaluation p g i).app _ (SSet.yonedaEquiv w))).KanComplex := by
    let : (Limits.pullback p (stdSimplex.δ i ≫ g)).KanComplex :=
      kanComplex_pullback_of_leftFibrations p hp.1 _
    exact cylinderMappingFiber_kanComplex _ _
  unfold between at f
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp] at f
  let := target 0
  obtain ⟨u, hu, hv⟩ := h 0
  have k := composeInverse hf (g := u) ⟨_, hv, hu⟩
  refine ⟨_, k, fun i ↦ ?_⟩
  let := target i
  exact composeInverse k (h i)

end Evaluate

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {X Y : C}

local notation "V" => SimplicialCategory.homEquiv'

variable {f : of X ⟶ of Y} {g : of Y ⟶ of X}
  {η : (sHom X X).Edge (V X X (𝟙 (of X))) (V X X (f ≫ g))}
  {ε : (sHom Y Y).Edge (V Y Y (g ≫ f)) (V Y Y (𝟙 (of Y)))}
  {α : RightFiller f g η ε} {β : LeftFiller f g η ε}
  {m : UnitChoice f g η} {n : CounitChoice f g ε}

local notation "I" => vertex (Edge.id (V Y X g))
local notation "a₁" => doubleWhisker f g η
local notation "a₂" => counitDiagonal f g ε
variable (D : CounitPasting f g η ε β m n)
variable (p : Prism (Δ[2] ◁ vertex ε ≫ m.triangle) (vertex ε ≫ m.map) α)
  (r : Prism (Δ[2] ◁ vertex (Edge.id (V Y X g)) ≫ n.triangle)
    (vertex (Edge.id (V Y X g)) ≫ n.map) (Edge.CompStruct.idComp ε))

/-- At a=u and b=identity the joint solutions map by a homotopy
equivalence to paths between the two sections over r. The same map
followed by either evaluation compares the full spaces of higher paths
at ψ(1) and at ε. No joint solution is assumed. -/
theorem higher_paths [Quasicategory (sHom Y X)] [Quasicategory (sHom Y Y)] :
    ∃ (O : Δ[3] ⟶ sHom Y Y) (ρ : SSet.Homotopy (n.map ≫ m.map) (𝟙 (L g)))
      (a : Δ[2] ⟶ L g) (b : Δ[2] ⟶ K f g) (z w : Δ[0] ⟶ overUnit m.map n.map r.path),
      (horn 3 2).ι ≫ atVertex (vertex ε) D.right = (tau f g η ε β).diagram ∧
      (horn 3 2).ι ≫ O = (omega f g η ε α).diagram ∧
      Nonempty (FacePrism a₁ a₂ (stdSimplex.δ 2 ≫ atVertex (vertex ε) D.left)
        (stdSimplex.δ 2 ≫ atVertex (vertex ε) D.right)
        (along (vertex ε) ≫ D.trace.homotopy.h)) ∧
      Nonempty (FacePrism a₁ a₂ (stdSimplex.δ 2 ≫ atVertex (vertex ε) D.left)
        (stdSimplex.δ 2 ≫ O) (stdSimplex.δ 1 ≫ b)) ∧
      stdSimplex.δ 2 ≫ a = r.path ≫ m.map ∧ stdSimplex.δ 0 ≫ a = p.path ∧
      TransposePathTransport.point (stdSimplex.δ 1 ≫ a) = I ≫ family ρ ∧
      stdSimplex.δ 2 ≫ b = p.path ≫ n.map ∧ stdSimplex.δ 0 ≫ b = r.path ∧
      value m.map n.map r.path z 1 = I ≫ n.map ≫ family D.trace.homotopy ∧
      value m.map n.map r.path w 1 = I ≫ family ρ ≫ (ihom Δ[1]).map n.map ∧
      value m.map n.map r.path z 0 =
        TransposePathTransport.point (along (vertex ε) ≫ D.trace.homotopy.h) ∧
      value m.map n.map r.path w 0 = TransposePathTransport.point (stdSimplex.δ 1 ≫ b) ∧
      ∃ k : tetrahedra f g η ε α β ⟶ sectionPaths m.map n.map r.path z w,
        HasSimplicialHomotopyInverse k ∧
        ∀ i : Fin 2, HasSimplicialHomotopyInverse (k ≫ evaluatePaths m.map n.map r.path z w i) := by
  let : (K f g).KanComplex := cylinderMappingFiber_kanComplex _ _
  let := kan_tetrahedra f g η ε α β
  obtain ⟨O, ρ, a, b, z, w, ht, ho, ⟨u⟩, ⟨v⟩, ha₂, ha₀, ha₁, hb₂, hb₀, z₁, w₁, z₀, w₀, H⟩ :=
    transport_with_faces D p r
  refine ⟨O, ρ, a, b, z, w, ht, ho, ⟨u⟩, ⟨v⟩, ha₂, ha₀, ha₁, hb₂, hb₀, z₁, w₁, z₀, w₀, ?_⟩
  have hu := (along_endpoints (vertex ε) D.trace.homotopy).2.trans (Category.comp_id _)
  have hv : stdSimplex.δ 0 ≫ stdSimplex.δ 1 ≫ b = vertex ε := by
    rw [← dsimp% stdSimplex.δ_comp_δ_self_assoc (n := 0) (i := 0), hb₀, r.finish]
  let E := edgeSectionEvaluation (arrowEndpoints (K f g)) (endpoints m.map n.map r.path) 0
  obtain ⟨_, k, hk⟩ := compareJoint (z ≫ E) (w ≫ E) ht ho u v hu hv
    (by rw [Category.assoc]; exact z₀) (by rw [Category.assoc]; exact w₀)
  exact throughSections m.map n.map r.path z w H k hk

end

end LeanFormalizations.InfinityCosmos.AdjunctionTriangles.Transpose
