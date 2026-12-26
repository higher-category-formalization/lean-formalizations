module

public import LeanFormalizations.Quasicategories.PathsToFiber
public import LeanFormalizations.InfinityCosmos.JointTetrahedronFamilies
import all LeanFormalizations.InfinityCosmos.AdjunctionTrianglePaths
import all LeanFormalizations.InfinityCosmos.JointTetrahedronSpaces
import LeanFormalizations.Quasicategories.KanPullbackCospans
import LeanFormalizations.Quasicategories.SimplicialLocalFibration
import LeanFormalizations.Quasicategories.CylinderMappingComponents

/-!
# Fixing and forgetting the common face of the two adjunction tetrahedra

The [fixed-face calculation](https://github.com/higher-category-formalization/synthetic-and-analytic-higher-categories/issues/1600#issuecomment-8084704352)
has two different fibers. Fixing the common face μ gives a product of
two spaces of paths to μ. The homotopy fiber of the inclusion over a
specified joint completion is one space of paths to μ, starting at the
face of that completion. Both computations allow empty spaces.
-/

public section

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra MorphismProperty SSet
open CartesianMonoidalCategory (fst snd lift lift_fst lift_snd)
open scoped Simplicial SSet.modelCategoryQuillen

universe v u

namespace LeanFormalizations.Quasicategories.JointTetrahedron

open PathsToFiber ContractibleLegPaths PrescribedTriangle

noncomputable section

variable {Q R : SSet.{v}} {b : (∂Δ[2] : SSet) ⟶ Q} (s t : Side b)

/-- The common 013 face with its entire rim fixed. -/
abbrev common : joint s t ⟶ middle b := second s t ≫ missing t

theorem common_first : common s t = first s t ≫ missing s := (pullback.condition).symm

theorem fibration_common [Q.Quasicategory] : Fibration (common s t) := by
  let := fibration_missing s
  let := fibration_missing t
  let := kanFibration_pullback_snd (missing s) (missing t)
  unfold common second
  infer_instance

variable (μ : (middle b) _⦋0⦌)

/-- Fix μ strictly in the same joint space used for the varying-face comparison. -/
abbrev fixed := fiber (common s t) μ

abbrev forgetFace : fixed s t μ ⟶ joint s t := incl (common s t) μ

abbrev oneSide := fiber (missing s) μ
abbrev oneIncl := incl (missing s) μ

private def left : fixed s t μ ⟶ oneSide s μ :=
  pullback.lift (forgetFace s t μ ≫ first s t) (pullback.snd (common s t) (pt μ)) (by
    rw [Category.assoc, ← common_first]
    exact pullback.condition)

private def right : fixed s t μ ⟶ oneSide t μ :=
  pullback.lift (forgetFace s t μ ≫ second s t) (pullback.snd (common s t) (pt μ)) (by
    rw [Category.assoc]
    exact pullback.condition)

private def pair : oneSide s μ ⊗ oneSide t μ ⟶ joint s t :=
  pullback.lift (fst _ _ ≫ oneIncl s μ) (snd _ _ ≫ oneIncl t μ) (by
    rw [Category.assoc, Category.assoc, oneIncl, oneIncl, incl, incl,
      pullback.condition, pullback.condition]
    simp [pt])

private def join : oneSide s μ ⊗ oneSide t μ ⟶ fixed s t μ :=
  pullback.lift (pair s t μ) (snd _ _ ≫ pullback.snd (missing t) (pt μ)) (by
    rw [common, pair, second, pullback.lift_snd_assoc, Category.assoc, Category.assoc,
      oneIncl, incl, pullback.condition])

/-- A literal product, as the specified face is the same point in both factors. -/
def fixedIso : fixed s t μ ≅ oneSide s μ ⊗ oneSide t μ where
  hom := lift (left s t μ) (right s t μ)
  inv := join s t μ
  hom_inv_id := by
    apply pullback.hom_ext _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
    rw [Category.assoc, join, pullback.lift_fst, Category.id_comp]
    apply pullback.hom_ext
    · rw [Category.assoc, pair, pullback.lift_fst, ← Category.assoc, lift_fst, left,
        oneIncl, incl, pullback.lift_fst]
    · rw [Category.assoc, pair, pullback.lift_snd, ← Category.assoc, lift_snd, right,
        oneIncl, incl, pullback.lift_fst]
  inv_hom_id := by
    apply CartesianMonoidalCategory.hom_ext
    · rw [Category.assoc, lift_fst, Category.id_comp]
      apply pullback.hom_ext _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
      rw [Category.assoc, left, pullback.lift_fst, join, forgetFace, PathsToFiber.incl,
        pullback.lift_fst_assoc, first, pair, pullback.lift_fst]
    · rw [Category.assoc, lift_snd, Category.id_comp]
      apply pullback.hom_ext _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
      rw [Category.assoc, right, pullback.lift_fst, join, forgetFace, PathsToFiber.incl,
        pullback.lift_fst_assoc, second, pair, pullback.lift_snd]

theorem fixedIso_first :
    (fixedIso s t μ).hom ≫ fst _ _ ≫ oneIncl s μ = forgetFace s t μ ≫ first s t := by
  rw [fixedIso, ← Category.assoc, lift_fst]
  exact pullback.lift_fst _ _ _

theorem fixedIso_second :
    (fixedIso s t μ).hom ≫ snd _ _ ≫ oneIncl t μ = forgetFace s t μ ≫ second s t := by
  rw [fixedIso, ← Category.assoc, lift_snd]
  exact pullback.lift_fst _ _ _

section Fibers

variable (x : (extensions s) _⦋0⦌) (y : (extensions t) _⦋0⦌)
  (z : (joint s t) _⦋0⦌)

open LeanFormalizations.InfinityCosmos

/-- Endpoints in each of the two strict fibers, and projection to paths in M.
The strict product is identified with the joint fiber by fixedIso. -/
theorem fixed_span [Q.Quasicategory] :
    (fixed s t μ).KanComplex ∧
    (obj (missing s) μ x ⊗ obj (missing t) μ y).KanComplex ∧
    HasSimplicialHomotopyInverse
      (PathsToFiber.eval (missing s) μ x ⊗ₘ PathsToFiber.eval (missing t) μ y) ∧
    HasSimplicialHomotopyInverse
      (project (missing s) μ x ⊗ₘ project (missing t) μ y :
        _ ⟶ cylinderMappingFiber ((missing s).app _ x) μ ⊗
          cylinderMappingFiber ((missing t).app _ y) μ) := by
  let := kan_extensions s
  let := kan_extensions t
  let := kan_middle b
  let := fibration_common s t
  let := fibration_missing s
  let := fibration_missing t
  let := kan (missing s) μ x
  let := kan (missing t) μ y
  exact ⟨kan_fiber _ _, kanComplex_binaryProduct _ _,
    hasSimplicialHomotopyInverse_binaryProduct _ _
      (inverse_eval _ _ _ (contractible s)) (inverse_eval _ _ _ (contractible t)),
    hasSimplicialHomotopyInverse_binaryProduct _ _
      (inverse_project _ _ _) (inverse_project _ _ _)⟩

/-- Paths in the joint space from z to a joint completion with common face μ. -/
abbrev overCompletion := obj (common s t) μ z

/-- The homotopy fiber of forgetting μ over z, with its actual projection to
paths in the space of triangles relative to the rim. -/
theorem forget_span [Q.Quasicategory] :
    IsPullback (path (common s t) μ z) (PathsToFiber.eval (common s t) μ z)
      (fixedSourceArrowsTarget z) (forgetFace s t μ) ∧
    (overCompletion s t μ z).KanComplex ∧
    (monomorphisms SSet.{v}).rlp (project (common s t) μ z) ∧
    HasSimplicialHomotopyInverse (project (common s t) μ z) := by
  let := fibration_common s t
  let := kan_joint s t
  exact ⟨square _ _ _, kan _ _ _, trivial_project _ _ _, inverse_project _ _ _⟩

theorem endpoint_common :
    endpoint s t x y ≫ common s t = SSet.const ((missing t).app _ y) := by
  rw [common, endpoint, second, toJoint_snd_assoc, const_comp]

/-- On the path span of the varying-face comparison the starting point for
this second fiber is exactly the free face of y. -/
theorem over_endpoint [Q.Quasicategory] (l : (connecting s t x y) _⦋0⦌) :
    ∃ r : overCompletion s t μ ((endpoint s t x y).app _ l) ⟶
        cylinderMappingFiber ((missing t).app _ y) μ,
      (monomorphisms SSet.{v}).rlp r ∧ HasSimplicialHomotopyInverse r ∧
      ∀ {K : SSet.{v}} (d : K ⟶ overCompletion s t μ ((endpoint s t x y).app _ l)),
        (cylinderMappingFiberHomEquiv _ _ (d ≫ r)).val =
          (fixedSourceArrowsHomEquiv _ (d ≫ path (common s t) μ _)).val ≫ common s t := by
  have h : (common s t).app _ ((endpoint s t x y).app _ l) = (missing t).app _ y := by
    have e := congrArg (fun f ↦ yonedaEquiv (yonedaEquiv.symm l ≫ f)) (endpoint_common s t x y)
    dsimp only at e
    rw [← Category.assoc, yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply,
      comp_const, yonedaEquiv_const] at e
    exact e
  rw [← h]
  let := fibration_common s t
  exact ⟨project _ _ _, trivial_project _ _ _, inverse_project _ _ _, fun d ↦ project_val _ _ _ d⟩

end Fibers

section Components

private theorem vertex_iff {A M : SSet.{v}} (p : A ⟶ M) (m : M _⦋0⦌) :
    Nonempty ((fiber p m) _⦋0⦌) ↔ ∃ a : A _⦋0⦌, p.app _ a = m := by
  constructor
  · rintro ⟨x⟩
    obtain ⟨d, hd⟩ := homFiberAtVertexEquiv p m (yonedaEquiv.symm x)
    exact ⟨yonedaEquiv d, by rw [← yonedaEquiv_comp, hd, yonedaEquiv_const]⟩
  · rintro ⟨a, rfl⟩
    exact ⟨yonedaEquiv ((homFiberAtVertexEquiv p _).symm
      ⟨(pt a), SSet.const_comp _ _⟩)⟩

private theorem oneSide_iff [Q.Quasicategory] (x : (extensions s) _⦋0⦌) :
    Nonempty ((oneSide s μ) _⦋0⦌) ↔ π₀.mk ((missing s).app _ x) = π₀.mk μ := by
  rw [oneSide, vertex_iff]
  constructor
  · rintro ⟨a, rfl⟩
    exact component_unique s x a
  · intro h
    let := fibration_missing s
    obtain ⟨a, _, ha⟩ := SimplicialLocalFibration.exists_vertex_over_of_mapπ₀_eq
      (missing s) (π₀.mk x) μ h
    exact ⟨a, ha⟩

/-- Both centers have to lie in the component of the *specified* face. -/
theorem fixed_iff [Q.Quasicategory] (x : (extensions s) _⦋0⦌) (y : (extensions t) _⦋0⦌) :
    Nonempty ((fixed s t μ) _⦋0⦌) ↔
      π₀.mk ((missing s).app _ x) = π₀.mk μ ∧ π₀.mk ((missing t).app _ y) = π₀.mk μ := by
  rw [← oneSide_iff s μ x, ← oneSide_iff t μ y]
  constructor
  · rintro ⟨d⟩
    exact ⟨⟨(left s t μ).app _ d⟩, ⟨(right s t μ).app _ d⟩⟩
  · rintro ⟨⟨a⟩, ⟨d⟩⟩
    exact ⟨(fixedIso s t μ).inv.app _ (a, d)⟩

theorem overCompletion_iff [Q.Quasicategory] (z : (joint s t) _⦋0⦌) :
    Nonempty ((overCompletion s t μ z) _⦋0⦌) ↔ π₀.mk ((common s t).app _ z) = π₀.mk μ := by
  constructor
  · rintro ⟨a⟩
    exact π₀.sound (cylinderMappingFiberVertexEquiv _ _ ((project (common s t) μ z).app _ a))
  · intro h
    let := kan_joint s t
    let := fibration_common s t
    let := pullback_fibration_of_fixedSourceTarget z
    let d : Δ[0] ⟶ fixedSourceArrows z :=
      (fixedSourceArrowsHomEquiv z).symm ⟨SSet.const z, comp_const _ _⟩
    have hd : (fixedSourceArrowsTarget z).app _ (yonedaEquiv d) = z := by
      rw [← yonedaEquiv_comp, ← fixedSourceArrowsHomEquiv_target]
      dsimp only [d]
      rw [Equiv.apply_symm_apply, comp_const, yonedaEquiv_const]
    let p := fixedSourceArrowsTarget z ≫ common s t
    have he : mapπ₀ p (π₀.mk (yonedaEquiv d)) = π₀.mk μ := by
      change π₀.mk ((common s t).app _ ((fixedSourceArrowsTarget z).app _ (yonedaEquiv d))) = _
      rw [hd, h]
    obtain ⟨a, _, ha⟩ := SimplicialLocalFibration.exists_vertex_over_of_mapπ₀_eq p _ μ he
    exact (vertex_iff p μ).mpr ⟨a, ha⟩

end Components

section Post

variable (z : (joint s t) _⦋0⦌) (m : Q ⟶ R)

theorem common_post :
    common s t ≫ postMiddle m b = jointMap s t m ≫ common (s.post m) (t.post m) := by
  rw [common, common, jointMap, second, second, pullback.map, pullback.lift_snd_assoc,
    Category.assoc, Category.assoc, postSide_missing]

/-- Keep the prescribed face by mapping μ along with the entire joint choice. -/
abbrev postFixed := PathsToFiber.change (common s t) μ _ _ _ (common_post s t m)

/-- Map both the completion and the moving joint path. -/
abbrev postOver := PathsToFiber.transport (common s t) μ z _ _ _ (common_post s t m)

@[reassoc] theorem postFixed_incl :
    postFixed s t μ m ≫ forgetFace (s.post m) (t.post m) ((postMiddle m b).app _ μ) =
      forgetFace s t μ ≫ jointMap s t m :=
  change_incl _ _ _ _ _ _

theorem postOver_eval :
    postOver s t μ z m ≫ PathsToFiber.eval _ _ _ =
      PathsToFiber.eval (common s t) μ z ≫ postFixed s t μ m :=
  transport_eval _ _ _ _ _ _ _

theorem postOver_project {K : SSet.{v}} (d : K ⟶ overCompletion s t μ z) :
    (cylinderMappingFiberHomEquiv _ _ ((d ≫ postOver s t μ z m) ≫
      project (common (s.post m) (t.post m)) ((postMiddle m b).app _ μ)
        ((jointMap s t m).app _ z))).val =
    (cylinderMappingFiberHomEquiv _ _ (d ≫ project (common s t) μ z)).val ≫ postMiddle m b :=
  transport_project _ _ _ _ _ _ _ d

/-- On fixed-face diagrams, both actual families are postcomposed on Δ[3] × K. -/
theorem postFixed_diagrams {K : SSet.{v}} (d : K ⟶ fixed s t μ) :
    (unpack (s.post m) (t.post m) ((d ≫ postFixed s t μ m) ≫
      forgetFace _ _ ((postMiddle m b).app _ μ))).val =
    ((unpack s t (d ≫ forgetFace s t μ)).val.1 ≫ m,
     (unpack s t (d ≫ forgetFace s t μ)).val.2 ≫ m) := by
  rw [Category.assoc, postFixed_incl, ← Category.assoc, unpack_post]

theorem post_inverse [Q.Quasicategory] [R.Quasicategory] (hm : categoricalEquivalences m) :
    HasSimplicialHomotopyInverse (postFixed s t μ m) ∧
    HasSimplicialHomotopyInverse (postOver s t μ z m) := by
  let := kan_joint s t
  let := kan_joint (s.post m) (t.post m)
  let := kan_middle b
  let := kan_middle (b ≫ m)
  let := fibration_common s t
  let := fibration_common (s.post m) (t.post m)
  have hw : HasSimplicialHomotopyInverse (postMiddle m b) :=
    changeTarget_inverse m (boundary 2).ι _ _ (point_post b m) hm
  exact ⟨inverse_change _ _ _ _ _ _ (hasSimplicialHomotopyInverse_jointMap s t m hm) hw,
    inverse_transport _ _ _ _ _ _ _ hw⟩

end Post

end

end LeanFormalizations.Quasicategories.JointTetrahedron

namespace LeanFormalizations.InfinityCosmos.AdjunctionTriangles

open SimplicialCategory HomotopyTwoCategory Quasicategories PrescribedTriangle JointTetrahedron
open PathsToFiber

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
  {X Y : C} (f : of X ⟶ of Y) (g : of Y ⟶ of X)
  (η : (sHom X X).Edge (homEquiv' X X (𝟙 (of X))) (homEquiv' X X (f ≫ g)))
  (ε : (sHom Y Y).Edge (homEquiv' Y Y (g ≫ f)) (homEquiv' Y Y (𝟙 (of Y))))
  (α : RightFiller f g η ε) (β : LeftFiller f g η ε)
  (μ : (middle (rim (doubleWhisker f g η) (counitDiagonal f g ε) ε)) _⦋0⦌)
  [Quasicategory (sHom Y Y)]

local notation "O" => omega f g η ε α
local notation "T" => tau f g η ε β

/-- For the actual horns there are always two centers, and any such
choices compute the fixed-face fiber via the product comparison. -/
theorem fixed_face :
    Nonempty ((extensions O) _⦋0⦌) ∧ Nonempty ((extensions T) _⦋0⦌) ∧
    Fibration (common O T) ∧
    ∀ (x : (extensions O) _⦋0⦌) (y : (extensions T) _⦋0⦌),
      HasSimplicialHomotopyInverse
        (PathsToFiber.eval (missing O) μ x ⊗ₘ PathsToFiber.eval (missing T) μ y) ∧
      HasSimplicialHomotopyInverse (project (missing O) μ x ⊗ₘ project (missing T) μ y) :=
  ⟨nonempty_extensions O, nonempty_extensions T, fibration_common O T,
    fun x y ↦ (fixed_span O T μ x y).2.2⟩

/-- Forgetting the prescribed face has a path-space fiber over each specified
completion. The starting face is taken from that very completion. -/
theorem forget_face (z : (tetrahedra f g η ε α β) _⦋0⦌) :
    IsPullback (path (common O T) μ z) (PathsToFiber.eval (common O T) μ z)
      (fixedSourceArrowsTarget z) (forgetFace O T μ) ∧
    (overCompletion O T μ z).KanComplex ∧
    (monomorphisms SSet.{v}).rlp (project (common O T) μ z) ∧
    HasSimplicialHomotopyInverse (project (common O T) μ z) :=
  forget_span O T μ z

end

end LeanFormalizations.InfinityCosmos.AdjunctionTriangles
