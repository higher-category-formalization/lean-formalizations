module

public import LeanFormalizations.Quasicategories.PathDivision
public import LeanFormalizations.InfinityCosmos.FixedAdjunctionFace
import all LeanFormalizations.InfinityCosmos.JointTetrahedronSpaces
import LeanFormalizations.Quasicategories.MappingSpaceCylinderOpposite

/-!
# The inclusion of the space with prescribed 013 in path coordinates

Over the fixed [A2 §1 horns](https://github.com/higher-category-formalization/directed-type-theory/blob/f003b1d560874d6623759042babd2cec0be2ade6/okf/phase2/06-adjunction/adjunction.md#1-statement-and-conventions)
the inclusion becomes (u,v) ↦ u·v⁻¹ in traversal order. We use the
actual spans of fixed_span and path_span. A triangle in the space of
relative faces exhibits division, and a path of joint choices compares
its 01 lift with the given pair. Both diagrams travel together under
reindexing and postcomposition. No strict inverse operation is chosen.
-/

public section

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra SSet
open CartesianMonoidalCategory (fst snd tensorHom_fst tensorHom_snd)
open scoped Simplicial SSet.modelCategoryQuillen

universe v u

namespace LeanFormalizations.Quasicategories.JointTetrahedron

open PathsToFiber PrescribedTriangle

noncomputable section

variable {Q R K L : SSet.{v}} {b : (∂Δ[2] : SSet) ⟶ Q} (s t : Side b)
  (μ : (middle b) _⦋0⦌) (x : (extensions s) _⦋0⦌) (y : (extensions t) _⦋0⦌)

/-- The middle object in the span computing the prescribed fiber. -/
abbrev liftedPair := obj (missing s) μ x ⊗ obj (missing t) μ y

/-- Evaluate both lifts, using the strict product identification. -/
def atFace : liftedPair s t μ x y ⟶ fixed s t μ :=
  (PathsToFiber.eval (missing s) μ x ⊗ₘ PathsToFiber.eval (missing t) μ y) ≫ (fixedIso s t μ).inv

@[reassoc] theorem atFace_first :
    atFace s t μ x y ≫ forgetFace s t μ ≫ first s t =
      fst _ _ ≫ PathsToFiber.eval (missing s) μ x ≫ oneIncl s μ := by
  rw [← fixedIso_first, atFace, Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc,
    tensorHom_fst, Category.assoc]

@[reassoc] theorem atFace_second :
    atFace s t μ x y ≫ forgetFace s t μ ≫ second s t =
      snd _ _ ≫ PathsToFiber.eval (missing t) μ y ≫ oneIncl t μ := by
  rw [← fixedIso_second, atFace, Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc,
    tensorHom_snd, Category.assoc]

/-- The 01 trace followed by the second projected path (12) fits the
first projected path (02). H witnesses the comparison in the joint space. -/
structure FaceDivision (d : K ⟶ liftedPair s t μ x y) (l : K ⟶ connecting s t x y)
    (H : Δ[1] ⊗ K ⟶ joint s t) (D : Δ[2] ⊗ K ⟶ middle b) : Prop where
  start : leftCylinderEndpoint 0 K ≫ H = l ≫ endpoint s t x y
  finish : leftCylinderEndpoint 1 K ≫ H = d ≫ atFace s t μ x y ≫ forgetFace s t μ
  edge01 : stdSimplex.δ (2 : Fin 3) ▷ K ≫ D =
    (cylinderMappingFiberHomEquiv _ _ (l ≫ trace s t x y)).val
  edge12 : stdSimplex.δ (0 : Fin 3) ▷ K ≫ D =
    (cylinderMappingFiberHomEquiv _ _ ((d ≫ snd _ _) ≫ project (missing t) μ y)).val
  edge02 : stdSimplex.δ (1 : Fin 3) ▷ K ≫ D =
    (cylinderMappingFiberHomEquiv _ _ ((d ≫ fst _ _) ≫ project (missing s) μ x)).val
  commonPath : H ≫ common s t = stdSimplex.δ (0 : Fin 3) ▷ K ≫ D

/-- The map in the path coordinates of the two spans. -/
theorem faceDivision [Q.Quasicategory] (d : K ⟶ liftedPair s t μ x y) :
    ∃ l H D, FaceDivision s t μ x y d l H D := by
  let := kan_extensions s
  let := fibration_missing s
  obtain ⟨a, h₁, h₀⟩ := PathDivision.triangle (missing s) (missing t) μ x y
    (d ≫ fst _ _) (d ≫ snd _ _)
  obtain ⟨l, H, _, hs, _, hb, h₁', h₂', h01, h12, h02⟩ :=
    PathDivision.compare _ _ _ _ _ _ _ a h₁ h₀
  refine ⟨l, H, a ≫ missing s, hs, ?_, h01, h12, h02, ?_⟩
  · apply pullback.hom_ext
    · change _ ≫ first s t = _ ≫ first s t
      rw [Category.assoc, Category.assoc d, Category.assoc (atFace ..), atFace_first,
        ← Category.assoc d]
      exact h₁'
    · change _ ≫ second s t = _ ≫ second s t
      rw [Category.assoc, Category.assoc d, Category.assoc (atFace ..), atFace_second,
        ← Category.assoc d]
      exact h₂'
  · rw [common, second, ← Category.assoc, hb, h₀]


variable {s t μ x y} {d : K ⟶ liftedPair s t μ x y} {l : K ⟶ connecting s t x y}
    {H : Δ[1] ⊗ K ⟶ joint s t} {D : Δ[2] ⊗ K ⟶ middle b}

/-- The same comparison restricts to every parameter, along any map. -/
theorem FaceDivision.reindex (h : FaceDivision s t μ x y d l H D) (j : L ⟶ K) :
    FaceDivision s t μ x y (j ≫ d) (j ≫ l) (Δ[1] ◁ j ≫ H) (Δ[2] ◁ j ≫ D) := by
  have he (i : Fin 2) : leftCylinderEndpoint i L ≫ Δ[1] ◁ j = j ≫ leftCylinderEndpoint i K := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint]
  constructor
  · rw [← Category.assoc, he, Category.assoc, h.start, Category.assoc]
  · rw [← Category.assoc, he, Category.assoc, h.finish, Category.assoc j]
  · rw [← whisker_exchange_assoc, h.edge01, Category.assoc,
      cylinderMappingFiberHomEquiv_naturality _ _ j]
  · rw [← whisker_exchange_assoc, h.edge12, Category.assoc j, Category.assoc j,
      cylinderMappingFiberHomEquiv_naturality _ _ j]
  · rw [← whisker_exchange_assoc, h.edge02, Category.assoc j, Category.assoc j,
      cylinderMappingFiberHomEquiv_naturality _ _ j]
  · rw [Category.assoc, h.commonPath, whisker_exchange_assoc]

variable (s t μ x y) (m : Q ⟶ R)

local notation "x'" => NatTrans.app (postSide s m) (Opposite.op ⦋0⦌) x
local notation "y'" => NatTrans.app (postSide t m) (Opposite.op ⦋0⦌) y
local notation "μ'" => NatTrans.app (postMiddle m b) (Opposite.op ⦋0⦌) μ

/-- Postcompose one lifted path with the map on the actual tetrahedra. -/
abbrev postLift := transport (missing s) μ x (missing (s.post m))
  (postSide s m) (postMiddle m b) (postSide_missing s m).symm

abbrev postPair : liftedPair s t μ x y ⟶ liftedPair (s.post m) (t.post m) μ' x' y' :=
  postLift s μ x m ⊗ₘ postLift t μ y m

theorem postPair_atFace :
    postPair s t μ x y m ≫ atFace (s.post m) (t.post m) μ' x' y' =
      atFace s t μ x y ≫ postFixed s t μ m := by
  apply pullback.hom_ext _ (stdSimplex.isTerminalObj₀.hom_ext _ _)
  change _ ≫ forgetFace _ _ _ = _ ≫ forgetFace _ _ _
  rw [Category.assoc, Category.assoc (atFace ..), postFixed_incl]
  apply pullback.hom_ext
  · change _ ≫ first (s.post m) (t.post m) = _ ≫ first (s.post m) (t.post m)
    have h : jointMap s t m ≫ first (s.post m) (t.post m) = first s t ≫ postSide s m :=
      pullback.lift_fst _ _ _
    simp only [Category.assoc, h, atFace_first, atFace_first_assoc]
    rw [postPair, ← Category.assoc, tensorHom_fst, Category.assoc, postLift, ← Category.assoc
      (transport ..), transport_eval, Category.assoc, oneIncl, change_incl]
  · change _ ≫ second (s.post m) (t.post m) = _ ≫ second (s.post m) (t.post m)
    have h : jointMap s t m ≫ second (s.post m) (t.post m) = second s t ≫ postSide t m :=
      pullback.lift_snd _ _ _
    simp only [Category.assoc, h, atFace_second, atFace_second_assoc]
    rw [postPair, ← Category.assoc, tensorHom_snd, Category.assoc, postLift, ← Category.assoc
      (transport ..), transport_eval, Category.assoc, oneIncl, change_incl]

open LeanFormalizations.InfinityCosmos

/-- Evaluating the pair gives the actual strict fiber, up to homotopy. -/
theorem atFace_inverse [Q.Quasicategory] :
    HasSimplicialHomotopyInverse (atFace s t μ x y) := by
  obtain ⟨hf, hk, h, _⟩ := fixed_span s t μ x y
  let := fibration_missing s
  let := fibration_missing t
  let := kan_fiber (missing s) μ
  let := kan_fiber (missing t) μ
  let := kanComplex_binaryProduct (oneSide s μ) (oneSide t μ)
  exact hasSimplicialHomotopyInverse_of_iso_square _ _ (𝟙 _) (fixedIso s t μ).inv
    (Category.id_comp _).symm h

/-- A categorical equivalence transports the two path coordinates by
a homotopy equivalence even when the prescribed face is unreachable. -/
theorem postPair_inverse [Q.Quasicategory] [R.Quasicategory] (hm : categoricalEquivalences m) :
    HasSimplicialHomotopyInverse (postPair s t μ x y m) := by
  let := kan_middle b
  let := kan_middle (b ≫ m)
  have hw : HasSimplicialHomotopyInverse (postMiddle m b) :=
    changeTarget_inverse m (boundary 2).ι _ _ (point_post b m) hm
  have e (r : Side b) (z : (extensions r) _⦋0⦌) :
      HasSimplicialHomotopyInverse (postLift r μ z m) := by
    let := kan_extensions r
    let := kan_extensions (r.post m)
    let := fibration_missing r
    let := fibration_missing (r.post m)
    exact inverse_transport _ _ _ _ _ _ _ hw
  exact hasSimplicialHomotopyInverse_binaryProduct _ _ (e s x) (e t y)


variable {s t μ x y}

/-- Transport the actual witness, without making new Kan choices in R. -/
theorem FaceDivision.post (h : FaceDivision s t μ x y d l H D) :
    FaceDivision (s.post m) (t.post m) μ' x' y' (d ≫ postPair s t μ x y m)
      (l ≫ postConnecting s t x y m) (H ≫ jointMap s t m) (D ≫ postMiddle m b) := by
  constructor
  · rw [← Category.assoc, h.start, Category.assoc, Category.assoc l, postConnecting_endpoint]
  · rw [← Category.assoc, h.finish, Category.assoc, Category.assoc, Category.assoc d,
      ← Category.assoc (postPair ..), postPair_atFace, Category.assoc, postFixed_incl]
  · rw [← Category.assoc, h.edge01, postConnecting_trace]
  · rw [← Category.assoc, h.edge12, Category.assoc d (postPair ..), postPair, tensorHom_snd,
      ← Category.assoc d, postLift, transport_project]
  · rw [← Category.assoc, h.edge02, Category.assoc d (postPair ..), postPair, tensorHom_fst,
      ← Category.assoc d, postLift, transport_project]
  · rw [Category.assoc, ← common_post, ← Category.assoc, h.commonPath, Category.assoc]

/-- In particular one map on the entire product of lifted paths
suffices. Any other parameter can use its restriction. -/
theorem division_map [Q.Quasicategory] (s t : Side b) (μ : (middle b) _⦋0⦌)
    (x : (extensions s) _⦋0⦌) (y : (extensions t) _⦋0⦌) :
    ∃ (l : liftedPair s t μ x y ⟶ connecting s t x y), ∃ H D,
      FaceDivision s t μ x y (𝟙 _) l H D ∧
      Nonempty (SSet.Homotopy (l ≫ endpoint s t x y) (atFace s t μ x y ≫ forgetFace s t μ)) := by
  obtain ⟨l, H, D, h⟩ := faceDivision s t μ x y (𝟙 _)
  refine ⟨l, H, D, h, ⟨?_⟩⟩
  refine ⟨(β_ _ _).hom ≫ H, ?_, ?_, ?_⟩
  · rw [← Category.assoc, ι₀_braiding_eq_leftCylinderEndpoint, h.start]
    rfl
  · rw [← Category.assoc, ι₁_braiding_eq_leftCylinderEndpoint, h.finish, Category.id_comp]
    rfl
  · apply NatTrans.ext
    funext i
    apply ConcreteCategory.hom_ext
    rintro ⟨z, _⟩
    exact z.property.elim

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


/-- On the actual adjunction horns, take the map on the whole middle
object of the fixed-face comparison. Both diagrams are explicit. -/
theorem forget_face_trace (x : (extensions O) _⦋0⦌) (y : (extensions T) _⦋0⦌) :
    ∃ (l : liftedPair O T μ x y ⟶ connecting O T x y), ∃ H D,
      FaceDivision O T μ x y (𝟙 _) l H D ∧
      Nonempty (SSet.Homotopy (l ≫ endpoint O T x y) (atFace O T μ x y ≫ forgetFace O T μ)) :=
  division_map _ _ _ _ _

end

end LeanFormalizations.InfinityCosmos.AdjunctionTriangles
