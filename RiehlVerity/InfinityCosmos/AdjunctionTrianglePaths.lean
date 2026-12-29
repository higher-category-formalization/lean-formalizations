module

public import LeanFormalizations.Quasicategories.ContractibleLegPaths
public import LeanFormalizations.InfinityCosmos.IdentityAdjunctionTetrahedra
import all LeanFormalizations.InfinityCosmos.IdentityAdjunctionTetrahedra
import all LeanFormalizations.InfinityCosmos.JointTetrahedronSpaces
import LeanFormalizations.Quasicategories.KanCategoricalEquivalences
import LeanFormalizations.Quasicategories.CylinderMappingFiberEquivalence

/-!
# The first joint adjunction witnesses as paths between relative triangles

In [A2 §1](https://github.com/higher-category-formalization/directed-type-theory/blob/f003b1d560874d6623759042babd2cec0be2ade6/okf/phase2/06-adjunction/adjunction.md#1-statement-and-conventions)
choose one extension of each horn separately. Their free faces determine
two points of the same Kan complex. The whole space of joint choices
is equivalent to the space of paths between those points, also when
the latter is empty. Postcomposition acts on the span and its two legs.
-/

public section

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra SimplicialCategory SSet
open scoped Simplicial SSet.modelCategoryQuillen

universe v u

namespace LeanFormalizations.Quasicategories.JointTetrahedron

open ContractibleLegPaths PrescribedTriangle

noncomputable section

variable {Q R : SSet.{v}} {b : (∂Δ[2] : SSet) ⟶ Q}
  (s t : Side b) (x : (extensions s) _⦋0⦌) (y : (extensions t) _⦋0⦌)

/-- The two 013 faces live in the fiber fixing the entire rim. -/
abbrev paths := cylinderMappingFiber ((missing s).app _ x) ((missing t).app _ y)

/-- A path of first tetrahedra from x to one matching y. -/
abbrev connecting := lifts (missing s) (missing t) x y

abbrev endpoint : connecting s t x y ⟶ joint s t := toJoint (missing s) (missing t) x y

abbrev trace : connecting s t x y ⟶ paths s t x y := toPath (missing s) (missing t) x y

private theorem contractible [Q.Quasicategory] :
    HasSimplicialHomotopyInverse (terminal.from (extensions s)) := by
  let : IsIso (terminal.from (Δ[0] : SSet.{v})) :=
    isIso_of_isTerminal stdSimplex.isTerminalObj₀ terminalIsTerminal _
  rw [show terminal.from (extensions s) = projection s ≫ terminal.from Δ[0] from
    terminal.hom_ext _ _]
  exact hasSimplicialHomotopyInverse_of_rlp_monomorphisms _
    ((monomorphisms _).rlp.comp_mem _ _ (trivial_projection s) (rlp_of_isIso _ _))

/-- Neither a common face nor a path between the two faces is assumed. -/
theorem path_span [Q.Quasicategory] :
    (connecting s t x y).KanComplex ∧ (paths s t x y).KanComplex ∧
    HasSimplicialHomotopyInverse (endpoint s t x y) ∧
    HasSimplicialHomotopyInverse (trace s t x y) := by
  let := kan_extensions s
  let := kan_extensions t
  let := kan_middle b
  let := fibration_missing s
  exact ⟨kan_lifts _ _ _ _, cylinderMappingFiber_kanComplex _ _,
    inverse_toJoint _ _ _ _ (contractible s) (contractible t), inverse_toPath _ _ _ _⟩

variable (m : Q ⟶ R)

local notation "x'" => NatTrans.app (postSide s m) (Opposite.op ⦋0⦌) x
local notation "y'" => NatTrans.app (postSide t m) (Opposite.op ⦋0⦌) y

/-- Apply m to the lifted path of tetrahedra, transporting both chosen vertices. -/
def postConnecting : connecting s t x y ⟶ connecting (s.post m) (t.post m) x' y' :=
  ContractibleLegPaths.map _ _ _ _ _ _ (postSide s m) (postSide t m) (postMiddle m b)
    (postSide_missing s m).symm (postSide_missing t m).symm

theorem postConnecting_endpoint :
    postConnecting s t x y m ≫ endpoint (s.post m) (t.post m) x' y' =
      endpoint s t x y ≫ jointMap s t m :=
  map_toJoint _ _ _ _ _ _ (postSide s m) (postSide t m) (postMiddle m b)
    (postSide_missing s m).symm (postSide_missing t m).symm

theorem postConnecting_trace {K : SSet.{v}} (a : K ⟶ connecting s t x y) :
    (cylinderMappingFiberHomEquiv _ _ ((a ≫ postConnecting s t x y m) ≫
      trace (s.post m) (t.post m) x' y')).val =
    (cylinderMappingFiberHomEquiv _ _ (a ≫ trace s t x y)).val ≫ postMiddle m b :=
  map_toPath _ _ _ _ _ _ (postSide s m) (postSide t m) (postMiddle m b)
    (postSide_missing s m).symm (postSide_missing t m).symm a

theorem postConnecting_inverse [Q.Quasicategory] [R.Quasicategory]
    (hm : categoricalEquivalences m) : HasSimplicialHomotopyInverse (postConnecting s t x y m) := by
  obtain ⟨hc, _, h, _⟩ := path_span s t x y
  obtain ⟨hc', _, h', _⟩ := path_span (s.post m) (t.post m) x' y'
  let := kan_joint s t
  let := kan_joint (s.post m) (t.post m)
  apply (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).mp
  apply categoricalEquivalences.of_postcomp _ _
    ((categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).mpr h')
  rw [postConnecting_endpoint]
  exact categoricalEquivalences.comp_mem _ _
    ((categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).mpr h)
    ((categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).mpr
      (hasSimplicialHomotopyInverse_jointMap s t m hm))

/-- Postcomposition on paths, with the endpoints written as images of the two
original 013 faces. The equations in postSide_missing identify those endpoints
with the 013 faces of the two postcomposed tetrahedra. -/
theorem postPaths_inverse [Q.Quasicategory] [R.Quasicategory]
    (hm : categoricalEquivalences m) :
    HasSimplicialHomotopyInverse
      (cylinderMappingFiberMap (postMiddle m b) ((missing s).app _ x) ((missing t).app _ y)) := by
  let := kan_middle b
  let := kan_middle (b ≫ m)
  apply hasSimplicialHomotopyInverse_cylinderMappingFiberMap
  exact (categoricalEquivalences_iff_hasSimplicialHomotopyInverse_of_kan _).mpr
    (changeTarget_inverse m (boundary 2).ι _ _ (point_post b m) hm)

end

end LeanFormalizations.Quasicategories.JointTetrahedron

namespace LeanFormalizations.InfinityCosmos.AdjunctionTriangles

open HomotopyTwoCategory Quasicategories PrescribedTriangle JointTetrahedron

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

section General

variable {X Y : C} (f : of X ⟶ of Y) (g : of Y ⟶ of X)
  (η : (sHom X X).Edge (homEquiv' X X (𝟙 (of X))) (homEquiv' X X (f ≫ g)))
  (ε : (sHom Y Y).Edge (homEquiv' Y Y (g ≫ f)) (homEquiv' Y Y (𝟙 (of Y))))
  (α : RightFiller f g η ε) (β : LeftFiller f g η ε)

local notation "O" => omega f g η ε α
local notation "T" => tau f g η ε β

/-- For any two triangle witnesses, take any individual horn fillers.
The triple (μ, ω, τ) varies over the joint space on the left. The space on
the right fixes only the endpoints of the path in the relative triangle space. -/
theorem tetrahedra_paths [Quasicategory (sHom Y Y)] :
    Nonempty ((extensions O) _⦋0⦌) ∧ Nonempty ((extensions T) _⦋0⦌) ∧
    ∀ (x : (extensions O) _⦋0⦌) (y : (extensions T) _⦋0⦌),
      (connecting O T x y).KanComplex ∧ (paths O T x y).KanComplex ∧
      HasSimplicialHomotopyInverse (endpoint O T x y : _ ⟶ tetrahedra f g η ε α β) ∧
      HasSimplicialHomotopyInverse (JointTetrahedron.trace O T x y :
        _ ⟶ cylinderMappingFiber ((missing O).app _ x) ((missing T).app _ y)) :=
  ⟨nonempty_extensions O, nonempty_extensions T, fun x y ↦ path_span O T x y⟩

end General

namespace Identity

variable (X : C)
  (α : RightFiller (𝟙 (of X)) (𝟙 (of X)) (unit X) (counit X))
  (β : LeftFiller (𝟙 (of X)) (𝟙 (of X)) (unit X) (counit X))

local notation "i" => 𝟙 (of X)
local notation "O" => omega i i (unit X) (counit X) α
local notation "T" => tau i i (unit X) (counit X) β
local notation "B" => rim (doubleWhisker i i (unit X)) (counitDiagonal i i (counit X)) (counit X)

/-- On the identity, the path really runs from α to β with their full boundary fixed. -/
theorem triangle_paths [Quasicategory (sHom X X)] :
    ∃ (x : (extensions O) _⦋0⦌) (y : (extensions T) _⦋0⦌),
      yonedaEquiv.symm ((missing O).app _ x) ≫ triangle B =
        point _ _ (yonedaEquiv.symm α.simplex) ∧
      yonedaEquiv.symm ((missing T).app _ y) ≫ triangle B =
        point _ _ (yonedaEquiv.symm β.simplex) ∧
      HasSimplicialHomotopyInverse (endpoint O T x y) ∧
      HasSimplicialHomotopyInverse (JointTetrahedron.trace O T x y) := by
  obtain ⟨x, hx⟩ := rightVertex X α
  obtain ⟨y, hy⟩ := leftVertex X β
  exact ⟨x, y, hx, hy, (path_span O T x y).2.2⟩

end Identity

end

end LeanFormalizations.InfinityCosmos.AdjunctionTriangles
