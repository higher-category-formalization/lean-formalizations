module

public import LeanFormalizations.InfinityCosmos.PrescribedAdjunctionFillers
public import LeanFormalizations.InfinityCosmos.PrescribedTriangleSpaces

/-!
# Spaces of choices of the two adjunction triangles

Fix the two arrows and the actual unit and counit edges in the homs.
Each triangle of Riehl–Verity, *Elements*, Definition 2.1.1 has a prescribed
boundary, including its degenerate long edge. The two spaces below keep the
choices of the two 2-simplices independently. They impose no higher coherence.
-/

public section

open CategoryTheory SimplicialCategory SSet MonoidalCategory
open scoped Simplicial Bicategory

universe v u w

namespace LeanFormalizations.InfinityCosmos.AdjunctionTriangles

open HomotopyTwoCategory Quasicategories PrescribedTriangle

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {X Y Z : C}

local notation "V" => SimplicialCategory.homEquiv'

variable (f : of X ⟶ of Y) (g : of Y ⟶ of X)
  (η : (sHom X X).Edge (V X X (𝟙 (of X))) (V X X (f ≫ g)))
  (ε : (sHom Y Y).Edge (V Y Y (g ≫ f)) (V Y Y (𝟙 (of Y))))

/-- Fiber for the triangle based at f. -/
@[expose]
def leftSpace : SSet.{v} := space (leftFirst f g η) (leftSecond f g ε) (Edge.id (V X Y f))

/-- Fiber for the triangle based at g. -/
@[expose]
def rightSpace : SSet.{v} := space (rightFirst f g η) (rightSecond f g ε) (Edge.id (V Y X g))

/-- Project to the full left triangle in the core of the diagram category. -/
@[expose]
def leftDiagram : leftSpace f g η ε ⟶ extensionCore Δ[2] (sHom X Y) :=
  PrescribedTriangle.forget (leftFirst f g η) (leftSecond f g ε) _

/-- Project to the full right triangle in the core of the diagram category. -/
@[expose]
def rightDiagram : rightSpace f g η ε ⟶ extensionCore Δ[2] (sHom Y X) :=
  PrescribedTriangle.forget (rightFirst f g η) (rightSecond f g ε) _

/-- Exact vertex dictionary at f. -/
def leftVertexEquiv : LeftFiller f g η ε ≃ (leftSpace f g η ε) _⦋0⦌ :=
  vertexEquiv (leftFirst f g η) (leftSecond f g ε) (Edge.id (V X Y f))

/-- Exact vertex dictionary at g. -/
def rightVertexEquiv : RightFiller f g η ε ≃ (rightSpace f g η ε) _⦋0⦌ :=
  vertexEquiv (rightFirst f g η) (rightSecond f g ε) (Edge.id (V Y X g))

/-- The left vertex dictionary retains the actual full 2-simplex. -/
theorem leftVertexEquiv_diagram (s : LeftFiller f g η ε) :
    (leftDiagram f g η ε ≫ (equivalenceCore ((ihom Δ[2]).obj (sHom X Y))).ι).app _
        (leftVertexEquiv f g η ε s) =
      functionSpaceVertexEquiv _ _ (yonedaEquiv.symm (Edge.CompStruct.simplex s)) :=
  vertexEquiv_forget (leftFirst f g η) (leftSecond f g ε) (Edge.id (V X Y f)) s

/-- The right vertex dictionary retains the actual full 2-simplex. -/
theorem rightVertexEquiv_diagram (s : RightFiller f g η ε) :
    (rightDiagram f g η ε ≫ (equivalenceCore ((ihom Δ[2]).obj (sHom Y X))).ι).app _
        (rightVertexEquiv f g η ε s) =
      functionSpaceVertexEquiv _ _ (yonedaEquiv.symm (Edge.CompStruct.simplex s)) :=
  vertexEquiv_forget (rightFirst f g η) (rightSecond f g ε) (Edge.id (V Y X g)) s

theorem kanComplex_leftSpace [Quasicategory (sHom X Y)] : (leftSpace f g η ε).KanComplex :=
  kanComplex_space (leftFirst f g η) (leftSecond f g ε) (Edge.id (V X Y f))

theorem kanComplex_rightSpace [Quasicategory (sHom Y X)] : (rightSpace f g η ε).KanComplex :=
  kanComplex_space (rightFirst f g η) (rightSecond f g ε) (Edge.id (V Y X g))

/-- The simultaneous space has a vertex exactly when the prescribed edges
represent one adjunction. The fibers need not come with chosen basepoints. -/
theorem nonempty_pair_iff [Quasicategory (sHom X Y)] [Quasicategory (sHom Y X)] :
    (leftSpace f g η ε ⊗ rightSpace f g η ε).Nonempty ↔
      ∃ a : Bicategory.Adjunction f g, a.unit = edgeTwoCell η ∧ a.counit = edgeTwoCell ε := by
  rw [exists_adjunction_iff]
  exact (Equiv.prodCongr (leftVertexEquiv f g η ε) (rightVertexEquiv f g η ε)).nonempty_congr.symm

variable {D : Type w} [Category.{v} D] [SimplicialCategory D]
  (F : EnrichedFunctor SSet.{v} C D)

/-- The image of a 1-cell in the target homotopy 2-category. -/
abbrev imageArrow (a : of X ⟶ of Y) : of (F.obj X) ⟶ of (F.obj Y) := (mapHom F X Y).obj a

local notation "Ff" => imageArrow F f
local notation "Fg" => imageArrow F g

private theorem vertex (a : of X ⟶ of Y) :
    (F.map X Y).app _ (V X Y a) = V (F.obj X) (F.obj Y) (imageArrow F a) :=
  congrArg HomotopyCategory.objEquiv (homFunctor_obj_map F a).symm

private theorem vertexId (A : C) :
    (F.map A A).app _ (V A A (𝟙 (of A))) = V (F.obj A) (F.obj A) (𝟙 (of (F.obj A))) :=
  (vertex F _).trans (congrArg (V _ _) ((mapEnriched F).map_id (of A)))

private theorem vertexComp :
    (F.map X X).app _ (V X X (f ≫ g)) = V (F.obj X) (F.obj X) (Ff ≫ Fg) :=
  (vertex F _).trans (congrArg (V _ _) (mapHom_obj_comp F f g))

/-- Postcomposition with the actual identity and composite endpoints. -/
def imageUnit : (sHom (F.obj X) (F.obj X)).Edge
    (V _ _ (𝟙 (of (F.obj X)))) (V (F.obj X) (F.obj X) (Ff ≫ Fg)) :=
  (η.map (F.map X X)).ofEq (vertexId F X) (vertexComp f g F)

/-- Postcomposition with the actual composite and identity endpoints. -/
def imageCounit : (sHom (F.obj Y) (F.obj Y)).Edge
    (V (F.obj Y) (F.obj Y) (Fg ≫ Ff)) (V _ _ (𝟙 (of (F.obj Y)))) :=
  (ε.map (F.map Y Y)).ofEq (vertexComp g f F) (vertexId F Y)

theorem imageUnit_edge : (imageUnit f g η F).edge = (F.map X X).app _ η.edge := by rfl

theorem imageCounit_edge : (imageCounit f g ε F).edge = (F.map Y Y).app _ ε.edge := by rfl

local notation "η'" => imageUnit f g η F
local notation "ε'" => imageCounit f g ε F

private theorem mapId (a : of X ⟶ of Y) :
    (F.map X Y).app _ (Edge.id (V X Y a)).edge =
      (Edge.id (V (F.obj X) (F.obj Y) (imageArrow F a))).edge := by
  rw [← Edge.map_edge, Edge.map_id, vertex]

private theorem mapComp (a : (sHom X Y) _⦋1⦌) (b : (sHom Y Z) _⦋1⦌) :
    (F.map X Z).app _ ((sHomComp X Y Z).app _ (a, b)) =
      (sHomComp (F.obj X) (F.obj Y) (F.obj Z)).app _
        ((F.map X Y).app _ a, (F.map Y Z).app _ b) :=
  congrArg (fun k ↦ k.app _ (a, b)) (F.map_comp X Y Z)

private theorem leftFirst_map :
    (F.map X Y).app _ (leftFirst f g η).edge = (leftFirst Ff Fg η').edge := by
  change (F.map X Y).app _ (horizontal η (Edge.id (V X Y f))).edge =
    (horizontal η' (Edge.id (V (F.obj X) (F.obj Y) Ff))).edge
  erw [horizontal_edge, horizontal_edge, mapComp, mapId, imageUnit_edge]

private theorem leftSecond_map :
    (F.map X Y).app _ (leftSecond f g ε).edge = (leftSecond Ff Fg ε').edge := by
  change (F.map X Y).app _ (horizontal (Edge.id (V X Y f)) ε).edge =
    (horizontal (Edge.id (V (F.obj X) (F.obj Y) Ff)) ε').edge
  erw [horizontal_edge, horizontal_edge, mapComp, mapId, imageCounit_edge]

private theorem rightFirst_map :
    (F.map Y X).app _ (rightFirst f g η).edge = (rightFirst Ff Fg η').edge := by
  change (F.map Y X).app _ (horizontal (Edge.id (V Y X g)) η).edge =
    (horizontal (Edge.id (V (F.obj Y) (F.obj X) Fg)) η').edge
  erw [horizontal_edge, horizontal_edge, mapComp, mapId, imageUnit_edge]

private theorem rightSecond_map :
    (F.map Y X).app _ (rightSecond f g ε).edge = (rightSecond Ff Fg ε').edge := by
  change (F.map Y X).app _ (horizontal ε (Edge.id (V Y X g))).edge =
    (horizontal ε' (Edge.id (V (F.obj Y) (F.obj X) Fg))).edge
  erw [horizontal_edge, horizontal_edge, mapComp, mapId, imageCounit_edge]

/-- Compare actual choices of the triangle based at f. -/
def leftMap : leftSpace f g η ε ⟶ leftSpace Ff Fg η' ε' :=
  PrescribedTriangle.map (leftFirst f g η) (leftSecond f g ε) (Edge.id (V X Y f))
    (F.map X Y) (leftFirst Ff Fg η') (leftSecond Ff Fg ε') (Edge.id (V (F.obj X) (F.obj Y) Ff))
    (leftFirst_map f g η F) (leftSecond_map f g ε F) (mapId F f)

theorem leftMap_diagram :
    leftMap f g η ε F ≫ leftDiagram Ff Fg η' ε' =
      leftDiagram f g η ε ≫ extensionCorePostcomp Δ[2] (F.map X Y) := by
  unfold leftMap leftDiagram
  exact map_forget _ _ _ _ _ _ _ _ _ _

theorem hasSimplicialHomotopyInverse_leftMap
    [Quasicategory (sHom X Y)] [Quasicategory (sHom (F.obj X) (F.obj Y))]
    (h : categoricalEquivalences (F.map X Y)) :
    HasSimplicialHomotopyInverse (leftMap f g η ε F) := by
  unfold leftMap
  exact hasSimplicialHomotopyInverse_map _ _ _ _ _ _ _ _ _ _ h

/-- Compare actual choices of the triangle based at g. -/
def rightMap : rightSpace f g η ε ⟶ rightSpace Ff Fg η' ε' :=
  PrescribedTriangle.map (rightFirst f g η) (rightSecond f g ε) (Edge.id (V Y X g))
    (F.map Y X) (rightFirst Ff Fg η') (rightSecond Ff Fg ε') (Edge.id (V (F.obj Y) (F.obj X) Fg))
    (rightFirst_map f g η F) (rightSecond_map f g ε F) (mapId F g)

theorem rightMap_diagram :
    rightMap f g η ε F ≫ rightDiagram Ff Fg η' ε' =
      rightDiagram f g η ε ≫ extensionCorePostcomp Δ[2] (F.map Y X) := by
  unfold rightMap rightDiagram
  exact map_forget _ _ _ _ _ _ _ _ _ _

theorem hasSimplicialHomotopyInverse_rightMap
    [Quasicategory (sHom Y X)] [Quasicategory (sHom (F.obj Y) (F.obj X))]
    (h : categoricalEquivalences (F.map Y X)) :
    HasSimplicialHomotopyInverse (rightMap f g η ε F) := by
  unfold rightMap
  exact hasSimplicialHomotopyInverse_map _ _ _ _ _ _ _ _ _ _ h

/-- The product keeps both triangles with the same fixed η and ε. -/
theorem kanComplex_pair [Quasicategory (sHom X Y)] [Quasicategory (sHom Y X)] :
    (leftSpace f g η ε ⊗ rightSpace f g η ε).KanComplex := by
  let := kanComplex_leftSpace f g η ε
  let := kanComplex_rightSpace f g η ε
  exact kanComplex_binaryProduct _ _

/-- Change of model for both independent choices. Only the two cross homs
must be quasicategories and only their two maps must be equivalences. -/
theorem hasSimplicialHomotopyInverse_pairMap
    [Quasicategory (sHom X Y)] [Quasicategory (sHom Y X)]
    [Quasicategory (sHom (F.obj X) (F.obj Y))] [Quasicategory (sHom (F.obj Y) (F.obj X))]
    (h : categoricalEquivalences (F.map X Y)) (k : categoricalEquivalences (F.map Y X)) :
    HasSimplicialHomotopyInverse (leftMap f g η ε F ⊗ₘ rightMap f g η ε F) :=
  hasSimplicialHomotopyInverse_binaryProduct _ _
    (hasSimplicialHomotopyInverse_leftMap f g η ε F h)
    (hasSimplicialHomotopyInverse_rightMap f g η ε F k)

end

end LeanFormalizations.InfinityCosmos.AdjunctionTriangles
