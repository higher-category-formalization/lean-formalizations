module

public import RiehlVerity.InfinityCosmos.WalkingAdjunctionTriangles
public import LeanFormalizations.InfinityCosmos.PrescribedAdjunctionFillers

/-!
# Comparing coherent triangles with the two specified homotopy 2-category fillers

Riehl–Verity, *Elements*, Definition 2.1.1 and *Homotopy coherent adjunctions*,
Example 3.1.11. Indexing the target by the two labels of Adj keeps the four
original homs in their own universe, even when the target is large.
-/

@[expose] public section

open CategoryTheory EnrichedCategory SimplicialCategory SSet Opposite
open scoped Simplicial Bicategory

universe v u

namespace LeanFormalizations.InfinityCosmos.CoherentTriangles

open HomotopyTwoCategory AdjunctionTriangles WalkingAdjunction
open Quasicategories.RightMappingComparison (SCat)

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- Use the actual four simplicial homs. The two labels need not have distinct images. -/
def onLabels (φ : Adj.{v} → C) : SCat.{v} :=
  @EnrichedCat.of SSet.{v} _ _ Adj.{v}
    { Hom := fun x y ↦ sHom (φ x) (φ y)
      id := fun x ↦ eId SSet (φ x)
      comp := fun x y z ↦ eComp SSet (φ x) (φ y) (φ z)
      id_comp := fun x y ↦ e_id_comp SSet (φ x) (φ y)
      comp_id := fun x y ↦ e_comp_id SSet (φ x) (φ y)
      assoc := fun x y z t ↦ e_assoc SSet (φ x) (φ y) (φ z) (φ t) }

/-- Any given pair can be labeled, with the source of the left adjoint at plus. -/
def labels (X Y : C) (s : Adj.{v}) : C :=
  match WalkingAdjunction.objects s with
  | .plus => X
  | .minus => Y

/-- Reindex an enriched functor without changing its action on any hom. -/
def reindex (F : EnrichedFunctor SSet.{v} Adj.{v} C) :
    EnrichedFunctor SSet.{v} Adj.{v} (onLabels F.obj) where
  obj x := x
  map := F.map
  map_id := F.map_id
  map_comp := F.map_comp

local notation "V" => SimplicialCategory.homEquiv'

private theorem vertex_id (X : C) :
    V X X (𝟙 (of X)) = (eId SSet X).app (op ⦋0⦌) PUnit.unit := by
  change (eHomEquiv SSet (𝟙 X)).app _ PUnit.unit = _
  rw [eHomEquiv_id]

private theorem vertex_comp {X Y Z : C} (f : of X ⟶ of Y) (g : of Y ⟶ of Z) :
    V X Z (f ≫ g) = (sHomComp X Y Z).app _ (V X Y f, V Y Z g) :=
  congrArg (HomotopyCategory.objEquiv (X := sHom X Z))
    (CatEnrichedOrdinary.homEquiv_comp f g)

variable (φ : Adj.{v} → C)
variable (f : of (φ high) ⟶ of (φ low)) (g : of (φ low) ⟶ of (φ high))
  (η : (sHom (φ high) (φ high)).Edge
    (V (φ high) (φ high) (𝟙 (of (φ high)))) (V (φ high) (φ high) (f ≫ g)))
  (ε : (sHom (φ low) (φ low)).Edge
    (V (φ low) (φ low) (g ≫ f)) (V (φ low) (φ low) (𝟙 (of (φ low)))))

/-- The prescribed boundary, with only its endpoint proofs transported. -/
def prescribed : Boundary (D := onLabels φ) high low where
  left := V (φ high) (φ low) f
  right := V (φ low) (φ high) g
  η := η.ofEq (by exact vertex_id (φ high)) (by exact vertex_comp f g)
  ε := ε.ofEq (by exact vertex_comp g f) (by exact vertex_id (φ low))

/-- Both presentations have precisely the same pair of underlying 2-simplices. -/
def fillerEquiv : Triangles (prescribed φ f g η ε) ≃
    LeftFiller f g η ε × RightFiller f g η ε where
  toFun p := ⟨Edge.CompStruct.mk p.left
      (p.left₂.trans (horizontal_edge η (Edge.id (V (φ high) (φ low) f))).symm)
      (p.left₀.trans (horizontal_edge (Edge.id (V (φ high) (φ low) f)) ε).symm) p.left₁,
    Edge.CompStruct.mk p.right
      (p.right₂.trans (horizontal_edge (Edge.id (V (φ low) (φ high) g)) η).symm)
      (p.right₀.trans (horizontal_edge ε (Edge.id (V (φ low) (φ high) g))).symm) p.right₁⟩
  invFun p := by
    obtain ⟨l, r⟩ := p
    unfold LeftFiller at l
    unfold RightFiller at r
    exact ⟨l.simplex, r.simplex,
      (l.d₂.trans (horizontal_edge η (Edge.id (V (φ high) (φ low) f)))), l.d₁,
      (l.d₀.trans (horizontal_edge (Edge.id (V (φ high) (φ low) f)) ε)),
      (r.d₂.trans (horizontal_edge (Edge.id (V (φ low) (φ high) g)) η)), r.d₁,
      (r.d₀.trans (horizontal_edge ε (Edge.id (V (φ low) (φ high) g))))⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Every boundary admits this presentation, with the exact representatives retained. -/
theorem exists_prescribed (b : Boundary (D := onLabels φ) high low) :
    ∃ (f : of (φ high) ⟶ of (φ low)) (g : of (φ low) ⟶ of (φ high))
      (η : (sHom (φ high) (φ high)).Edge
        (V (φ high) (φ high) (𝟙 (of (φ high)))) (V (φ high) (φ high) (f ≫ g)))
      (ε : (sHom (φ low) (φ low)).Edge
        (V (φ low) (φ low) (g ≫ f)) (V (φ low) (φ low) (𝟙 (of (φ low))))),
      b = prescribed φ f g η ε := by
  obtain ⟨l, r, e, d⟩ := b
  obtain ⟨f, rfl⟩ := (V (φ high) (φ low)).surjective l
  obtain ⟨g, rfl⟩ := (V (φ low) (φ high)).surjective r
  exact ⟨f, g, e.ofEq (vertex_id _).symm (vertex_comp f g).symm,
    d.ofEq (vertex_comp g f).symm (vertex_id _).symm, rfl⟩

variable [Quasicategory (sHom (φ high) (φ low))] [Quasicategory (sHom (φ low) (φ high))]

/-- For the given representatives, these two triangles detect the two triangle identities. -/
theorem adjunction_iff :
    (∃ a : Bicategory.Adjunction f g, a.unit = edgeTwoCell η ∧ a.counit = edgeTwoCell ε) ↔
      Nonempty (Triangles (prescribed φ f g η ε)) :=
  (exists_adjunction_iff f g η ε).trans (fillerEquiv φ f g η ε).nonempty_congr.symm

/-- Every coherent adjunction yields an adjunction with the indicated unit and counit
classes. No quasicategory hypothesis is needed on either endomorphism space. -/
theorem of_functor (F : EnrichedFunctor SSet.{v} Adj.{v} C)
    [Quasicategory (sHom (F.obj high) (F.obj low))]
    [Quasicategory (sHom (F.obj low) (F.obj high))] :
    ∃ (f : of (F.obj high) ⟶ of (F.obj low)) (g : of (F.obj low) ⟶ of (F.obj high))
      (η : (sHom (F.obj high) (F.obj high)).Edge
        (V (F.obj high) (F.obj high) (𝟙 (of (F.obj high)))) (V (F.obj high) (F.obj high) (f ≫ g)))
      (ε : (sHom (F.obj low) (F.obj low)).Edge
        (V (F.obj low) (F.obj low) (g ≫ f)) (V (F.obj low) (F.obj low) (𝟙 (of (F.obj low))))),
      boundary (reindex F) = prescribed F.obj f g η ε ∧
      ∃ a : Bicategory.Adjunction f g, a.unit = edgeTwoCell η ∧ a.counit = edgeTwoCell ε := by
  obtain ⟨f, g, e, d, h⟩ := exists_prescribed F.obj (boundary (reindex F))
  refine ⟨f, g, e, d, h, (adjunction_iff F.obj f g e d).mpr ?_⟩
  rw [← h]
  exact ⟨triangles (reindex F)⟩

end

end LeanFormalizations.InfinityCosmos.CoherentTriangles
