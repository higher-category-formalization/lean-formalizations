module

public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
public import Mathlib.CategoryTheory.Whiskering

/-!
# Reedy matching objects for simplicial spaces

The horizontal limit of a simplicial space weighted by a simplicial set is
computed by natural transformations in each vertical degree. Restriction from
a standard simplex to its boundary gives the matching map in Riehl–Verity,
*Elements of ∞-Category Theory* (2022), Definition E.2.1(i).
-/

@[expose] public section

open CategoryTheory Functor Limits Opposite HomotopicalAlgebra
open SSet.modelCategoryQuillen
open scoped Simplicial

universe u

namespace LeanFormalizations.CompleteSegalSpaces

variable (X : SimplicialObject SSet.{u})

/-- The horizontal simplicial set of vertical `d`-simplices of a simplicial space. -/
abbrev horizontalColumn (d : SimplexCategoryᵒᵖ) : SSet.{u} :=
  X ⋙ (evaluation SimplexCategoryᵒᵖ (Type u)).obj d

/-- The simplicial weighted limit with horizontal weight `K`. Its simplices in vertical
degree `d` are maps from `K` into the horizontal simplicial set of vertical `d`-simplices of `X`. -/
def horizontalWeightedLimit (K : SSet.{u}) : SSet.{u} where
  obj d := K ⟶ horizontalColumn X d
  map α := ↾fun a ↦ a ≫ whiskerLeft X ((evaluation SimplexCategoryᵒᵖ (Type u)).map α)
  map_id d := by
    apply ConcreteCategory.hom_ext
    intro a
    change a ≫ whiskerLeft X ((evaluation SimplexCategoryᵒᵖ (Type u)).map (𝟙 d)) = a
    simp
  map_comp α β := by
    apply ConcreteCategory.hom_ext
    intro a
    change a ≫ whiskerLeft X ((evaluation SimplexCategoryᵒᵖ (Type u)).map (α ≫ β)) =
      (a ≫ whiskerLeft X ((evaluation SimplexCategoryᵒᵖ (Type u)).map α)) ≫
        whiskerLeft X ((evaluation SimplexCategoryᵒᵖ (Type u)).map β)
    simp

/-- A map of simplicial spaces acts on a horizontal weighted limit by postcomposition. -/
def horizontalWeightedLimitMap {X Y : SimplicialObject SSet.{u}} (f : X ⟶ Y) (K : SSet.{u}) :
    horizontalWeightedLimit X K ⟶ horizontalWeightedLimit Y K where
  app d := ↾fun a ↦ a ≫ whiskerRight f ((evaluation SimplexCategoryᵒᵖ (Type u)).obj d)
  naturality d e α := by
    apply ConcreteCategory.hom_ext
    intro a
    let E := evaluation SimplexCategoryᵒᵖ (Type u)
    have h : whiskerLeft X (E.map α) ≫ whiskerRight f (E.obj e) =
        whiskerRight f (E.obj d) ≫ whiskerLeft Y (E.map α) := by
      apply NatTrans.ext
      funext k
      exact ((E.map α).naturality (f.app k)).symm
    change (a ≫ whiskerLeft X (E.map α)) ≫ whiskerRight f (E.obj e) =
      (a ≫ whiskerRight f (E.obj d)) ≫ whiskerLeft Y (E.map α)
    exact (Category.assoc _ _ _).trans ((congrArg (a ≫ ·) h).trans (Category.assoc _ _ _).symm)

/-- A map of horizontal weights induces restriction on the weighted limits. -/
def horizontalRestriction {K L : SSet.{u}} (i : K ⟶ L) :
    horizontalWeightedLimit X L ⟶ horizontalWeightedLimit X K where
  app _ := ↾fun a ↦ i ≫ a
  naturality _ _ α := by
    apply ConcreteCategory.hom_ext
    intro a
    exact (Category.assoc i a
      (whiskerLeft X ((evaluation SimplexCategoryᵒᵖ (Type u)).map α))).symm

/-- Weighting by a standard simplex recovers a level of the simplicial space. -/
def horizontalWeightedLimitStdSimplex (n : ℕ) :
    horizontalWeightedLimit X Δ[n] ≅ X.obj (op ⦋n⦌) :=
  NatIso.ofComponents (fun _ ↦ SSet.yonedaEquiv.toIso) (fun α ↦ by
    apply ConcreteCategory.hom_ext
    intro a
    exact SSet.yonedaEquiv_comp a
      (whiskerLeft X ((evaluation SimplexCategoryᵒᵖ (Type u)).map α)))

/-- Evaluation at the identity simplex commutes with a map of simplicial spaces. -/
theorem horizontalWeightedLimitStdSimplex_natural {X Y : SimplicialObject SSet.{u}}
    (f : X ⟶ Y) (n : ℕ) :
    horizontalWeightedLimitMap f Δ[n] ≫ (horizontalWeightedLimitStdSimplex Y n).hom =
      (horizontalWeightedLimitStdSimplex X n).hom ≫ f.app (op ⦋n⦌) := by
  ext d a
  exact SSet.yonedaEquiv_comp a
    (whiskerRight f ((evaluation SimplexCategoryᵒᵖ (Type u)).obj d))

/-- The Reedy matching object in horizontal degree `n`. -/
abbrev matchingObject (n : ℕ) : SSet.{u} :=
  horizontalWeightedLimit X ∂Δ[n]

/-- The matching map restricts from the horizontal simplex to its boundary. -/
def matchingMap (n : ℕ) : X.obj (op ⦋n⦌) ⟶ matchingObject X n :=
  (horizontalWeightedLimitStdSimplex X n).inv ≫ horizontalRestriction X ∂Δ[n].ι

/-- Restricting a horizontal simplex to its boundary commutes with a map of simplicial spaces. -/
theorem matchingMap_natural {X Y : SimplicialObject SSet.{u}} (f : X ⟶ Y) (n : ℕ) :
    matchingMap X n ≫ horizontalWeightedLimitMap f ∂Δ[n] =
      f.app (op ⦋n⦌) ≫ matchingMap Y n := by
  have h : horizontalRestriction X ∂Δ[n].ι ≫ horizontalWeightedLimitMap f ∂Δ[n] =
      horizontalWeightedLimitMap f Δ[n] ≫ horizontalRestriction Y ∂Δ[n].ι := by
    ext d a
    exact Category.assoc _ _ _
  have he := horizontalWeightedLimitStdSimplex_natural f n
  rw [← cancel_epi (horizontalWeightedLimitStdSimplex X n).hom]
  simp only [matchingMap, Category.assoc, h, ← reassoc_of% he, Iso.hom_inv_id_assoc]

/-- The relative Reedy matching object consists of a boundary in the source and a simplex
in the target whose restrictions agree in the target. -/
noncomputable abbrev relativeMatchingObject {X Y : SimplicialObject SSet.{u}}
    (f : X ⟶ Y) (n : ℕ) : SSet.{u} :=
  pullback (horizontalWeightedLimitMap f ∂Δ[n]) (matchingMap Y n)

/-- The relative Reedy matching map takes the boundary of a simplex and its image under `f`. -/
noncomputable def relativeMatchingMap {X Y : SimplicialObject SSet.{u}} (f : X ⟶ Y) (n : ℕ) :
    X.obj (op ⦋n⦌) ⟶ relativeMatchingObject f n :=
  pullback.lift (matchingMap X n) (f.app (op ⦋n⦌)) (matchingMap_natural f n)

/-- A Reedy fibration of simplicial spaces has Kan fibrations as its relative matching maps. -/
def IsReedyFibration {X Y : SimplicialObject SSet.{u}} (f : X ⟶ Y) : Prop :=
  ∀ n, Fibration (relativeMatchingMap f n)

/-- A trivial Reedy fibration has the right lifting property against every
simplicial monomorphism on each relative matching map. -/
def IsReedyTrivialFibration {X Y : SimplicialObject SSet.{u}} (f : X ⟶ Y) : Prop :=
  ∀ n, (MorphismProperty.monomorphisms SSet).rlp (relativeMatchingMap f n)

/-- Reedy fibrancy means that each matching map is a Kan fibration of simplicial sets. -/
def IsReedyFibrant : Prop :=
  ∀ n, Fibration (matchingMap X n)

/-- The boundary of the horizontal zero-simplex is initial. -/
def initialBoundaryZero : IsInitial (∂Δ[0] : SSet.{u}) := by
  rw [SSet.boundary_zero]
  exact SSet.Subcomplex.isInitialBot

/-- In degree zero the boundary weight is empty, so the matching object is terminal. -/
def matchingObjectZeroTerminal : IsTerminal (matchingObject X 0) := by
  have (d : SimplexCategoryᵒᵖ) : Subsingleton ((matchingObject X 0).obj d) :=
    ⟨fun f g ↦ initialBoundaryZero.hom_ext f g⟩
  refine IsTerminal.ofUniqueHom (fun Y ↦ ?_) (fun Y f ↦ ?_)
  · exact
      { app := fun d ↦ ↾fun _ ↦ initialBoundaryZero.to (horizontalColumn X d)
        naturality := fun _ _ _ ↦ by ext a; exact Subsingleton.elim _ _ }
  · ext d a
    exact Subsingleton.elim _ _

/-- The object space of a Reedy-fibrant simplicial space is a Kan complex. -/
theorem IsReedyFibrant.kanComplex_objZero (hX : IsReedyFibrant X) :
    SSet.KanComplex (X.obj (op ⦋0⦌)) :=
  (isFibrant_iff_of_isTerminal (matchingMap X 0) (matchingObjectZeroTerminal X)).2 (hX 0)

end LeanFormalizations.CompleteSegalSpaces
