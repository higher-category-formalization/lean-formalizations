module

public import LeanFormalizations.InfinityCosmos.FiberedArrowRepresentatives
public import LeanFormalizations.Quasicategories.ComponentSubcomplex

/-!
# Eligible representatives of adjunction units and counits

Fix two opposite 1-cells in a simplicial category. The full subcomplex of
their strict unit (respectively, counit) mapping space on the representatives
which serve as the unit (respectively, counit) of some adjunction is a union of
components. A simplicial family lands in it exactly when each vertex is
eligible. Each construction uses the quasicategory hypothesis on its own
endomorphism hom.

See [Coherent extensions and their fibers, §1][adjunction-lifts],
[Cosmological functoriality, §4][cosmos], and
[Riehl–Verity, *Elements of ∞-Category Theory*, Exercise 3.2.i][elements].

[adjunction-lifts]: https://github.com/higher-category-formalization/directed-type-theory/blob/d63a8dfb6a436b5d542b22ddfd3334722b48b9c6/okf/phase2/06-adjunction/adjunction-lifts.md#L10-L30
[cosmos]: https://github.com/higher-category-formalization/directed-type-theory/blob/71ea4d7bdad1fb94a9161ef610d7b3c77338e68b/okf/phase2/07-cosmos/cosmos.md#L62-L68
[elements]: https://math.jhu.edu/~eriehl/elements.pdf#page=86
-/

@[expose] public section

open CategoryTheory Enriched HomotopicalAlgebra SimplicialCategory SSet
open scoped Bicategory Simplicial SSet.modelCategoryQuillen

universe v u

namespace LeanFormalizations.InfinityCosmos

open HomotopyTwoCategory Quasicategories

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

/-- Components of the strict mapping fiber are native 2-cells between its endpoints. -/
def cylinderMappingFiberTwoCellEquiv {X Y : C} [Quasicategory (sHom X Y)]
    (a b : of X ⟶ of Y) :
    π₀ (cylinderMappingFiber (homEquiv' X Y a) (homEquiv' X Y b)) ≃ (a ⟶ b) :=
  (cylinderMappingFiberComponentsEquiv _ _).trans twoCellEquiv.symm

/-- The equivalence interprets the edge represented by a vertex of the strict fiber. -/
@[simp]
theorem cylinderMappingFiberTwoCellEquiv_mk {X Y : C} [Quasicategory (sHom X Y)]
    {a b : of X ⟶ of Y}
    (w : (cylinderMappingFiber (homEquiv' X Y a) (homEquiv' X Y b)) _⦋0⦌) :
    cylinderMappingFiberTwoCellEquiv a b (π₀.mk w) =
      edgeTwoCell (cylinderMappingFiberVertexEquiv _ _ w) := by
  simp only [cylinderMappingFiberTwoCellEquiv, Equiv.trans_apply,
    cylinderMappingFiberComponentsEquiv_mk, edgeTwoCell]

/-- The equivalence sends an edge component to its represented 2-cell. -/
@[simp]
theorem cylinderMappingFiberTwoCellEquiv_edgeComponent {X Y : C} [Quasicategory (sHom X Y)]
    {a b : of X ⟶ of Y} (e : (sHom X Y).Edge (homEquiv' X Y a) (homEquiv' X Y b)) :
    cylinderMappingFiberTwoCellEquiv a b (edgeComponent e) = edgeTwoCell e := by
  simp only [edgeComponent, cylinderMappingFiberTwoCellEquiv_mk, Equiv.apply_symm_apply]

variable {X Y : C} (f : of X ⟶ of Y) (g : of Y ⟶ of X)

local notation "unitSrc" => homEquiv' X X (𝟙 (of X))
local notation "unitTgt" => homEquiv' X X (f ≫ g)
local notation "counitSrc" => homEquiv' Y Y (g ≫ f)
local notation "counitTgt" => homEquiv' Y Y (𝟙 (of Y))

/-- The strict mapping fiber for candidate units on the given 1-cells. -/
abbrev unitMappingFiber : SSet.{v} := cylinderMappingFiber unitSrc unitTgt

/-- The strict mapping fiber for candidate counits on the given 1-cells. -/
abbrev counitMappingFiber : SSet.{v} := cylinderMappingFiber counitSrc counitTgt

section Unit

variable [Quasicategory (sHom X X)]

/-- Components of the strict unit mapping fiber correspond to native candidate units. -/
def unitMappingComponentsEquiv : π₀ (unitMappingFiber f g) ≃ (𝟙 (of X) ⟶ f ≫ g) :=
  cylinderMappingFiberTwoCellEquiv (𝟙 (of X)) (f ≫ g)

/-- A unit edge determines the corresponding native 2-cell under the component equivalence. -/
@[simp]
theorem unitMappingComponentsEquiv_edgeComponent (e : (sHom X X).Edge unitSrc unitTgt) :
    unitMappingComponentsEquiv f g (edgeComponent e) = edgeTwoCell e :=
  cylinderMappingFiberTwoCellEquiv_edgeComponent e

/-- The union of components whose native 2-cells serve as the unit of some
adjunction on the given 1-cells. -/
def eligibleUnitRepresentatives : (unitMappingFiber f g).Subcomplex :=
  componentSubcomplex fun c ↦ ∃ adj : Bicategory.Adjunction f g,
    adj.unit = unitMappingComponentsEquiv f g c

/-- A representative belongs to the eligible unit subcomplex exactly when its
native 2-cell is the unit of some adjunction on the given 1-cells. -/
theorem mem_eligibleUnitRepresentatives_iff (e : (sHom X X).Edge unitSrc unitTgt) :
    (cylinderMappingFiberVertexEquiv unitSrc unitTgt).symm e ∈
        (eligibleUnitRepresentatives f g).obj (Opposite.op ⦋0⦌) ↔
      ∃ adj : Bicategory.Adjunction f g, adj.unit = edgeTwoCell e := by
  rw [eligibleUnitRepresentatives, mem_componentSubcomplex_obj_zero]
  change (∃ adj : Bicategory.Adjunction f g,
    adj.unit = unitMappingComponentsEquiv f g (edgeComponent e)) ↔ _
  rw [unitMappingComponentsEquiv_edgeComponent]

/-- A parameter map into the strict unit fiber factors through the eligible subcomplex
exactly when each of its image vertices represents an eligible unit. -/
theorem factors_eligibleUnitRepresentatives_iff {T : SSet.{v}} (m : T ⟶ unitMappingFiber f g) :
    (∃ l : T ⟶ (eligibleUnitRepresentatives f g : SSet.{v}),
      l ≫ (eligibleUnitRepresentatives f g).ι = m) ↔
        ∀ t : T _⦋0⦌, ∃ adj : Bicategory.Adjunction f g, adj.unit =
          edgeTwoCell (cylinderMappingFiberVertexEquiv unitSrc unitTgt (m.app _ t)) := by
  rw [eligibleUnitRepresentatives, factors_componentSubcomplex_iff]
  apply forall_congr'
  intro t
  have h : unitMappingComponentsEquiv f g (π₀.mk (m.app _ t)) =
      edgeTwoCell (cylinderMappingFiberVertexEquiv unitSrc unitTgt (m.app _ t)) :=
    cylinderMappingFiberTwoCellEquiv_mk (m.app _ t)
  rw [h]

/-- The eligible unit inclusion is a Kan fibration. -/
theorem eligibleUnitRepresentatives_fibration : Fibration (eligibleUnitRepresentatives f g).ι :=
  componentSubcomplex_fibration _

/-- The eligible unit space is Kan. -/
theorem eligibleUnitRepresentatives_kanComplex :
    KanComplex (eligibleUnitRepresentatives f g : SSet.{v}) := by
  let : KanComplex (unitMappingFiber f g) := cylinderMappingFiber_kanComplex _ _
  exact componentSubcomplex_kanComplex _

/-- The unit inclusion induces an injection on components. -/
theorem eligibleUnitRepresentatives_mapπ₀_injective :
    Function.Injective (mapπ₀ (eligibleUnitRepresentatives f g).ι) :=
  componentSubcomplex_mapπ₀_injective _

/-- A component of the strict unit fiber lies in the image of the eligible unit
subcomplex exactly when the corresponding native cell serves as a unit. -/
theorem eligibleUnitRepresentatives_mem_range_mapπ₀_iff (c : π₀ (unitMappingFiber f g)) :
    c ∈ Set.range (mapπ₀ (eligibleUnitRepresentatives f g).ι) ↔
      ∃ adj : Bicategory.Adjunction f g, adj.unit = unitMappingComponentsEquiv f g c :=
  componentSubcomplex_mem_range_mapπ₀_iff _ c

/-- The components of the eligible unit subcomplex identify with the eligible native units. -/
def eligibleUnitComponentsEquiv :
    π₀ (eligibleUnitRepresentatives f g : SSet.{v}) ≃
      { η : 𝟙 (of X) ⟶ f ≫ g // ∃ adj : Bicategory.Adjunction f g, adj.unit = η } :=
  (componentSubcomplexComponentsEquiv _).trans
    ((unitMappingComponentsEquiv f g).subtypeEquivOfSubtype
      (p := fun cell ↦ ∃ adj : Bicategory.Adjunction f g, adj.unit = cell))

/-- The eligible unit component equivalence uses the inclusion into the strict fiber. -/
@[simp]
theorem eligibleUnitComponentsEquiv_val (c : π₀ (eligibleUnitRepresentatives f g : SSet.{v})) :
    (eligibleUnitComponentsEquiv f g c).val =
      unitMappingComponentsEquiv f g (mapπ₀ (eligibleUnitRepresentatives f g).ι c) :=
  rfl

end Unit

section Counit

variable [Quasicategory (sHom Y Y)]

/-- Components of the strict counit mapping fiber correspond to native candidate counits. -/
def counitMappingComponentsEquiv : π₀ (counitMappingFiber f g) ≃ (g ≫ f ⟶ 𝟙 (of Y)) :=
  cylinderMappingFiberTwoCellEquiv (g ≫ f) (𝟙 (of Y))

/-- A counit edge determines the corresponding native 2-cell under the component equivalence. -/
@[simp]
theorem counitMappingComponentsEquiv_edgeComponent (e : (sHom Y Y).Edge counitSrc counitTgt) :
    counitMappingComponentsEquiv f g (edgeComponent e) = edgeTwoCell e :=
  cylinderMappingFiberTwoCellEquiv_edgeComponent e

/-- The union of components whose native 2-cells serve as the counit of some
adjunction on the given 1-cells. -/
def eligibleCounitRepresentatives : (counitMappingFiber f g).Subcomplex :=
  componentSubcomplex fun c ↦ ∃ adj : Bicategory.Adjunction f g,
    adj.counit = counitMappingComponentsEquiv f g c

/-- A representative belongs to the eligible counit subcomplex exactly when its
native 2-cell is the counit of some adjunction on the given 1-cells. -/
theorem mem_eligibleCounitRepresentatives_iff (e : (sHom Y Y).Edge counitSrc counitTgt) :
    (cylinderMappingFiberVertexEquiv counitSrc counitTgt).symm e ∈
        (eligibleCounitRepresentatives f g).obj (Opposite.op ⦋0⦌) ↔
      ∃ adj : Bicategory.Adjunction f g, adj.counit = edgeTwoCell e := by
  rw [eligibleCounitRepresentatives, mem_componentSubcomplex_obj_zero]
  change (∃ adj : Bicategory.Adjunction f g,
    adj.counit = counitMappingComponentsEquiv f g (edgeComponent e)) ↔ _
  rw [counitMappingComponentsEquiv_edgeComponent]

/-- A parameter map into the strict counit fiber factors through the eligible subcomplex
exactly when each of its image vertices represents an eligible counit. -/
theorem factors_eligibleCounitRepresentatives_iff {T : SSet.{v}} (m : T ⟶ counitMappingFiber f g) :
    (∃ l : T ⟶ (eligibleCounitRepresentatives f g : SSet.{v}),
      l ≫ (eligibleCounitRepresentatives f g).ι = m) ↔
        ∀ t : T _⦋0⦌, ∃ adj : Bicategory.Adjunction f g, adj.counit =
          edgeTwoCell (cylinderMappingFiberVertexEquiv counitSrc counitTgt (m.app _ t)) := by
  rw [eligibleCounitRepresentatives, factors_componentSubcomplex_iff]
  apply forall_congr'
  intro t
  have h : counitMappingComponentsEquiv f g (π₀.mk (m.app _ t)) =
      edgeTwoCell (cylinderMappingFiberVertexEquiv counitSrc counitTgt (m.app _ t)) :=
    cylinderMappingFiberTwoCellEquiv_mk (m.app _ t)
  rw [h]

/-- The eligible counit inclusion is a Kan fibration. -/
theorem eligibleCounitRepresentatives_fibration : Fibration (eligibleCounitRepresentatives f g).ι :=
  componentSubcomplex_fibration _

/-- The eligible counit space is Kan. -/
theorem eligibleCounitRepresentatives_kanComplex :
    KanComplex (eligibleCounitRepresentatives f g : SSet.{v}) := by
  let : KanComplex (counitMappingFiber f g) := cylinderMappingFiber_kanComplex _ _
  exact componentSubcomplex_kanComplex _

/-- The counit inclusion induces an injection on components. -/
theorem eligibleCounitRepresentatives_mapπ₀_injective :
    Function.Injective (mapπ₀ (eligibleCounitRepresentatives f g).ι) :=
  componentSubcomplex_mapπ₀_injective _

/-- A component of the strict counit fiber lies in the image of the eligible counit
subcomplex exactly when the corresponding native cell serves as a counit. -/
theorem eligibleCounitRepresentatives_mem_range_mapπ₀_iff (c : π₀ (counitMappingFiber f g)) :
    c ∈ Set.range (mapπ₀ (eligibleCounitRepresentatives f g).ι) ↔
      ∃ adj : Bicategory.Adjunction f g, adj.counit = counitMappingComponentsEquiv f g c :=
  componentSubcomplex_mem_range_mapπ₀_iff _ c

/-- The components of the eligible counit subcomplex identify with the eligible native counits. -/
def eligibleCounitComponentsEquiv :
    π₀ (eligibleCounitRepresentatives f g : SSet.{v}) ≃
      { ε : g ≫ f ⟶ 𝟙 (of Y) // ∃ adj : Bicategory.Adjunction f g, adj.counit = ε } :=
  (componentSubcomplexComponentsEquiv _).trans
    ((counitMappingComponentsEquiv f g).subtypeEquivOfSubtype
      (p := fun cell ↦ ∃ adj : Bicategory.Adjunction f g, adj.counit = cell))

/-- The eligible counit component equivalence uses the inclusion into the strict fiber. -/
@[simp]
theorem eligibleCounitComponentsEquiv_val (c : π₀ (eligibleCounitRepresentatives f g : SSet.{v})) :
    (eligibleCounitComponentsEquiv f g c).val =
      counitMappingComponentsEquiv f g (mapπ₀ (eligibleCounitRepresentatives f g).ι c) :=
  rfl

end Counit

end

end LeanFormalizations.InfinityCosmos
