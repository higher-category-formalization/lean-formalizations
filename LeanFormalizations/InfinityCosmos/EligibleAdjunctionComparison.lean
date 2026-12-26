module

public import LeanFormalizations.InfinityCosmos.EligibleAdjunctionRepresentatives
public import LeanFormalizations.InfinityCosmos.PrescribedAdjunctionEligibility
public import LeanFormalizations.Quasicategories.ComponentSubcomplexComparison

import LeanFormalizations.Quasicategories.CylinderMappingFiberKan

/-!
# Comparing spaces of eligible unit and counit representatives

For two fixed 1-cells, postcomposition on simplicial homs transports the two
strict cylinder fibers. Its effect on components includes the identity and
composition constraints of the induced 2-functor. Local equivalence on the
four homs makes each square of eligible representatives a pullback and each
restricted map a simplicial homotopy equivalence.

These are the two separate spaces in [A2, §1][a2] under the local comparison
of [Phase II 3a I, §4][local]. No compatibility of a pair of independently
eligible cells is asserted.

[a2]: https://github.com/higher-category-formalization/directed-type-theory/blob/d63a8dfb6a436b5d542b22ddfd3334722b48b9c6/okf/phase2/06-adjunction/adjunction-lifts.md#L10-L30
[local]: https://github.com/higher-category-formalization/directed-type-theory/blob/71ea4d7bdad1fb94a9161ef610d7b3c77338e68b/okf/phase2/07-cosmos/cosmos.md#L62-L68
-/

public section

open CategoryTheory Enriched Limits SimplicialCategory SSet
open scoped Bicategory Simplicial

universe v u w

namespace LeanFormalizations.InfinityCosmos

open HomotopyTwoCategory Quasicategories

noncomputable section

section Transport

variable {Q R : SSet.{v}} (m : Q ⟶ R) (x y : Q _⦋0⦌) {x' y' : R _⦋0⦌}
  (p : m.app _ x = x') (q : m.app _ y = y')

private def fiberMapTo : cylinderMappingFiber x y ⟶ cylinderMappingFiber x' y' := by
  subst x' y'
  exact cylinderMappingFiberMap m x y

private theorem fiberMapTo_homEquiv {T : SSet.{v}} (k : T ⟶ cylinderMappingFiber x y) :
    (cylinderMappingFiberHomEquiv x' y' (k ≫ fiberMapTo m x y p q)).val =
      (cylinderMappingFiberHomEquiv x y k).val ≫ m := by
  subst x' y'
  exact cylinderMappingFiberMap_homEquiv m x y k

variable [Q.Quasicategory] [R.Quasicategory]

private theorem fiberMapTo_components (c : π₀ (cylinderMappingFiber x y)) :
    cylinderMappingFiberComponentsEquiv x' y' (mapπ₀ (fiberMapTo m x y p q) c) =
      eqToHom (congrArg HomotopyCategory.mk p).symm ≫
        (mapHomotopyCategory m).map (cylinderMappingFiberComponentsEquiv x y c) ≫
          eqToHom (congrArg HomotopyCategory.mk q) := by
  subst x' y'
  erw [eqToHom_refl, Category.id_comp, eqToHom_refl, Category.comp_id]
  exact cylinderMappingFiberComponentsEquiv_naturality m x y c

private theorem fiberMapTo_inverse (h : categoricalEquivalences m) :
    HasSimplicialHomotopyInverse (fiberMapTo m x y p q) := by
  subst x' y'
  exact hasSimplicialHomotopyInverse_cylinderMappingFiberMap m h x y

end Transport

variable {C : Type u} {D : Type w} [Category.{v} C] [Category.{v} D]
  [SimplicialCategory C] [SimplicialCategory D]
  (F : EnrichedFunctor SSet.{v} C D) {X Y : C}

local notation "G" => mapEnriched F

section Endpoints

variable (a b : of X ⟶ of Y) {a' b' : of (F.obj X) ⟶ of (F.obj Y)}

/-- Objects of the homotopy category are literally vertices. -/
private theorem imageVertex (s : (G).map a = a') :
    (F.map X Y).app _ (homEquiv' X Y a) = homEquiv' (F.obj X) (F.obj Y) a' := by
  subst a'
  exact congrArg HomotopyCategory.objEquiv (homFunctor_obj_map F a).symm

private theorem imageTwoCell [Quasicategory (sHom X Y)]
    [Quasicategory (sHom (F.obj X) (F.obj Y))]
    (s : (G).map a = a') (t : (G).map b = b')
    (c : π₀ (cylinderMappingFiber (homEquiv' X Y a) (homEquiv' X Y b))) :
    cylinderMappingFiberTwoCellEquiv a' b'
      (mapπ₀ (fiberMapTo (F.map X Y) _ _ (imageVertex F a s) (imageVertex F b t)) c) =
        eqToHom s.symm ≫ (G).map₂ (cylinderMappingFiberTwoCellEquiv a b c) ≫ eqToHom t := by
  subst a' b'
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]
  unfold cylinderMappingFiberTwoCellEquiv
  simp only [Equiv.trans_apply, fiberMapTo_components]
  rfl

end Endpoints

variable (f : of X ⟶ of Y) (g : of Y ⟶ of X)

local notation "Ff" => CategoryTheory.Functor.obj (mapHom F X Y) f
local notation "Fg" => CategoryTheory.Functor.obj (mapHom F Y X) g

/-- Postcomposition on candidate units with the prescribed image endpoints. -/
def unitMappingFiberMap : unitMappingFiber f g ⟶ unitMappingFiber Ff Fg :=
  fiberMapTo (F.map X X) _ _
    (imageVertex F (𝟙 (of X)) ((G).map_id (of X)))
    (imageVertex F (f ≫ g) ((G).map_comp f g))

/-- On any family of unit candidates the underlying cylinder is postcomposed by F. -/
theorem unitMappingFiberMap_homEquiv {T : SSet.{v}} (k : T ⟶ unitMappingFiber f g) :
    (cylinderMappingFiberHomEquiv _ _ (k ≫ unitMappingFiberMap F f g)).val =
      (cylinderMappingFiberHomEquiv _ _ k).val ≫ F.map X X :=
  fiberMapTo_homEquiv _ _ _ _ _ k

/-- On components this is precisely the transported native unit cell. -/
theorem unitMappingFiberMap_components [Quasicategory (sHom X X)]
    [Quasicategory (sHom (F.obj X) (F.obj X))] (c : π₀ (unitMappingFiber f g)) :
    unitMappingComponentsEquiv Ff Fg (mapπ₀ (unitMappingFiberMap F f g) c) =
      mapEnrichedUnit F (unitMappingComponentsEquiv f g c) :=
  imageTwoCell F (𝟙 (of X)) (f ≫ g) ((G).map_id (of X)) ((G).map_comp f g) c

/-- Postcomposition on candidate counits with the prescribed image endpoints. -/
def counitMappingFiberMap : counitMappingFiber f g ⟶ counitMappingFiber Ff Fg :=
  fiberMapTo (F.map Y Y) _ _
    (imageVertex F (g ≫ f) ((G).map_comp g f))
    (imageVertex F (𝟙 (of Y)) ((G).map_id (of Y)))

/-- On any family of counit candidates the underlying cylinder is postcomposed by F. -/
theorem counitMappingFiberMap_homEquiv {T : SSet.{v}} (k : T ⟶ counitMappingFiber f g) :
    (cylinderMappingFiberHomEquiv _ _ (k ≫ counitMappingFiberMap F f g)).val =
      (cylinderMappingFiberHomEquiv _ _ k).val ≫ F.map Y Y :=
  fiberMapTo_homEquiv _ _ _ _ _ k

/-- On components this is precisely the transported native counit cell. -/
theorem counitMappingFiberMap_components [Quasicategory (sHom Y Y)]
    [Quasicategory (sHom (F.obj Y) (F.obj Y))] (c : π₀ (counitMappingFiber f g)) :
    counitMappingComponentsEquiv Ff Fg (mapπ₀ (counitMappingFiberMap F f g) c) =
      mapEnrichedCounit F (counitMappingComponentsEquiv f g c) :=
  imageTwoCell F (g ≫ f) (𝟙 (of Y)) ((G).map_comp g f) ((G).map_id (of Y)) c

variable [Quasicategory (sHom X X)] [Quasicategory (sHom X Y)]
  [Quasicategory (sHom Y X)] [Quasicategory (sHom Y Y)]
  [Quasicategory (sHom (F.obj X) (F.obj X))] [Quasicategory (sHom (F.obj X) (F.obj Y))]
  [Quasicategory (sHom (F.obj Y) (F.obj X))] [Quasicategory (sHom (F.obj Y) (F.obj Y))]
  (hXX : categoricalEquivalences (F.map X X))
  (hXY : categoricalEquivalences (F.map X Y))
  (hYX : categoricalEquivalences (F.map Y X))
  (hYY : categoricalEquivalences (F.map Y Y))

include hXX hXY hYX hYY

section Unit

private theorem unitSelection (c : π₀ (unitMappingFiber f g)) :
    (∃ a : Bicategory.Adjunction f g, a.unit = unitMappingComponentsEquiv f g c) ↔
      ∃ a : Bicategory.Adjunction Ff Fg,
        a.unit = unitMappingComponentsEquiv Ff Fg (mapπ₀ (unitMappingFiberMap F f g) c) := by
  rw [unitMappingFiberMap_components]
  exact exists_adjunction_with_unit_iff F hXX hXY hYX hYY _

local notation "sel" => unitSelection F f g hXX hXY hYX hYY

/-- The comparison on the actual subspaces of eligible units. -/
def eligibleUnitRepresentativesMap :
    (eligibleUnitRepresentatives f g : SSet.{v}) ⟶ (eligibleUnitRepresentatives Ff Fg : SSet.{v}) :=
  componentSubcomplexMap (unitMappingFiberMap F f g) _ _ (fun c ↦ (sel c).mp)

local notation "res" => eligibleUnitRepresentativesMap F f g hXX hXY hYX hYY

/-- The unit comparison restricts the map of the ambient strict fibers. -/
@[reassoc (attr := simp)]
theorem eligibleUnitRepresentativesMap_ι :
    res ≫ (eligibleUnitRepresentatives Ff Fg).ι =
      (eligibleUnitRepresentatives f g).ι ≫ unitMappingFiberMap F f g :=
  componentSubcomplexMap_ι _ _ _ _

/-- On the selected components the comparison acts by the native unit formula. -/
theorem eligibleUnitRepresentativesMap_components
    (c : π₀ (eligibleUnitRepresentatives f g : SSet.{v})) :
    (eligibleUnitComponentsEquiv Ff Fg (mapπ₀ res c)).val =
      mapEnrichedUnit F (eligibleUnitComponentsEquiv f g c).val := by
  rw [eligibleUnitComponentsEquiv_val, eligibleUnitComponentsEquiv_val, ← mapπ₀_comp_apply,
    eligibleUnitRepresentativesMap_ι, mapπ₀_comp_apply, unitMappingFiberMap_components]

/-- The eligible units are the strict preimage of the target selection. -/
theorem isPullback_eligibleUnitRepresentativesMap :
    IsPullback (eligibleUnitRepresentatives f g).ι res
      (unitMappingFiberMap F f g) (eligibleUnitRepresentatives Ff Fg).ι :=
  isPullback_componentSubcomplexMap (unitMappingFiberMap F f g) _ _ sel

/-- Local equivalence induces a simplicial homotopy equivalence on eligible units. -/
theorem hasSimplicialHomotopyInverse_eligibleUnitRepresentativesMap :
    HasSimplicialHomotopyInverse res := by
  let : (unitMappingFiber f g).KanComplex := cylinderMappingFiber_kanComplex _ _
  let : (unitMappingFiber Ff Fg).KanComplex := cylinderMappingFiber_kanComplex _ _
  exact hasSimplicialHomotopyInverse_componentSubcomplexMap (unitMappingFiberMap F f g) _ _
    sel (fiberMapTo_inverse (F.map X X) _ _ _ _ hXX)

end Unit

section Counit

private theorem counitSelection (c : π₀ (counitMappingFiber f g)) :
    (∃ a : Bicategory.Adjunction f g, a.counit = counitMappingComponentsEquiv f g c) ↔
      ∃ a : Bicategory.Adjunction Ff Fg,
        a.counit = counitMappingComponentsEquiv Ff Fg (mapπ₀ (counitMappingFiberMap F f g) c) := by
  rw [counitMappingFiberMap_components]
  exact exists_adjunction_with_counit_iff F hXX hXY hYX hYY _

local notation "sel" => counitSelection F f g hXX hXY hYX hYY

/-- The comparison on the actual subspaces of eligible counits. -/
def eligibleCounitRepresentativesMap :
    (eligibleCounitRepresentatives f g : SSet.{v}) ⟶ (eligibleCounitRepresentatives Ff Fg : SSet.{v}) :=
  componentSubcomplexMap (counitMappingFiberMap F f g) _ _ (fun c ↦ (sel c).mp)

local notation "res" => eligibleCounitRepresentativesMap F f g hXX hXY hYX hYY

/-- The counit comparison restricts the map of the ambient strict fibers. -/
@[reassoc (attr := simp)]
theorem eligibleCounitRepresentativesMap_ι :
    res ≫ (eligibleCounitRepresentatives Ff Fg).ι =
      (eligibleCounitRepresentatives f g).ι ≫ counitMappingFiberMap F f g :=
  componentSubcomplexMap_ι _ _ _ _

/-- On the selected components the comparison acts by the native counit formula. -/
theorem eligibleCounitRepresentativesMap_components
    (c : π₀ (eligibleCounitRepresentatives f g : SSet.{v})) :
    (eligibleCounitComponentsEquiv Ff Fg (mapπ₀ res c)).val =
      mapEnrichedCounit F (eligibleCounitComponentsEquiv f g c).val := by
  rw [eligibleCounitComponentsEquiv_val, eligibleCounitComponentsEquiv_val, ← mapπ₀_comp_apply,
    eligibleCounitRepresentativesMap_ι, mapπ₀_comp_apply, counitMappingFiberMap_components]

/-- The eligible counits are the strict preimage of the target selection. -/
theorem isPullback_eligibleCounitRepresentativesMap :
    IsPullback (eligibleCounitRepresentatives f g).ι res
      (counitMappingFiberMap F f g) (eligibleCounitRepresentatives Ff Fg).ι :=
  isPullback_componentSubcomplexMap (counitMappingFiberMap F f g) _ _ sel

/-- Local equivalence induces a simplicial homotopy equivalence on eligible counits. -/
theorem hasSimplicialHomotopyInverse_eligibleCounitRepresentativesMap :
    HasSimplicialHomotopyInverse res := by
  let : (counitMappingFiber f g).KanComplex := cylinderMappingFiber_kanComplex _ _
  let : (counitMappingFiber Ff Fg).KanComplex := cylinderMappingFiber_kanComplex _ _
  exact hasSimplicialHomotopyInverse_componentSubcomplexMap (counitMappingFiberMap F f g) _ _
    sel (fiberMapTo_inverse (F.map Y Y) _ _ _ _ hYY)

end Counit

end

end LeanFormalizations.InfinityCosmos
