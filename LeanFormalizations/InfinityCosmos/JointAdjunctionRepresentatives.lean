module

public import LeanFormalizations.InfinityCosmos.EligibleAdjunctionComparison
import LeanFormalizations.Quasicategories.SimplicialComponentCategory
import LeanFormalizations.Quasicategories.KanProductComparison

/-!
# Jointly eligible representatives of an adjunction

The two factors U and C from [A2 §1][a2] allow different adjunctions.
Select components of U × C whose two cells belong to a single adjunction
in the homotopy 2-category. This tests the obstruction on classes before
any choice of triangle fillers. The comparison in [3a I §4][cosmos]
acts on this subspace by the product of the two actual comparisons.

[a2]: https://github.com/higher-category-formalization/directed-type-theory/blob/d63a8dfb6a436b5d542b22ddfd3334722b48b9c6/okf/phase2/06-adjunction/adjunction-lifts.md#L10-L45
[cosmos]: https://github.com/higher-category-formalization/directed-type-theory/blob/71ea4d7bdad1fb94a9161ef610d7b3c77338e68b/okf/phase2/07-cosmos/cosmos.md#L62-L68
-/

public section

open CategoryTheory Limits SimplicialCategory MonoidalCategory HomotopicalAlgebra SSet
open CartesianMonoidalCategory (fst snd tensorHom_fst tensorHom_snd tensorProductIsBinaryProduct)
open scoped Bicategory Simplicial SSet.modelCategoryQuillen

universe v u w

namespace LeanFormalizations.InfinityCosmos

open HomotopyTwoCategory Quasicategories

noncomputable section

section Product

/-- A product of two Kan complexes is Kan. -/
theorem kanComplex_binaryProduct (A B : SSet.{v}) [A.KanComplex] [B.KanComplex] :
    (A ⊗ B).KanComplex := by
  refine kanComplex_of_limit_fan (X := pairFunction A B) (tensorProductIsBinaryProduct A B) ?_
  intro i
  cases i
  · exact inferInstanceAs A.KanComplex
  · exact inferInstanceAs B.KanComplex

/-- Take the product of two simplicial homotopy equivalences. -/
theorem hasSimplicialHomotopyInverse_binaryProduct {A B A' B' : SSet.{v}} (k : A ⟶ A') (l : B ⟶ B')
    (hk : HasSimplicialHomotopyInverse k) (hl : HasSimplicialHomotopyInverse l) :
    HasSimplicialHomotopyInverse (k ⊗ₘ l) := by
  let p : ∀ i, pairFunction A B i ⟶ pairFunction A' B' i
    | .left => k
    | .right => l
  refine hasSimplicialHomotopyInverse_of_limit_fans (X := pairFunction A B)
    (Y := pairFunction A' B') (tensorProductIsBinaryProduct A B)
    (tensorProductIsBinaryProduct A' B') (k ⊗ₘ l) p ?_ ?_
  · rintro (_ | _)
    · exact tensorHom_fst k l
    · exact tensorHom_snd k l
  · rintro (_ | _)
    · exact hk
    · exact hl

end Product

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
  {X Y : C} (f : of X ⟶ of Y) (g : of Y ⟶ of X)
  [Quasicategory (sHom X X)] [Quasicategory (sHom Y Y)]

local notation "U" => (eligibleUnitRepresentatives f g : SSet)
local notation "V" => (eligibleCounitRepresentatives f g : SSet)

/-- The two components must be witnessed by the same adjunction. -/
@[expose]
def jointAdjunctionComponent (c : π₀ (U ⊗ V)) : Prop :=
  ∃ a : Bicategory.Adjunction f g,
    a.unit = (eligibleUnitComponentsEquiv f g (mapπ₀ (fst U V) c)).val ∧
    a.counit = (eligibleCounitComponentsEquiv f g (mapπ₀ (snd U V) c)).val

/-- The full subcomplex of pairs which are jointly eligible on components. -/
@[expose]
def jointAdjunctionRepresentatives : (U ⊗ V).Subcomplex :=
  componentSubcomplex (jointAdjunctionComponent f g)

local notation "J" => jointAdjunctionRepresentatives f g

/-- A family factors precisely when its two cells at every vertex belong to
one adjunction, which may depend on that vertex. -/
theorem factors_jointAdjunctionRepresentatives_iff {T : SSet.{v}} (m : T ⟶ U ⊗ V) :
    (∃ t : T ⟶ (J : SSet.{v}), t ≫ (J).ι = m) ↔
      ∀ v : T _⦋0⦌, ∃ a : Bicategory.Adjunction f g,
        a.unit = (eligibleUnitComponentsEquiv f g (π₀.mk ((m ≫ fst U V).app _ v))).val ∧
        a.counit = (eligibleCounitComponentsEquiv f g (π₀.mk ((m ≫ snd U V).app _ v))).val := by
  rw [jointAdjunctionRepresentatives, factors_componentSubcomplex_iff]
  simp only [jointAdjunctionComponent, mapπ₀_mk, ConcreteCategory.comp_apply,
    NatTrans.comp_app]

/-- The joint restriction is a union of components. -/
theorem jointAdjunctionRepresentatives_fibration : Fibration (J).ι :=
  componentSubcomplex_fibration _

private theorem eligibleProductKan : (U ⊗ V).KanComplex := by
  let : (U).KanComplex := eligibleUnitRepresentatives_kanComplex f g
  let : (V).KanComplex := eligibleCounitRepresentatives_kanComplex f g
  exact kanComplex_binaryProduct U V

/-- The jointly eligible pairs form a Kan complex. -/
theorem jointAdjunctionRepresentatives_kanComplex : KanComplex (J : SSet.{v}) := by
  let : (U ⊗ V).KanComplex := eligibleProductKan f g
  exact componentSubcomplex_kanComplex _

private theorem projections_bijective (A B : SSet.{v}) :
    Function.Bijective (fun c : π₀ (A ⊗ B) ↦ (mapπ₀ (fst A B) c, mapπ₀ (snd A B) c)) := by
  have h : (fun c : π₀ (A ⊗ B) ↦ (mapπ₀ (fst A B) c, mapπ₀ (snd A B) c)) =
      ⇑(SimplicialComponents.π₀ProdEquiv A B) := by
    funext c
    induction c using π₀.rec with | mk x => ?_
    rw [SimplicialComponents.π₀ProdEquiv_mk]
    rfl
  rw [h]
  exact (SimplicialComponents.π₀ProdEquiv A B).bijective

private theorem jointWitness (c : π₀ (J : SSet.{v})) :
    jointAdjunctionComponent f g (mapπ₀ (J).ι c) :=
  (componentSubcomplexComponentsEquiv (jointAdjunctionComponent f g) c).property

private theorem realizePair (a d : Bicategory.Adjunction f g) :
    ∃ b : π₀ (U ⊗ V),
      (eligibleUnitComponentsEquiv f g (mapπ₀ (fst U V) b)).val = a.unit ∧
      (eligibleCounitComponentsEquiv f g (mapπ₀ (snd U V) b)).val = d.counit := by
  obtain ⟨u, hu⟩ := (eligibleUnitComponentsEquiv f g).surjective ⟨a.unit, a, rfl⟩
  obtain ⟨v, hv⟩ := (eligibleCounitComponentsEquiv f g).surjective ⟨d.counit, d, rfl⟩
  obtain ⟨b, hb⟩ := (projections_bijective U V).surjective (u, v)
  have h₁ : (eligibleUnitComponentsEquiv f g (mapπ₀ (fst U V) b)).val = a.unit :=
    congrArg Subtype.val ((congrArg (eligibleUnitComponentsEquiv f g)
      (congrArg Prod.fst hb)).trans hu)
  have h₂ : (eligibleCounitComponentsEquiv f g (mapπ₀ (snd U V) b)).val = d.counit :=
    congrArg Subtype.val ((congrArg (eligibleCounitComponentsEquiv f g)
      (congrArg Prod.snd hb)).trans hv)
  exact ⟨b, h₁, h₂⟩

/-- Separate eligibility suffices precisely when every unit from one adjunction
can be paired with every counit from another on the same arrows. -/
theorem jointAdjunctionRepresentatives_eq_top_iff :
    J = ⊤ ↔ ∀ a b : Bicategory.Adjunction f g,
      ∃ d : Bicategory.Adjunction f g, d.unit = a.unit ∧ d.counit = b.counit := by
  constructor
  · intro h a b
    obtain ⟨c, hu, hv⟩ := realizePair f g a b
    obtain ⟨x, rfl⟩ := π₀.mk_surjective c
    have hx : x ∈ (J).obj (Opposite.op ⦋0⦌) := by
      rw [h]
      trivial
    obtain ⟨d, hd, he⟩ := (mem_componentSubcomplex_obj_zero
      (jointAdjunctionComponent f g) x).mp hx
    exact ⟨d, hd.trans hu, he.trans hv⟩
  · intro h
    apply le_antisymm le_top
    intro n x _ v
    let c := π₀.mk ((U ⊗ V).map v.op x)
    obtain ⟨a, ha⟩ := (eligibleUnitComponentsEquiv f g (mapπ₀ (fst U V) c)).property
    obtain ⟨b, hb⟩ := (eligibleCounitComponentsEquiv f g (mapπ₀ (snd U V) c)).property
    obtain ⟨d, hd, he⟩ := h a b
    exact ⟨d, hd.trans ha, he.trans hb⟩

/-- Components of the joint locus correspond to entire adjunctions on the given arrows. -/
def jointAdjunctionComponentsEquiv :
    π₀ (J : SSet.{v}) ≃ Bicategory.Adjunction f g := by
  refine Equiv.ofBijective (fun c ↦ (jointWitness f g c).choose) ⟨?_, ?_⟩
  · intro c d h
    have hc := (jointWitness f g c).choose_spec
    have hd := (jointWitness f g d).choose_spec
    apply componentSubcomplex_mapπ₀_injective (jointAdjunctionComponent f g)
    apply (projections_bijective U V).injective
    apply Prod.ext
    · apply (eligibleUnitComponentsEquiv f g).injective
      exact Subtype.ext (hc.1.symm.trans ((congrArg Bicategory.Adjunction.unit h).trans hd.1))
    · apply (eligibleCounitComponentsEquiv f g).injective
      exact Subtype.ext (hc.2.symm.trans ((congrArg Bicategory.Adjunction.counit h).trans hd.2))
  · intro a
    obtain ⟨b, h₁, h₂⟩ := realizePair f g a a
    obtain ⟨c, hc⟩ := (componentSubcomplex_mem_range_mapπ₀_iff
      (jointAdjunctionComponent f g) b).2 ⟨a, h₁.symm, h₂.symm⟩
    refine ⟨c, ?_⟩
    have hw := (jointWitness f g c).choose_spec
    subst b
    exact Bicategory.Adjunction.ext (hw.1.trans h₁) (hw.2.trans h₂)

/-- The first projection represents the native unit. -/
theorem jointAdjunctionComponentsEquiv_unit (c : π₀ (J : SSet.{v})) :
    (jointAdjunctionComponentsEquiv f g c).unit =
      (eligibleUnitComponentsEquiv f g (mapπ₀ (fst U V) (mapπ₀ (J).ι c))).val :=
  (jointWitness f g c).choose_spec.1

/-- The second projection represents the native counit. -/
theorem jointAdjunctionComponentsEquiv_counit (c : π₀ (J : SSet.{v})) :
    (jointAdjunctionComponentsEquiv f g c).counit =
      (eligibleCounitComponentsEquiv f g (mapπ₀ (snd U V) (mapπ₀ (J).ι c))).val :=
  (jointWitness f g c).choose_spec.2

section Comparison

variable {D : Type w} [Category.{v} D] [SimplicialCategory D]
  (F : EnrichedFunctor SSet.{v} C D)
  [Quasicategory (sHom X Y)] [Quasicategory (sHom Y X)]
  [Quasicategory (sHom (F.obj X) (F.obj X))] [Quasicategory (sHom (F.obj X) (F.obj Y))]
  [Quasicategory (sHom (F.obj Y) (F.obj X))] [Quasicategory (sHom (F.obj Y) (F.obj Y))]
  (hXX : categoricalEquivalences (F.map X X))
  (hXY : categoricalEquivalences (F.map X Y))
  (hYX : categoricalEquivalences (F.map Y X))
  (hYY : categoricalEquivalences (F.map Y Y))

local notation "Ff" => CategoryTheory.Functor.obj (mapHom F X Y) f
local notation "Fg" => CategoryTheory.Functor.obj (mapHom F Y X) g
local notation "k" => eligibleUnitRepresentativesMap F f g hXX hXY hYX hYY
local notation "l" => eligibleCounitRepresentativesMap F f g hXX hXY hYX hYY
local notation "J'" => jointAdjunctionRepresentatives Ff Fg

/-- Local equivalence preserves and reflects the existence of a common adjunction. -/
theorem jointAdjunctionComponent_iff (c : π₀ (U ⊗ V)) :
    jointAdjunctionComponent f g c ↔ jointAdjunctionComponent Ff Fg (mapπ₀ (k ⊗ₘ l) c) := by
  unfold jointAdjunctionComponent
  rw [← mapπ₀_comp_apply, tensorHom_fst, mapπ₀_comp_apply,
    ← mapπ₀_comp_apply (k ⊗ₘ l), tensorHom_snd, mapπ₀_comp_apply (snd U V),
    eligibleUnitRepresentativesMap_components, eligibleCounitRepresentativesMap_components]
  exact exists_adjunction_with_unit_counit_iff F hXX hXY hYX hYY _ _

local notation "sel" => jointAdjunctionComponent_iff f g F hXX hXY hYX hYY

/-- Restrict the product of the unit and counit comparisons to the joint locus. -/
def jointAdjunctionRepresentativesMap : (J : SSet.{v}) ⟶ (J' : SSet.{v}) :=
  componentSubcomplexMap (k ⊗ₘ l) _ _ (fun c ↦ (sel c).mp)

local notation "res" => jointAdjunctionRepresentativesMap f g F hXX hXY hYX hYY

/-- Forgetting joint eligibility gives the two original comparison maps. -/
@[reassoc (attr := simp)]
theorem jointAdjunctionRepresentativesMap_ι :
    res ≫ (J').ι = (J).ι ≫ (k ⊗ₘ l) :=
  componentSubcomplexMap_ι _ _ _ _

/-- The joint locus is the strict preimage of the target joint locus. -/
theorem isPullback_jointAdjunctionRepresentativesMap :
    IsPullback (J).ι res (k ⊗ₘ l) (J').ι :=
  isPullback_componentSubcomplexMap (k ⊗ₘ l) _ _ sel

/-- On components the comparison sends an adjunction to its image, including
the transports on both cells. -/
theorem jointAdjunctionRepresentativesMap_components (c : π₀ (J : SSet.{v})) :
    jointAdjunctionComponentsEquiv Ff Fg (mapπ₀ res c) =
      (mapEnriched F).mapAdjunction (jointAdjunctionComponentsEquiv f g c) := by
  apply Bicategory.Adjunction.ext
  · rw [jointAdjunctionComponentsEquiv_unit, ← mapπ₀_comp_apply res,
      jointAdjunctionRepresentativesMap_ι, mapπ₀_comp_apply, ← mapπ₀_comp_apply (k ⊗ₘ l),
      tensorHom_fst, mapπ₀_comp_apply (fst U V), eligibleUnitRepresentativesMap_components,
      StrictPseudofunctor.mapAdjunction_unit', jointAdjunctionComponentsEquiv_unit]
    rfl
  · rw [jointAdjunctionComponentsEquiv_counit, ← mapπ₀_comp_apply res,
      jointAdjunctionRepresentativesMap_ι, mapπ₀_comp_apply, ← mapπ₀_comp_apply (k ⊗ₘ l),
      tensorHom_snd, mapπ₀_comp_apply (snd U V), eligibleCounitRepresentativesMap_components,
      StrictPseudofunctor.mapAdjunction_counit', jointAdjunctionComponentsEquiv_counit]
    rfl

/-- Jointly eligible pairs compare by a simplicial homotopy equivalence. -/
theorem hasSimplicialHomotopyInverse_jointAdjunctionRepresentativesMap :
    HasSimplicialHomotopyInverse res := by
  have := eligibleProductKan f g
  have := eligibleProductKan Ff Fg
  exact hasSimplicialHomotopyInverse_componentSubcomplexMap (k ⊗ₘ l) _ _ sel
    (hasSimplicialHomotopyInverse_binaryProduct k l
      (hasSimplicialHomotopyInverse_eligibleUnitRepresentativesMap F f g hXX hXY hYX hYY)
      (hasSimplicialHomotopyInverse_eligibleCounitRepresentativesMap F f g hXX hXY hYX hYY))

end Comparison

end

end LeanFormalizations.InfinityCosmos
