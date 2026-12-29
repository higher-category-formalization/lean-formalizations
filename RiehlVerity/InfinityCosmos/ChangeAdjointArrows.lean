module

public import LeanFormalizations.InfinityCosmos.JointAdjunctionRepresentatives
public import RiehlVerity.InfinityCosmos.RepresentableEquivalenceOfInverse
public import RiehlVerity.InfinityCosmos.CosmologicalAdjunctionCreation
import all RiehlVerity.InfinityCosmos.OplaxCommaEquivalence
import LeanFormalizations.Quasicategories.FilteredCategoricalEquivalence
import LeanFormalizations.Quasicategories.CoherentCylinder

/-!
# Changing both arrows of an adjunction

[Riehl–Verity, Elements, Exercise 1.4.iii][ex]. The inverse proof uses the
existing argument for oplax comma maps. The [coherent interval proof][lem]
represents the given isomorphism once and evaluates it at every probe.

Application to the joint representatives of Hub #4283: on components,
changing both arrows is functorial and commutes with the two native model
comparisons. This does not construct a simplicial map changing the arrows.

Uses Mathlib [whiskering and interchange][bi] by Yuma Mizuno,
[2-isomorphisms][iso] and [pseudofunctoriality][ps] by Yuma Mizuno
and Calle Sönne, [strict pseudofunctors][st] by Calle Sönne, and
[adjunction transport][adj] by Yuma Mizuno and Fernando Chu.
Apache-2.0, see `LICENSES/Mathlib-Apache-2.0.txt`.

[ex]: https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=52
[lem]: https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=47
[bi]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Basic.lean#L77-L115
[iso]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Functor/Prelax.lean#L149-L169
[ps]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Functor/Pseudofunctor.lean#L60-L68
[st]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Functor/StrictPseudofunctor.lean#L45-L105
[adj]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Adjunction/Basic.lean#L374-L401
-/

@[expose] public section

open CategoryTheory SimplicialCategory SSet
open scoped Simplicial Bicategory

universe v u w

namespace LeanFormalizations.InfinityCosmos.ChangeAdjointArrows

open HomotopyTwoCategory Quasicategories

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {X Y : C}

section Equivalence

variable (K : InfinityCosmos C) {p q : X ⟶ Y}

include K in
/-- First proof: retain the same inverse and paste the isomorphism
onto its two comparison cells in the homotopy 2-category. -/
theorem byInverse (e : ofHom p ≅ ofHom q) :
    IsRepresentableEquivalence p ↔ IsRepresentableEquivalence q :=
  ⟨representableEquivalence_of_iso K e, representableEquivalence_of_iso K e.symm⟩

open MonoidalCategory
open CartesianMonoidalCategory (lift)

private theorem endpoint (T : C) (a : coherentIso.{v} ⟶ sHom X Y)
    (i : coherentIso.{v} _⦋0⦌) (hi : a.app _ i = homEquiv' X Y p) :
    lift (𝟙 (sHom T X)) (SSet.const i) ≫ (sHom T X ◁ a) ≫ sHomComp T X Y =
      (eCoyoneda SSet.{v} T).map p := by
  ext n t
  have h : a.app n ((SSet.const (X := sHom T X) i).app n t) =
      (eHomEquiv SSet.{v} p).app n PUnit.unit := by
    have k := NatTrans.naturality_apply a (n.unop.const ⦋0⦌ 0).op i
    rw [hi] at k
    exact k.trans (NatTrans.naturality_apply (eHomEquiv SSet.{v} p)
      (n.unop.const ⦋0⦌ 0).op PUnit.unit).symm
  exact congrArg (fun x ↦ (sHomComp T X Y).app n (t, x)) h

include K in
/-- Second proof: represent the given isomorphism on the coherent interval.
At each probe the two maps are restrictions of a single cylinder along
categorical equivalences. No inverse for p or q is chosen. -/
theorem byInterval (e : ofHom p ≅ ofHom q) :
    IsRepresentableEquivalence p ↔ IsRepresentableEquivalence q := by
  let := K.functorSpaceQuasicategory X Y
  obtain ⟨a, h₀, h₁, _⟩ := exists_coherentIso_representing_iso
    (x := homEquiv' X Y p) (y := homEquiv' X Y q) ((homFunctor X Y).mapIso e)
  apply forall_congr'
  intro T
  let H := (sHom T X ◁ a) ≫ sHomComp T X Y
  have h (i : coherentIso.{v} _⦋0⦌) :
      categoricalEquivalences (lift (𝟙 (sHom T X)) (SSet.const i) ≫ H) ↔
        categoricalEquivalences H :=
    ⟨categoricalEquivalences.of_precomp _ H
      (coherentIso.categoricalEquivalence_cylinder_endpoint _ i),
      categoricalEquivalences.comp_mem _ H
        (coherentIso.categoricalEquivalence_cylinder_endpoint _ i)⟩
  rw [← endpoint T a _ h₀, ← endpoint T a _ h₁]
  exact (h coherentIso.x₀).trans (h coherentIso.x₁).symm

end Equivalence

section Transport

variable {L : Type u} [Bicategory.{v,w} L] {a b : L}
    {f f' : a ⟶ b} {g g' : b ⟶ a} (i : f ≅ f') (j : g ≅ g')

/-- Change both adjoint arrows and recover both cells by undoing the
transports in reverse order. -/
def changePair : Bicategory.Adjunction f g ≃ Bicategory.Adjunction f' g' where
  toFun d := transportRightAdjoint (transportLeftAdjoint d i.symm) j.symm
  invFun d := transportLeftAdjoint (transportRightAdjoint d j) i
  left_inv d := by
    apply Bicategory.Adjunction.ext <;>
      simp [transportLeftAdjoint, transportRightAdjoint]
  right_inv d := by
    apply Bicategory.Adjunction.ext <;>
      simp [transportLeftAdjoint, transportRightAdjoint]

/-- Applying a strict 2-functor before or after the change yields
the same adjunction, including its unit and its counit. -/
theorem map_changePair {M : Type*} [Bicategory M] (P : StrictPseudofunctor L M)
    (d : Bicategory.Adjunction f g) :
    P.mapAdjunction (changePair i j d) =
      changePair (P.map₂Iso i) (P.map₂Iso j) (P.mapAdjunction d) := by
  apply Bicategory.Adjunction.ext <;>
    simp [changePair, transportLeftAdjoint, transportRightAdjoint,
      P.map₂_whisker_left, P.map₂_whisker_right, P.mapComp_eq_eqToIso]

end Transport

variable {f f' : of X ⟶ of Y} {g g' : of Y ⟶ of X}
    (i : f ≅ f') (j : g ≅ g')
    [Quasicategory (sHom X X)] [Quasicategory (sHom Y Y)]

local notation "J" => jointAdjunctionRepresentatives f g
local notation "J'" => jointAdjunctionRepresentatives f' g'

/-- Transport of joint components along isomorphisms of both arrows.
This is a statement about components, without choices of simplicial lifts. -/
def components : π₀ (J : SSet.{v}) ≃ π₀ (J' : SSet.{v}) :=
  (jointAdjunctionComponentsEquiv f g).trans
    ((changePair i j).trans (jointAdjunctionComponentsEquiv f' g').symm)

/-- Evaluation of the changed component retains the transported pair of cells. -/
theorem components_apply (c : π₀ (J : SSet.{v})) :
    jointAdjunctionComponentsEquiv f' g' (components i j c) =
      changePair i j (jointAdjunctionComponentsEquiv f g c) :=
  (jointAdjunctionComponentsEquiv f' g').apply_symm_apply _

/-- Changing neither arrow fixes every joint component. -/
theorem components_refl (c : π₀ (J : SSet.{v})) :
    components (Iso.refl f) (Iso.refl g) c = c := by
  apply (jointAdjunctionComponentsEquiv f g).injective
  rw [components_apply]
  apply Bicategory.Adjunction.ext <;> simp [changePair, transportLeftAdjoint, transportRightAdjoint]

/-- Successive changes of the pair act by the composite isomorphisms. -/
theorem components_trans {f'' : of X ⟶ of Y} {g'' : of Y ⟶ of X}
    (i' : f' ≅ f'') (j' : g' ≅ g'') (c : π₀ (J : SSet.{v})) :
    components i' j' (components i j c) = components (i ≪≫ i') (j ≪≫ j') c := by
  apply (jointAdjunctionComponentsEquiv f'' g'').injective
  rw [components_apply, components_apply, components_apply]
  apply Bicategory.Adjunction.ext <;>
    simp [changePair, transportLeftAdjoint, transportRightAdjoint, Bicategory.whisker_exchange_assoc]

variable {D : Type w} [Category.{v} D] [SimplicialCategory D]
  (F : EnrichedFunctor SSet.{v} C D)
  [Quasicategory (sHom X Y)] [Quasicategory (sHom Y X)]
  [Quasicategory (sHom (F.obj X) (F.obj X))] [Quasicategory (sHom (F.obj X) (F.obj Y))]
  [Quasicategory (sHom (F.obj Y) (F.obj X))] [Quasicategory (sHom (F.obj Y) (F.obj Y))]
  (hXX : categoricalEquivalences (F.map X X))
  (hXY : categoricalEquivalences (F.map X Y))
  (hYX : categoricalEquivalences (F.map Y X))
  (hYY : categoricalEquivalences (F.map Y Y))

local notation "H" => mapEnriched F
local notation "res" => jointAdjunctionRepresentativesMap f g F hXX hXY hYX hYY
local notation "res'" => jointAdjunctionRepresentativesMap f' g' F hXX hXY hYX hYY

/-- Compatibility with the actual joint comparison under four local
equivalences. No essential surjectivity assumption is needed. -/
theorem components_natural (c : π₀ (J : SSet.{v})) :
    mapπ₀ res' (components i j c) =
      components (X := F.obj X) (Y := F.obj Y) ((H).map₂Iso i) ((H).map₂Iso j) (mapπ₀ res c) := by
  apply (jointAdjunctionComponentsEquiv ((mapHom F X Y).obj f') ((mapHom F Y X).obj g')).injective
  rw [jointAdjunctionRepresentativesMap_components, components_apply, map_changePair]
  refine Eq.trans ?_ (components_apply (X := F.obj X) (Y := F.obj Y)
    ((H).map₂Iso i) ((H).map₂Iso j) (mapπ₀ res c)).symm
  exact congrArg (changePair ((H).map₂Iso i) ((H).map₂Iso j))
    (jointAdjunctionRepresentativesMap_components f g F hXX hXY hYX hYY c).symm

end

end LeanFormalizations.InfinityCosmos.ChangeAdjointArrows
