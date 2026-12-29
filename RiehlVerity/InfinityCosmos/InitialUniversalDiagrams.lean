module

public import RiehlVerity.InfinityCosmos.InternalAdjunctionInitialFinal
public import RiehlVerity.InfinityCosmos.DiagramLimits
public import RiehlVerity.InfinityCosmos.HomotopyTwoCategoryProducts
import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# Two universal diagrams for an initial element

[Elements, Examples 2.3.10 and 2.3.11](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=67),
printed pp. 53–54. Start with the adjunction of Definition 2.2.1.
The empty power is terminal, and the cocone is the identity after
the terminal identification. In a cartesian closed cosmos the power
adjunction makes evaluation at the initial element right adjoint to
the diagonal. Restrict its counit to the diagram classifying the identity.
The resulting cone has the given apex, and `cone_counit` identifies its
cell as precomposition by the original counit up to endpoint equalities.

The [composite adjunction](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Adjunction/Basic.lean#L118-L171)
uses Mathlib by Yuma Mizuno and Fernando Chu (copyright (c) 2023 Yuma Mizuno),
and the [mate correspondence](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Adjunction/Mate.lean#L91-L118)
is by Yuma Mizuno and Joël Riou (copyright (c) 2025 Yuma Mizuno).
All rights reserved. Mathlib is licensed under Apache-2.0
(see `LICENSES/Mathlib-Apache-2.0.txt`).
Original contributions are licensed under MIT OR Apache-2.0.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits SimplicialCategory Bicategory

universe v u

namespace LeanFormalizations.InfinityCosmos.InitialUniversalDiagrams

open HomotopyTwoCategory AbsoluteLifting

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {T A : C}
    (K : InfinityCosmos C) (hT : IsTerminal T) (i : T ⟶ A)
    (a : Bicategory.Adjunction (ofHom i) (ofHom (hT.from A)))

section Empty

variable {J : SSet.{v}} (hJ : IsInitial J)

/-- The actual object of empty diagrams is terminal, for any choice of empty shape. -/
def emptyTerminal (A : C) : IsTerminal (K.cotensor J A).obj := by
  let p := K.cotensor J A
  refine IsTerminal.ofUniqueHom (fun X ↦ (p.homEquiv X).symm (hJ.to _)) ?_
  intro X f
  exact (p.homEquiv X).eq_symm_apply.mpr (hJ.hom_ext _ _)



/-- The canonical cocone is the identity after identifying maps to the terminal power. -/
def emptyCocone (d : of T ⟶ DiagramLimits.diagrams K J A) :
    d ⟶ ofHom i ≫ DiagramLimits.constant K J A :=
  eqToHom (show d = ofHom i ≫ DiagramLimits.constant K J A from
    (emptyTerminal K hJ A).hom_ext _ _)

include hJ a in
theorem emptyColimit (d : of T ⟶ DiagramLimits.diagrams K J A)
    (η : d ⟶ ofHom i ≫ DiagramLimits.constant K J A) :
    DiagramLimits.IsColimit K J A d (ofHom i) η := by
  apply (isAbsKan_iff_bijective_leftFactor _).mpr
  intro X h f
  let := terminalTwoCellUnique K hT X h (f ≫ ofHom (hT.from A))
  let : Unique (h ≫ (LeftLift.mk (ofHom i) η).lift ⟶ f) :=
    Equiv.unique (a.homEquiv₂ (g := h) (h := f))
  let := terminalTwoCellUnique K (emptyTerminal K hJ A) X (h ≫ d)
    (f ≫ DiagramLimits.constant K J A)
  exact ⟨fun _ _ _ ↦ Subsingleton.elim _ _, fun _ ↦ ⟨default, Subsingleton.elim _ _⟩⟩

include a in
theorem initial_is_empty_colimit (d : of T ⟶ DiagramLimits.diagrams K J A) :
    DiagramLimits.IsColimit K J A d (ofHom i) (emptyCocone K i hJ d) :=
  emptyColimit K hT i a hJ d _

end Empty

section Internal

open InternalDiagramRestriction InternalAdjunctionInitialFinal

variable [HasBinaryProducts C] {K : InfinityCosmos C} (S : CartesianClosed K)

/-- The T-indexed family classifying the identity of A. -/
def identityDiagram (T A : C) : T ⟶ diagrams S A A :=
  ((S.exponential A A).homEquiv T).symm prod.snd

theorem evaluate_identity (T A : C) :
    (S.exponential A A).homEquiv T (identityDiagram S T A) = prod.snd :=
  Equiv.apply_symm_apply _ _

theorem apex :
    identityDiagram S T A ≫ restriction S A i ≫ (terminalIso S hT A).hom = i := by
  rw [← Category.assoc]
  have e : identityDiagram S T A ≫ restriction S A i = i ≫ (terminalIso S hT A).inv := by
    apply ((S.exponential T A).homEquiv T).injective
    rw [restriction_evaluate, evaluate_identity, prod.map_snd]
    have ht : i ≫ (terminalIso S hT A).inv = i ≫ constant S hT T A := by
      rw [constant, hT.hom_ext (hT.from T) (𝟙 T), restriction_id, Category.comp_id]
    rw [ht, constant_evaluate, hT.hom_ext (prod.snd : T ⨯ T ⟶ T) prod.fst]
  rw [e, Category.assoc, Iso.inv_hom_id, Category.comp_id]


/-- Use the literal unit and counit equalities of an isomorphism. -/
def isoAdj {U V : C} (e : U ≅ V) : Bicategory.Adjunction (ofHom e.hom) (ofHom e.inv) where
  unit := eqToHom (show 𝟙 (of U) = ofHom e.hom ≫ ofHom e.inv from e.hom_inv_id.symm)
  counit := eqToHom (show ofHom e.inv ≫ ofHom e.hom = 𝟙 (of V) from e.inv_hom_id)
  left_triangle := by
    simp [leftZigzag, bicategoricalComp, Strict.associator_eqToIso, Strict.leftUnitor_eqToIso,
      Strict.rightUnitor_eqToIso, whiskerLeft_eqToHom, eqToHom_whiskerRight]
  right_triangle := by
    simp [rightZigzag, bicategoricalComp, Strict.associator_eqToIso, Strict.leftUnitor_eqToIso,
      Strict.rightUnitor_eqToIso, whiskerLeft_eqToHom, eqToHom_whiskerRight]

/-- Evaluation at the initial element is right adjoint to the diagonal. -/
def evaluationAdjunction : Bicategory.Adjunction (constant₂ S hT A A)
    (restriction₂ S A i ≫ ofHom (terminalIso S hT A).hom) :=
  (isoAdj (terminalIso S hT A).symm).comp (restrictionAdjunction S A a)



local notation "d" => ofHom (identityDiagram S T A)
local notation "D" => constant₂ S hT A A
local notation "R" => restriction₂ S A i ≫ ofHom (Iso.hom (terminalIso S hT A))

theorem eval_apex : d ≫ (R) = ofHom i := apex hT i S

/-- The restricted adjunction counit, with its apex transported to i. -/
def identityCone : ofHom i ≫ D ⟶ d :=
  transportRight (eqToIso (eval_apex hT i S).symm) (Iso.refl D) (Iso.refl d)
    ((α_ d (R) D).hom ≫ d ◁ (evaluationAdjunction hT i a S).counit ≫ (ρ_ d).hom)

theorem initial_is_identity_limit :
    InternalConeRestriction.IsLimit S hT (identityCone hT i a S) :=
  (isAbsKan_transportRight_iff (eqToIso (eval_apex hT i S).symm)
    (Iso.refl D) (Iso.refl d) _).mpr ⟨rightOfAdjunction (evaluationAdjunction hT i a S) d⟩


private theorem comp_counit {B : Type*} [Bicategory B] [Strict B] {U V W : B}
    {p : U ⟶ V} {q : V ⟶ U} {l : V ⟶ W} {r : W ⟶ V}
    (b : Bicategory.Adjunction p q) (c : Bicategory.Adjunction l r)
    (e : q ≫ p = 𝟙 V) (he : b.counit = eqToHom e) :
    ∃ t, (b.comp c).counit = eqToHom t ≫ c.counit := by
  simp [Bicategory.Adjunction.comp, Bicategory.Adjunction.compCounit, he, bicategoricalComp,
    Strict.associator_eqToIso, Strict.leftUnitor_eqToIso,
    whiskerLeft_eqToHom, eqToHom_whiskerRight]
  rw [← Strict.assoc q p l, e, Strict.id_comp]

private theorem restricted_counit {B : Type*} [Bicategory B] [Strict B]
    {U V W : B} {p : U ⟶ V} {l : V ⟶ W} {r : W ⟶ V}
    {b x y : W ⟶ W} (z : U ⟶ W) (h : p = z ≫ r)
    (ρ : r ≫ l ⟶ 𝟙 W) (m : x ⟶ y) (e : r ≫ l = b) (f : b = x) (g : y = 𝟙 W)
    (hr : ρ = eqToHom e ≫ eqToHom f ≫ m ≫ eqToHom g) :
    ∃ u v, transportRight (eqToIso h) (Iso.refl l) (Iso.refl z)
      ((α_ z r l).hom ≫ z ◁ ρ ≫ (ρ_ z).hom) = eqToHom u ≫ z ◁ m ≫ eqToHom v := by
  refine ⟨(congrArg (· ≫ l) h).trans ((Strict.assoc _ _ _).trans
    (congrArg (z ≫ ·) (e.trans f))), (congrArg (z ≫ ·) g).trans (Strict.comp_id _), ?_⟩
  simp [hr, transportRight, Strict.associator_eqToIso, Strict.rightUnitor_eqToIso,
    whiskerLeft_eqToHom, eqToHom_whiskerRight]

/-- The only non-structural cell is precomposition by the original counit. -/
theorem cone_counit :
    ∃ e f, identityCone hT i a S =
      eqToHom e ≫ d ◁ restrictTwoCell S A (f := hT.from A ≫ i) (g := 𝟙 A) a.counit ≫
        eqToHom f := by
  obtain ⟨t, ht⟩ := comp_counit (isoAdj (terminalIso S hT A).symm)
    (restrictionAdjunction S A a) (terminalIso S hT A).hom_inv_id rfl
  change (evaluationAdjunction hT i a S).counit =
    eqToHom t ≫ (restrictionAdjunction S A a).counit at ht
  rw [restrictionAdjunction_counit] at ht
  exact restricted_counit d (eval_apex hT i S).symm
    (evaluationAdjunction hT i a S).counit
    (restrictTwoCell S A (f := hT.from A ≫ i) (g := 𝟙 A) a.counit) t
    (restriction_comp S A (hT.from A) i).symm (restriction_id S A) ht

end Internal

end

end LeanFormalizations.InfinityCosmos.InitialUniversalDiagrams
