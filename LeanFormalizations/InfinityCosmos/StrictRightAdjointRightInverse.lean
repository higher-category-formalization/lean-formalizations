module

public import LeanFormalizations.InfinityCosmos.CosmologicalRightInverseAdjunctions
public import LeanFormalizations.InfinityCosmos.HomotopyTwoCategoryIsofibration

import LeanFormalizations.Quasicategories.CategoricalEquivalences
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# Strict right adjoint right inverses to isofibrations

Riehl–Verity, *Elements of ∞-Category Theory*, Lemmas B.4.5 and 3.6.9.
Lift the specified invertible counit and transport the adjunction along
the resulting 2-isomorphism. The new right adjoint is a section. Its
counit and the projection of its unit are identity 2-cells after the
indicated equalities of 1-cells. These are the equations in the native
homotopy 2-category needed for an adjunction in the strict slice.

The triangle argument uses Mathlib's
[`Bicategory/Adjunction/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Adjunction/Basic.lean#L48-L96)
by Yuma Mizuno and Fernando Chu (copyright (c) 2023 Yuma Mizuno) and
[`Bicategory/Strict/Basic.lean`](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Strict/Basic.lean#L37-L78)
by Yuma Mizuno (copyright (c) 2022 Yuma Mizuno). All rights reserved.
Mathlib is licensed under Apache-2.0 (see `LICENSES/Mathlib-Apache-2.0.txt`).
Original contributions are licensed under MIT OR Apache-2.0.
-/

@[expose] public section

open CategoryTheory Bicategory

universe u v w

namespace LeanFormalizations.InfinityCosmos.HomotopyTwoCategory

noncomputable section

/-- A right adjoint over the base whose counit is the identity under
the section equation. -/
structure StrictRightAdjointRightInverse {D : Type u} [Bicategory.{w, v} D]
    {B A : D} (p : B ⟶ A) where
  /-- The right adjoint to the given projection. -/
  right : A ⟶ B
  /-- The right adjoint is a strict section of the projection. -/
  isSection : right ≫ p = 𝟙 A
  /-- The actual adjunction to the chosen section. -/
  adjunction : Bicategory.Adjunction p right
  /-- The counit is the identity under the section equation. -/
  counit_eq : adjunction.counit = eqToHom isSection

/-- In a strict 2-category the left triangle makes the unit fibered.
After projection its source and target are the same 1-cell. -/
theorem StrictRightAdjointRightInverse.unit_whiskerRight
    {D : Type u} [Bicategory.{w, v} D] [Bicategory.Strict D] {B A : D}
    {p : B ⟶ A} (s : StrictRightAdjointRightInverse p) :
    s.adjunction.unit ▷ p = eqToHom (show 𝟙 B ≫ p = (p ≫ s.right) ≫ p by
      rw [Strict.id_comp, Strict.assoc, s.isSection, Strict.comp_id]) := by
  have t := s.adjunction.left_triangle
  simp [leftZigzag, bicategoricalComp, s.counit_eq, Strict.associator_eqToIso,
    Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso] at t
  apply (cancel_mono (eqToHom (show (p ≫ s.right) ≫ p = p ≫ 𝟙 A by
    rw [Strict.assoc, s.isSection]))).1
  simpa only [eqToHom_trans] using t

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {B A : C}

/-- Rectify the given adjunction without changing its left adjoint.
The comparison projects to the prescribed counit. The new adjunction
is the transport of the original one, with the indicated unit. -/
theorem exists_strictRightAdjointRightInverse (K : InfinityCosmos C)
    {p : B ⟶ A} (hp : K.isofibrations p) {g : of A ⟶ of B}
    (adj : Bicategory.Adjunction (ofHom p) g) [IsIso adj.counit] :
    ∃ (s : StrictRightAdjointRightInverse (ofHom p)) (β : g ≅ s.right),
      whiskerRightIso β (ofHom p) ≪≫ eqToIso s.isSection = asIso adj.counit ∧
      s.adjunction = transportRightAdjoint adj β.symm ∧
      s.adjunction.unit = adj.unit ≫ ofHom p ◁ β.hom := by
  obtain ⟨r, h, β, hβ⟩ := exists_liftIso_of_isofibration K hp (asIso adj.counit)
  have hε : (transportRightAdjoint adj β.symm).counit = eqToHom h := by
    change β.inv ▷ ofHom p ≫ adj.counit = _
    have t : β.hom ▷ ofHom p ≫ eqToHom h = adj.counit := congrArg Iso.hom hβ
    rw [← t]
    simp
  exact ⟨⟨r, h, transportRightAdjoint adj β.symm, hε⟩, β, hβ, rfl, rfl⟩

/-- An isofibration admits a right adjoint right inverse precisely when
it admits one with strictly identity counit. -/
theorem hasRightAdjointRightInverse_iff_strict_of_isofibration (K : InfinityCosmos C)
    {p : B ⟶ A} (hp : K.isofibrations p) :
    HasRightAdjointRightInverse (ofHom p) ↔
      Nonempty (StrictRightAdjointRightInverse (ofHom p)) := by
  constructor
  · rintro ⟨g, adj, h⟩
    obtain ⟨s, _⟩ := exists_strictRightAdjointRightInverse K hp adj
    exact ⟨s⟩
  · rintro ⟨s⟩
    exact ⟨s.right, s.adjunction, by rw [s.counit_eq]; infer_instance⟩

-- The first projection of the square of the walking isomorphism.
-- Force the input right adjoint to factor through the point, so that
-- a strict section necessarily differs from it.
open SSet Limits MorphismProperty in
open scoped Simplicial in
example :
    let I : QCat.{0} := ⟨coherentIso, inferInstance⟩
    ∃ h : Quasicategory (I.obj ⨯ I.obj),
      let D : QCat.{0} := ⟨_, h⟩
      let p : D ⟶ I := ObjectProperty.homMk prod.fst
      ¬ Mono p ∧ ∃ (g : of I ⟶ of D) (adj : Bicategory.Adjunction (ofHom p) g)
        (s : StrictRightAdjointRightInverse (ofHom p)) (β : g ≅ s.right),
        IsIso adj.counit ∧ g ≫ ofHom p ≠ 𝟙 (of I) ∧ g ≠ s.right ∧
          β.hom ▷ ofHom p ≫ eqToHom s.isSection = adj.counit ∧
          s.adjunction.unit = adj.unit ≫ ofHom p ◁ β.hom := by
  intro I
  let : Quasicategory I.obj := I.property
  have hp : quasicategoryIsofibrations (prod.fst : I.obj ⨯ I.obj ⟶ I.obj) :=
    quasicategoryIsofibrations.of_isPullback (IsPullback.of_hasBinaryProduct' _ _).flip
      (quasicategoryIsofibrations_terminal_from coherentIso)
  let : InnerFibration (prod.fst : I.obj ⨯ I.obj ⟶ I.obj) :=
    ((quasicategoryIsofibrations_iff _).1 hp).1
  refine ⟨quasicategory_of_innerFibration (prod.fst : I.obj ⨯ I.obj ⟶ I.obj), ?_⟩
  intro D p
  let Y : QCat.{0} := ⟨⊤_ SSet, (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2
    ⟨innerFibrations.of_isIso _⟩⟩
  let q : I ⟶ Y := ObjectProperty.homMk (terminal.from coherentIso)
  have hq (t : Y ⟶ I) : q ≫ t ≠ 𝟙 I := by
    intro e
    let : IsSplitMono q := IsSplitMono.mk' ⟨t, e⟩
    let f := (ObjectProperty.ι Quasicategory).map q
    have he : SSet.yonedaEquiv.symm coherentIso.x₀.{0} = SSet.yonedaEquiv.symm coherentIso.x₁ :=
      (cancel_mono f).1 (terminal.hom_ext _ _)
    exact Bool.false_ne_true (congrArg (fun x : coherentIso.{0} _⦋0⦌ ↦
      WalkingIso.equivBool (x.obj 0)) (SSet.yonedaEquiv.symm.injective he))
  have hqeq : IsRepresentableEquivalence q :=
    (QCat.categoricalEquivalences_iff_representable q).1
      (categoricalEquivalence_of_rlp_monomorphisms coherentIso.rlp_terminal_from)
  let d := equivalenceOfRepresentableEquivalence quasicategoryInfinityCosmos hqeq
  constructor
  · intro hm
    let a (t : I ⟶ I) : I ⟶ D := ObjectProperty.homMk (prod.lift (𝟙 _) t.hom)
    let π : D ⟶ I := ObjectProperty.homMk prod.snd
    have ha (t : I ⟶ I) : a t ≫ p = 𝟙 I :=
      ObjectProperty.hom_ext _ (prod.lift_fst _ _)
    have hb (t : I ⟶ I) : a t ≫ π = t :=
      ObjectProperty.hom_ext _ (prod.lift_snd _ _)
    have e := (cancel_mono p).1 ((ha (q ≫ d.inv)).trans (ha (𝟙 I)).symm)
    exact hq d.inv ((hb _).symm.trans ((congrArg (· ≫ π) e).trans (hb _)))
  have hpeq : IsRepresentableEquivalence p :=
    (QCat.categoricalEquivalences_iff_representable p).1
      (categoricalEquivalence_of_rlp_monomorphisms
        ((monomorphisms SSet).rlp.of_isPullback (IsPullback.of_hasBinaryProduct' _ _).flip
          coherentIso.rlp_terminal_from))
  let e := equivalenceOfRepresentableEquivalence quasicategoryInfinityCosmos hpeq
  let g := (ofHom q ≫ d.inv) ≫ e.inv
  let γ : g ≅ e.inv := whiskerRightIso d.unit.symm e.inv ≪≫ λ_ e.inv
  let adj : Bicategory.Adjunction (ofHom p) g := transportRightAdjoint e.adj γ
  have : IsIso adj.counit := by
    change IsIso (γ.hom ▷ e.hom ≫ e.counit.hom)
    infer_instance
  have hn : g ≫ ofHom p ≠ 𝟙 (of I) := by
    intro h
    apply hq (d.inv ≫ e.inv ≫ ofHom p)
    simp only [g, Strict.assoc] at h
    exact h
  obtain ⟨s, β, hβ, _, hu⟩ := exists_strictRightAdjointRightInverse
    quasicategoryInfinityCosmos (p := p) hp adj
  exact ⟨g, adj, s, β, inferInstance, hn,
    fun h ↦ hn ((congrArg (· ≫ ofHom p) h).trans s.isSection), congrArg Iso.hom hβ, hu⟩

end

end LeanFormalizations.InfinityCosmos.HomotopyTwoCategory
