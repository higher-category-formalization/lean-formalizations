module

public import LeanFormalizations.InfinityCosmos.HomotopyTwoCategoryEquivalence
public import LeanFormalizations.Quasicategories.FilteredCategoricalEquivalence

import LeanFormalizations.Quasicategories.CategoricalEquivalences
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
# Lifting invertible 2-cells in the homotopy 2-category

Riehl–Verity, *Elements of ∞-Category Theory*, Definition B.4.4.
An isofibration lifts a specified isomorphism with a fixed source.
The image of the lifted isomorphism agrees with the original one after
transport along the equality of targets.

We use the homotopy-category and edge APIs of Mathlib's
[`SimplicialSet/HomotopyCat.lean`](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/HomotopyCat.lean#L549-L605)
by Mario Carneiro, Emily Riehl and Joël Riou (copyright (c) 2024 Mario
Carneiro and Emily Riehl) and
[`Quasicategory/TwoTruncated.lean`](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/Quasicategory/TwoTruncated.lean#L241-L296)
by Julian Komaromy and Joël Riou (copyright (c) 2025 Julian Komaromy).
All rights reserved. Mathlib is licensed under Apache-2.0 (see
`LICENSES/Mathlib-Apache-2.0.txt`). Original contributions are licensed
under MIT OR Apache-2.0.
-/

@[expose] public section

open CategoryTheory Enriched Limits Opposite SimplicialCategory
open scoped Simplicial

universe u v

noncomputable section

namespace SSet

open LeanFormalizations.Quasicategories

private theorem homMk_comp_eqToHom {Y : SSet.{u}} {x y z : Y _⦋0⦌} (d : Edge x y)
    (h : y = z) :
    HomotopyCategory.homMk d ≫ eqToHom (congrArg HomotopyCategory.mk h) =
      HomotopyCategory.homMk (d.ofEq rfl h) := by
  cases h
  exact Category.comp_id _

/-- Lift a specified isomorphism in the homotopy category, with fixed source
and exact image after identifying the new target. -/
theorem quasicategoryIsofibrations.exists_liftIso {X Y : SSet.{u}} [Y.Quasicategory]
    {p : X ⟶ Y} (hp : quasicategoryIsofibrations p)
    {x : X.HomotopyCategory} {y : Y.HomotopyCategory}
    (e : (mapHomotopyCategory p).obj x ≅ y) :
    ∃ (x' : X.HomotopyCategory) (h : (mapHomotopyCategory p).obj x' = y) (d : x ≅ x'),
      (mapHomotopyCategory p).mapIso d ≪≫ eqToIso h = e := by
  obtain ⟨x, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective x
  obtain ⟨y, rfl⟩ := HomotopyCategory.objEquiv.symm.surjective y
  obtain ⟨b, hb₀, hb₁, he⟩ := exists_coherentIso_representing_iso
    (x := p.app (op ⦋0⦌) x) (y := y) e
  let a := yonedaEquiv.symm x
  have sq : CommSq a coherentIso.sourceInclusion p b := ⟨by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, show yonedaEquiv a = x from Equiv.apply_symm_apply _ _,
      yonedaEquiv_comp, coherentIso.sourceInclusion_eq_const, yonedaEquiv_const, hb₀]⟩
  have := ((quasicategoryIsofibrations_iff p).1 hp).2.sq_hasLift sq
  have h₀ : sq.lift.app (op ⦋0⦌) coherentIso.x₀ = x := by
    have t := congrArg (fun k : Δ[0] ⟶ X ↦ yonedaEquiv k) sq.fac_left
    simpa only [yonedaEquiv_comp, coherentIso.sourceInclusion_eq_const,
      yonedaEquiv_const, a, Equiv.apply_symm_apply] using t
  let x' := sq.lift.app (op ⦋0⦌) coherentIso.x₁
  have h₁ : p.app (op ⦋0⦌) x' = y :=
    (congrArg (fun k ↦ k.app (op ⦋0⦌) coherentIso.x₁) sq.fac_right).trans hb₁
  let c : Edge x x' := (coherentIso.hom.map sq.lift).ofEq h₀ rfl
  let i : c.InvStruct := (coherentIso.invStructHom.map sq.lift).ofEq rfl
  let d : HomotopyCategory.mk x ≅ HomotopyCategory.mk x' :=
    ⟨HomotopyCategory.homMk c, HomotopyCategory.homMk i.inv,
      by simpa using HomotopyCategory.homMk_comp_homMk i.homInvId,
      by simpa using HomotopyCategory.homMk_comp_homMk i.invHomId⟩
  refine ⟨HomotopyCategory.mk x', congrArg HomotopyCategory.mk h₁, d, Iso.ext ?_⟩
  change HomotopyCategory.homMk (c.map p) ≫ eqToHom (congrArg HomotopyCategory.mk h₁) = _
  rw [homMk_comp_eqToHom (c.map p) h₁, ← he]
  apply congrArg HomotopyCategory.homMk
  apply Edge.ext
  exact congrArg (fun k ↦ k.app (op ⦋1⦌) coherentIso.hom.edge) sq.fac_right

end SSet

namespace LeanFormalizations.InfinityCosmos.HomotopyTwoCategory

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {T X Y : C}

private theorem homFunctor_obj_bijective (T X : C) :
    Function.Bijective (homFunctor T X).obj :=
  ((homEquiv' T X).trans SSet.HomotopyCategory.objEquiv.symm).bijective

/-- An isofibration of an ∞-cosmos is a 2-categorical isofibration
(Elements B.4.4). Lift the given invertible 2-cell at its specified
source. The lifted cell right-whiskers to the original one after the
identification of its target. -/
theorem exists_liftIso_of_isofibration (K : InfinityCosmos C)
    {p : X ⟶ Y} (hp : K.isofibrations p) {u : of T ⟶ of X} {v : of T ⟶ of Y}
    (α : u ≫ ofHom p ≅ v) :
    ∃ (u' : of T ⟶ of X) (h : u' ≫ ofHom p = v) (β : u ≅ u'),
      Bicategory.whiskerRightIso β (ofHom p) ≪≫ eqToIso h = α := by
  let := K.functorSpaceQuasicategory T X
  let := K.functorSpaceQuasicategory T Y
  let q : sHom T X ⟶ sHom T Y := (eCoyoneda SSet.{v} T).map p
  have hq : SSet.quasicategoryIsofibrations q := K.representable_isofibration T hp
  let P := Bicategory.postcomp (of T) (ofHom p) ⋙ homFunctor T Y
  have lift : ∀ (t : of T ⟶ of X) (y : (sHom T Y).HomotopyCategory) (e : P.obj t ≅ y),
      ∃ (t' : of T ⟶ of X) (h : P.obj t' = y) (d : t ≅ t'),
        P.mapIso d ≪≫ eqToIso h = e := by
    dsimp only [P]
    rw [postcomp_comp_homFunctor]
    intro t y e
    obtain ⟨x', h, d, hd⟩ := hq.exists_liftIso
      (x := (homFunctor T X).obj t) (y := y) e
    obtain ⟨t', rfl⟩ := (homFunctor_obj_bijective T X).surjective x'
    refine ⟨t', h, (homFunctor T X).preimageIso d, ?_⟩
    have hd' : (homFunctor T X).mapIso ((homFunctor T X).preimageIso d) = d :=
      Iso.ext ((homFunctor T X).map_preimage d.hom)
    exact (congrArg (fun i ↦ (SSet.mapHomotopyCategory q).mapIso i ≪≫ eqToIso h) hd').trans hd
  obtain ⟨u', h, β, hβ⟩ := lift u _ ((homFunctor T Y).mapIso α)
  have hu' : u' ≫ ofHom p = v := (homFunctor_obj_bijective T Y).injective h
  refine ⟨u', hu', β, (homFunctor T Y).mapIso_injective ?_⟩
  rw [Functor.mapIso_trans, eqToIso_map]
  exact hβ

-- Lift the isomorphism from the identity of the walking isomorphism to
-- a constant endofunctor along the first projection of its square. The
-- diagonal is the given source lift, and both pairs of endpoints differ.
open SSet in
example :
    let I : QCat.{0} := ⟨coherentIso, inferInstance⟩
    ∃ h : Quasicategory (I.obj ⨯ I.obj),
      let D : QCat.{0} := ⟨_, h⟩
      let p : D ⟶ I := ObjectProperty.homMk prod.fst
      let u : I ⟶ D := ObjectProperty.homMk (prod.lift (𝟙 _) (𝟙 _))
      ∃ (v : of I ⟶ of I) (α : ofHom u ≫ ofHom p ≅ v)
        (u' : of I ⟶ of D) (hu' : u' ≫ ofHom p = v) (β : ofHom u ≅ u'),
        ofHom u ≫ ofHom p ≠ v ∧ ofHom u ≠ u' ∧
          Bicategory.whiskerRightIso β (ofHom p) ≪≫ eqToIso hu' = α := by
  intro I
  let : Quasicategory I.obj := I.property
  have hp : quasicategoryIsofibrations (prod.fst : I.obj ⨯ I.obj ⟶ I.obj) :=
    quasicategoryIsofibrations.of_isPullback (IsPullback.of_hasBinaryProduct' _ _).flip
      (quasicategoryIsofibrations_terminal_from coherentIso)
  let : InnerFibration (prod.fst : I.obj ⨯ I.obj ⟶ I.obj) :=
    ((quasicategoryIsofibrations_iff _).1 hp).1
  refine ⟨quasicategory_of_innerFibration (prod.fst : I.obj ⨯ I.obj ⟶ I.obj), ?_⟩
  intro D p u
  have hp' : quasicategoryInfinityCosmos.isofibrations p := hp
  let Y : QCat.{0} := ⟨⊤_ SSet, (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2
    ⟨innerFibrations.of_isIso _⟩⟩
  let f : I ⟶ Y := ObjectProperty.homMk (terminal.from coherentIso)
  have hf : IsRepresentableEquivalence f :=
    (QCat.categoricalEquivalences_iff_representable f).1
      (categoricalEquivalence_of_rlp_monomorphisms coherentIso.rlp_terminal_from)
  let e := equivalenceOfRepresentableEquivalence quasicategoryInfinityCosmos hf
  have hu : u ≫ p = 𝟙 I := by
    apply ObjectProperty.hom_ext
    exact prod.lift_fst _ _
  let α : ofHom u ≫ ofHom p ≅ ofHom f ≫ e.inv :=
    eqToIso (show ofHom u ≫ ofHom p = 𝟙 (of I) from hu) ≪≫ e.unit
  have hn : ofHom u ≫ ofHom p ≠ ofHom f ≫ e.inv := by
    intro he
    let : IsSplitMono f := IsSplitMono.mk' ⟨e.inv, he.symm.trans hu⟩
    let q := (ObjectProperty.ι Quasicategory).map f
    have hx : SSet.yonedaEquiv.symm coherentIso.x₀.{0} = SSet.yonedaEquiv.symm coherentIso.x₁ :=
      (cancel_mono q).1 (terminal.hom_ext _ _)
    exact Bool.false_ne_true (congrArg (fun x : coherentIso.{0} _⦋0⦌ ↦
      WalkingIso.equivBool (x.obj 0)) (SSet.yonedaEquiv.symm.injective hx))
  obtain ⟨u', h, β, hβ⟩ := exists_liftIso_of_isofibration quasicategoryInfinityCosmos
    (p := p) hp' α
  exact ⟨_, α, u', h, β, hn, fun e ↦ hn ((congrArg (· ≫ ofHom p) e).trans h), hβ⟩

end LeanFormalizations.InfinityCosmos.HomotopyTwoCategory

end
