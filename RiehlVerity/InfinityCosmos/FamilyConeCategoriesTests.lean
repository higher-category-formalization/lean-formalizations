module

import RiehlVerity.InfinityCosmos.FamilyConeCategories
import LeanFormalizations.InfinityCosmos.QuasicategoryInfinityCosmos
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

/-!
The walking-arrow test uses the same closed-unit identification as
`EligibleAdjunctionRepresentativesTests`. For a one-point diagram with
value 1 and summit 0, there is a cone but no cocone.

Mathlib (Apache-2.0, see LICENSES/Mathlib-Apache-2.0.txt):
[closed unit](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Monoidal/Closed/Basic.lean#L221-L240)
by Kim Morrison, Bhavik Mehta, Daniel Carranza and Joël Riou,
[nerve edges](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/Nerve.lean#L163-L186)
by Joël Riou and [nerve quasicategories](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/Quasicategory/Nerve.lean#L27-L34)
by Johan Commelin, Emily Riehl and Nick Ward.
-/

open CategoryTheory Limits MonoidalCategory SimplicialCategory SSet
open scoped Bicategory Simplicial

namespace LeanFormalizations.FamilyConeCategoriesTests

open InfinityCosmos HomotopyTwoCategory Quasicategories FamilyCones

noncomputable section

private def pt : QCat.{0} :=
  ⟨𝟙_ SSet, (quasicategory_iff_of_isTerminal (𝟙 _) CartesianMonoidalCategory.isTerminalTensorUnit).2
    ⟨innerFibrations.of_isIso _⟩⟩

private def I : QCat.{0} := ⟨nerve (Fin 2), inferInstance⟩
private abbrev K : InfinityCosmos QCat.{0} := quasicategoryInfinityCosmos
private abbrev T := K.cotensor (𝟙_ SSet.{0}) I
private abbrev e : nerve (Fin 2) ≅ sHom pt I :=
  (MonoidalClosed.unitNatIso (C := SSet)).app (nerve (Fin 2))

private abbrev obj (n : Fin 2) : of pt ⟶ of I :=
  ofHom ((homEquiv' pt I).symm (e.hom.app (Opposite.op ⦋0⦌) (nerveEquiv.symm n)))

private theorem coord (n : Fin 2) :
    homEquiv' pt I (obj n) = e.hom.app (Opposite.op ⦋0⦌) (nerveEquiv.symm n) :=
  Equiv.apply_symm_apply _ _

private abbrev d : pt ⟶ T.obj := obj 1 ≫ T.diagonal

private theorem has_cone :
    Nonempty (CommaMap K T.diagonal d (obj 0) (𝟙 (of pt))) := by
  have f : obj 0 ⟶ obj 1 := by
    refine twoCellEquiv.symm ?_
    rw [coord, coord]
    let w : (nerve (Fin 2)).Edge (nerveEquiv.symm 0) (nerveEquiv.symm 1) :=
      nerve.edgeMk (homOfLE (show (0 : Fin 2) ≤ 1 by decide))
    exact HomotopyCategory.homMk (w.map e.hom)
  let c := (familyConeCells K T.diagonal d (obj 0)).symm (f ▷ ofHom T.diagonal)
  exact ⟨Quotient.out c⟩

private theorem no_cocone :
    IsEmpty (CommaMap K d T.diagonal (𝟙 (of pt)) (obj 0)) := by
  constructor
  intro z
  let c : obj 1 ≫ ofHom T.diagonal ⟶ obj 0 ≫ ofHom T.diagonal :=
    familyCoconeCells K T.diagonal d (obj 0) ⟦z⟧
  let U := SimplicialCotensor.unit I
  let r : T.obj ⟶ I := T.restrict U (𝟙 _)
  have hr : T.diagonal ≫ r = 𝟙 I := by
    change U.restrict T (CartesianMonoidalCategory.toUnit _) ≫ T.restrict U (𝟙 _) = 𝟙 U.obj
    erw [← SimplicialCotensor.restrict_comp, CartesianMonoidalCategory.toUnit_unit,
      Category.comp_id, SimplicialCotensor.restrict_id]
    rfl
  have hv (n : Fin 2) : (obj n ≫ ofHom T.diagonal) ≫ ofHom r = obj n := by
    change ((show pt ⟶ I from obj n) ≫ T.diagonal) ≫ r = _
    erw [Category.assoc, hr, Category.comp_id]
  have w : obj 1 ⟶ obj 0 := eqToHom (hv 1).symm ≫ (c ▷ ofHom r) ≫ eqToHom (hv 0)
  have m := (mapHomotopyCategory e.inv).map (twoCellEquiv w)
  have hp (n : Fin 2) : e.inv.app _ (homEquiv' pt I (obj n)) = nerveEquiv.symm n := by
    rw [coord]
    exact ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id _) _
  change HomotopyCategory.mk (e.inv.app _ (homEquiv' pt I (obj 1))) ⟶
    HomotopyCategory.mk (e.inv.app _ (homEquiv' pt I (obj 0))) at m
  rw [hp, hp] at m
  obtain ⟨a, _⟩ := exists_edge_of_homotopyCategory_hom m
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) (leOfHom (nerve.homEquiv a))

private theorem external_fiber :
    ∀ (b : pt ⟶ DiagramLimits.cones K (𝟙_ SSet.{0}) I (𝟙 _))
      (_ : b ≫ commaP1 K T.diagonal (𝟙 _) = d),
    ∃! z : pt ⟶ DiagramLimits.cones K (𝟙_ SSet.{0}) I d,
      z ≫ commaP1 K T.diagonal d = 𝟙 pt ∧
      z ≫ mapCones K T.diagonal d (𝟙 _) d (Category.comp_id d).symm = b := by
  intro b h
  have p := (from_universal K T.diagonal d).1
  exact ⟨p.lift (𝟙 pt) b ((Category.id_comp d).trans h.symm),
    ⟨p.lift_fst .., p.lift_snd ..⟩, fun _ hz ↦ p.hom_ext
      (hz.1.trans (p.lift_fst ..).symm) (hz.2.trans (p.lift_snd ..).symm)⟩

open InternalDiagramRestriction in
private theorem internal_fiber {C : Type*} [Category.{0} C] [SimplicialCategory C]
    [HasBinaryProducts C] {L : InfinityCosmos C} (S : CartesianClosed L)
    {T₀ J A D X : C} (t : IsTerminal T₀) (a : D ⟶ diagrams S J A)
    (u : X ⟶ D) (b : X ⟶ InternalDiagramRestriction.cocones S t J A (𝟙 _))
    (h : b ≫ commaP0 L (𝟙 _) (constant S t J A) = u ≫ a) :
    ∃! z : X ⟶ InternalDiagramRestriction.cocones S t J A a,
      z ≫ commaP0 L a (constant S t J A) = u ∧
      z ≫ mapCocones L (constant S t J A) a (𝟙 _) a (Category.comp_id a).symm = b := by
  have p := (from_universal L (constant S t J A) a).2
  exact ⟨p.lift u b h.symm, ⟨p.lift_fst .., p.lift_snd ..⟩, fun _ hz ↦ p.hom_ext
    (hz.1.trans (p.lift_fst ..).symm) (hz.2.trans (p.lift_snd ..).symm)⟩

end
end LeanFormalizations.FamilyConeCategoriesTests
