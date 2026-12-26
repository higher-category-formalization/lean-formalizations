module

import LeanFormalizations.InfinityCosmos.TwoCellIntervalRepresentatives
import LeanFormalizations.InfinityCosmos.QuasicategoryInfinityCosmos
import Mathlib.CategoryTheory.SingleObj

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite SimplicialCategory SSet
open scoped Simplicial Bicategory
open LeanFormalizations.InfinityCosmos
open HomotopyTwoCategory HomotopyTwoCategory.Representatives
open SSet.HomotopyCategory (homMk)

namespace LeanFormalizations.InfinityCosmos.TwoCellIntervalRepresentativesTests

universe v u

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {X A : C}

example (K : InfinityCosmos C) {f g : X ⟶ A} (α : ofHom f ⟶ ofHom g) :
    ∃ r : IntervalRepresentative f g, r.twoCell = α :=
  exists_intervalRepresentative K α

example (K : InfinityCosmos C) {f g : X ⟶ A} (α : ofHom f ⟶ ofHom g) :
    ∃ t : IntervalCotensorRepresentative (K.cotensor Δ[1] A) f g,
      (intervalCotensorEquiv (K.cotensor Δ[1] A) f g t).twoCell = α :=
  exists_intervalCotensorRepresentative K α

example (K : InfinityCosmos C) {f g : X ⟶ A} (r s : IntervalRepresentative f g) :
    r.twoCell = s.twoCell ↔ Truncated.HomotopicL r.edge.toTruncated s.edge.toTruncated :=
  r.twoCell_eq_iff_homotopicL K s

example (K : InfinityCosmos C) {f g : X ⟶ A} (r s : IntervalRepresentative f g) :
    r.twoCell = s.twoCell ↔ Truncated.HomotopicR r.edge.toTruncated s.edge.toTruncated :=
  r.twoCell_eq_iff_homotopicR K s

example (K : InfinityCosmos C) {f g : X ⟶ A} (α : ofHom f ≅ ofHom g) :
    ∃ r : CoherentRepresentative f g, r.twoCell = α.hom :=
  exists_coherentRepresentative K α

example (K : InfinityCosmos C) {f g : X ⟶ A} (α : ofHom f ≅ ofHom g) :
    ∃ t : CoherentCotensorRepresentative K f g,
      (coherentCotensorEquiv K f g t).twoCell = α.hom :=
  exists_coherentCotensorRepresentative K α

example (K : InfinityCosmos C) {f g : X ⟶ A} (r : CoherentRepresentative f g) :
    IsIso r.twoCell :=
  r.isIso_twoCell K

example (K : InfinityCosmos C) {f g : X ⟶ A} (r s : CoherentRepresentative f g) :
    r.twoCell = s.twoCell ↔
      Truncated.HomotopicL r.restriction.edge.toTruncated s.restriction.edge.toTruncated :=
  r.twoCell_eq_iff_homotopicL K s

example (K : InfinityCosmos C) {f g : X ⟶ A} (r s : CoherentRepresentative f g) :
    r.twoCell = s.twoCell ↔
      Truncated.HomotopicR r.restriction.edge.toTruncated s.restriction.edge.toTruncated :=
  r.twoCell_eq_iff_homotopicR K s

example (_K : InfinityCosmos C) {f g : X ⟶ A} (r : CoherentRepresentative f g) :
    r.restriction.edge.edge = (coherentIso.hom.map r.1).edge :=
  r.restriction_edge

-- A moving nonidentity arrow of the native quasicategory cosmos.
private def P : QCat.{0} :=
  ⟨𝟙_ SSet.{0}, by
    let : IsIso (terminal.from (𝟙_ SSet.{0})) :=
      isIso_of_isTerminal CartesianMonoidalCategory.isTerminalTensorUnit terminalIsTerminal _
    exact (quasicategory_iff_innerFibration _).2
      ((innerFibration_iff _).2 (innerFibrations.of_isIso _))⟩

private def B : QCat.{0} := ⟨nerve (Fin 2), inferInstance⟩

private def jB : B.obj ≅ sHom P B :=
  (MonoidalClosed.unitNatIso (C := SSet.{0})).app B.obj

private def b0 : P ⟶ B :=
  (homEquiv' P B).symm (jB.hom.app (op ⦋0⦌) (nerveEquiv.symm 0))

private def b1 : P ⟶ B :=
  (homEquiv' P B).symm (jB.hom.app (op ⦋0⦌) (nerveEquiv.symm 1))

private def bEdge : (sHom P B).Edge (homEquiv' P B b0) (homEquiv' P B b1) :=
  ((nerve.edgeMk (homOfLE (show (0 : Fin 2) ≤ 1 by decide))).map jB.hom).ofEq
    (by
      simp only [b0, Equiv.apply_symm_apply]
      rfl)
    (by
      simp only [b1, Equiv.apply_symm_apply]
      rfl)

private def bRep : IntervalRepresentative b0 b1 := IntervalRepresentative.fromEdge bEdge

example : bRep.edge = bEdge := IntervalRepresentative.fromEdge_edge bEdge

example : b0 ≠ b1 := by
  intro h
  have hxy : jB.hom.app (op ⦋0⦌) (nerveEquiv.symm (0 : Fin 2)) =
      jB.hom.app (op ⦋0⦌) (nerveEquiv.symm 1) :=
    (homEquiv' P B).symm.injective h
  have hinj : Function.Injective (jB.hom.app (op ⦋0⦌)) :=
    (mono_iff_injective _).mp inferInstance
  exact (by decide : (0 : Fin 2) ≠ 1) (nerveEquiv.symm.injective (hinj hxy))

example :
    let T := quasicategoryInfinityCosmos.{0}.cotensor Δ[1] B
    ∃ t : IntervalCotensorRepresentative T b0 b1,
      (intervalCotensorEquiv T b0 b1 t).edge = bEdge ∧
      T.homEquiv P t.1 = bRep.1 := by
  let T := quasicategoryInfinityCosmos.{0}.cotensor Δ[1] B
  let E := intervalCotensorEquiv T b0 b1
  have h := E.apply_symm_apply bRep
  refine ⟨E.symm bRep, ?_, ?_⟩
  · exact (congrArg IntervalRepresentative.edge h).trans (IntervalRepresentative.fromEdge_edge bEdge)
  · exact (intervalCotensorEquiv_family T (E.symm bRep)).symm.trans
      (congrArg Subtype.val h)

-- The actual walking coherent isomorphism with the source and target distinct.
private def J : QCat.{0} :=
  ⟨coherentIso.{0}, by
    change (nerve (WalkingIso.{0})).Quasicategory
    infer_instance⟩

private def jJ : J.obj ≅ sHom P J :=
  (MonoidalClosed.unitNatIso (C := SSet.{0})).app J.obj

private def j0 : P ⟶ J :=
  (homEquiv' P J).symm (jJ.hom.app (op ⦋0⦌) coherentIso.x₀)

private def j1 : P ⟶ J :=
  (homEquiv' P J).symm (jJ.hom.app (op ⦋0⦌) coherentIso.x₁)

private def jRep : CoherentRepresentative j0 j1 :=
  ⟨jJ.hom, by
    simp only [j0, Equiv.apply_symm_apply]
    rfl, by
    simp only [j1, Equiv.apply_symm_apply]
    rfl⟩

example : j0 ≠ j1 := by
  intro h
  have hxy : jJ.hom.app (op ⦋0⦌) coherentIso.x₀ =
      jJ.hom.app (op ⦋0⦌) coherentIso.x₁ :=
    (homEquiv' P J).symm.injective h
  have hinj : Function.Injective (jJ.hom.app (op ⦋0⦌)) :=
    (mono_iff_injective _).mp inferInstance
  have hv := hinj hxy
  change nerveEquiv.symm WalkingIso.zero.{0} = nerveEquiv.symm WalkingIso.one.{0} at hv
  have hb := congrArg WalkingIso.equivBool (nerveEquiv.symm.injective hv)
  change false = true at hb
  exact Bool.false_ne_true hb

example : IsIso jRep.twoCell :=
  jRep.isIso_twoCell quasicategoryInfinityCosmos

example : jRep.restriction.edge.edge = (coherentIso.hom.map jJ.hom).edge :=
  jRep.restriction_edge

example :
    ∃ t : CoherentCotensorRepresentative quasicategoryInfinityCosmos.{0} j0 j1,
      (coherentCotensorEquiv quasicategoryInfinityCosmos j0 j1 t).1 = jJ.hom ∧
      (coherentCotensorEquiv quasicategoryInfinityCosmos j0 j1 t).twoCell = jRep.twoCell := by
  let E := coherentCotensorEquiv quasicategoryInfinityCosmos.{0} j0 j1
  have h := E.apply_symm_apply jRep
  exact ⟨E.symm jRep, congrArg Subtype.val h, congrArg CoherentRepresentative.twoCell h⟩

-- Distinct parallel edges in the nerve of a one-object category are not homotopic.
private abbrev z := SingleObj.star ℕ
private abbrev twoArrow : z ⟶ z := (SingleObj.toEnd ℕ (2 : ℕ)).asHom

example : homMk (nerve.edgeMk (𝟙 z)) ≠ homMk (nerve.edgeMk twoArrow) := by
  intro h
  obtain ⟨H⟩ := (homMk_eq_iff_homotopicL _ _).1 h
  have H' : Edge.CompStruct (nerve.edgeMk (𝟙 z)) (Edge.id _)
      (nerve.edgeMk twoArrow) := Edge.CompStruct.ofTruncated H
  rw [← nerve.edgeMk_id] at H'
  have h' := (nerve.nonempty_compStruct_iff (𝟙 z) (𝟙 z) twoArrow).1 ⟨H'⟩
  rw [Category.id_comp] at h'
  have hEnd : (1 : End z) = SingleObj.toEnd ℕ (2 : ℕ) :=
    congrArg (fun f : z ⟶ z => End.of f) h'
  exact (by decide : (1 : ℕ) ≠ 2) ((SingleObj.toEnd ℕ).injective
    ((map_one (SingleObj.toEnd ℕ)).trans hEnd))

end

end LeanFormalizations.InfinityCosmos.TwoCellIntervalRepresentativesTests
