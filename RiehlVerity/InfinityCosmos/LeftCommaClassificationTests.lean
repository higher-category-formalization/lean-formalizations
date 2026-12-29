module

import RiehlVerity.InfinityCosmos.LeftCommaClassification
import LeanFormalizations.CompleteSegalSpaces.ModelCosmologicalBiequivalence
import RiehlVerity.InfinityCosmos.CosmologicalAdjunctionTransport
import RiehlVerity.InfinityCosmos.CosmologicalLeftLiftingCommaMap

/-!
# Units and models

Every representative of the unit induces an equivalence. Check transport
of actual representatives for general cosmological functors, then compare
existence for fixed adjoint pairs separately in both models.
-/

open CategoryTheory Limits SimplicialCategory SSet
open scoped Bicategory

universe u v w

namespace LeanFormalizations.LeftCommaClassificationTests

open InfinityCosmos HomotopyTwoCategory CompleteSegalSpaces

noncomputable section

variable {D : Type u} [Category.{v} D] [SimplicialCategory D] {A B X : D}
    (K : InfinityCosmos D) (f : B ⟶ A) (r : A ⟶ B)

private theorem any_representative (a : Bicategory.Adjunction (ofHom f) (ofHom r))
    (y : CommaMap K (𝟙 B) r (ofHom (commaP0 K f (𝟙 A))) (ofHom (commaP1 K f (𝟙 A))))
    (hy : (leftCommaClassification K r (𝟙 B) f).symm (Quotient.mk _ y) = a.unit) :
    ∃ e : Bicategory.Equivalence (of (leftRepresentation K f)) (of (rightRepresentation K r)),
      e.hom = ofHom (leftLiftingCommaSliceHomOfRealization K r (𝟙 B) f y) :=
  (isAbsKan_iff_leftCommaEquivalence K r (𝟙 B) f a.unit y
    (by rw [← hy, Equiv.apply_symm_apply])).mp ⟨a.isAbsoluteLeftKanLift⟩

private theorem adjoint :
    Nonempty (Bicategory.Adjunction (ofHom f) (ofHom r)) ↔
      CommaLeftRepresentedBy K (𝟙 B) r f := by
  rw [commaLeftRepresentedBy_iff_exists_isAbsKan]
  constructor
  · rintro ⟨a⟩
    exact ⟨a.unit, ⟨a.isAbsoluteLeftKanLift⟩⟩
  · rintro ⟨η, hη⟩
    obtain ⟨a, _⟩ := (AbsoluteLiftingAdjunction.unit_iff_isAbsoluteLeftLift
      (f := ofHom f) (r := ofHom r) η).mpr hη
    exact ⟨a⟩

private theorem transport {E : Type w} [Category.{v} E] [SimplicialCategory E]
    {L : InfinityCosmos E} (F : CosmologicalFunctor K L) (g : X ⟶ A) (l : X ⟶ B)
    (y : CommaMap K g f (ofHom (commaP0 K l (𝟙 B))) (ofHom (commaP1 K l (𝟙 B)))) :
    let G := underlyingFunctor F.enriched
    (leftCommaClassification L (G.map f) (G.map g) (G.map l)).symm
        (Quotient.mk _ (F.mapLeftLiftingCommaMap f g l y)) =
      F.mapLeftLiftingCell f g l ((leftCommaClassification K f g l).symm (Quotient.mk _ y)) := by
  intro G
  apply (leftCommaClassification L (G.map f) (G.map g) (G.map l)).injective
  rw [Equiv.apply_symm_apply, eq_comm, leftCommaClassification_eq_mk_iff]
  apply F.mapLeftLiftingCommaMap_pastedCell
  rw [← leftCommaClassification_eq_mk_iff, Equiv.apply_symm_apply]

attribute [local instance high + 1] nativeQCatEnrichment nativeNerveQCatEnrichedCategory

private abbrev Q := quasicategoryInfinityCosmos.{u}
private abbrev S := completeSegalSpaceInfinityCosmos.{u}

private theorem rowZero {X Y : CompleteSegalSpace.{u}} (p : X ⟶ Y) (q : Y ⟶ X) :
    CommaLeftRepresentedBy S (𝟙 X) q p ↔
      CommaLeftRepresentedBy Q (𝟙 _) (rowZeroOnCompleteSegalSpaces.map q)
        (rowZeroOnCompleteSegalSpaces.map p) :=
  (adjoint S p q).symm.trans
    ((rowZero_nonempty_adjunction_iff p q).trans (adjoint Q _ _))

private theorem coherent {X Y : QCat.{u}} (p : X ⟶ Y) (q : Y ⟶ X) :
    CommaLeftRepresentedBy Q (𝟙 X) q p ↔
      CommaLeftRepresentedBy S (𝟙 _) (coherentNerveOnQCat.map q)
        (coherentNerveOnQCat.map p) :=
  (adjoint Q p q).symm.trans
    ((coherentNerve_nonempty_adjunction_iff p q).trans (adjoint S _ _))

private theorem walking :
    let I : QCat.{0} := ⟨coherentIso, inferInstance⟩
    let T : QCat.{0} := ⟨⊤_ SSet, (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2
      ⟨innerFibrations.of_isIso _⟩⟩
    let p : I ⟶ T := ObjectProperty.homMk (terminal.from coherentIso)
    ∃ q : T ⟶ I, CommaLeftRepresentedBy Q (𝟙 I) q p ∧
      CommaLeftRepresentedBy S (𝟙 _) (coherentNerveOnQCat.map q)
        (coherentNerveOnQCat.map p) := by
  intro I T p
  have hp : IsRepresentableEquivalence p :=
    (QCat.categoricalEquivalences_iff_representable p).mp
      (categoricalEquivalence_of_rlp_monomorphisms coherentIso.rlp_terminal_from)
  let e := equivalenceOfRepresentableEquivalence Q hp
  let q : T ⟶ I := e.inv
  have h := (adjoint Q p q).mp ⟨e.adj⟩
  exact ⟨q, h, (coherent p q).mp h⟩

end

end LeanFormalizations.LeftCommaClassificationTests
