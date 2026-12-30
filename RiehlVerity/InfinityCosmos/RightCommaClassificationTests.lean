module

import RiehlVerity.InfinityCosmos.RightCommaClassification
import LeanFormalizations.CompleteSegalSpaces.ModelCosmologicalBiequivalence
import RiehlVerity.InfinityCosmos.CosmologicalAdjunctionTransport

/-!
# The counit class and its transposing maps

Test existence of a fibered equivalence for the fixed pair in each
model. This makes no comparison of chosen equivalences or their spaces.
-/

open CategoryTheory Limits SimplicialCategory SSet
open scoped Bicategory

universe u v

namespace LeanFormalizations.RightCommaClassificationTests

open InfinityCosmos HomotopyTwoCategory CompleteSegalSpaces

noncomputable section

variable {D : Type u} [Category.{v} D] [SimplicialCategory D] {A B X : D}
    (K : InfinityCosmos D) (f : B ⟶ A) (r : A ⟶ B)

private theorem any_representative (a : Bicategory.Adjunction (ofHom f) (ofHom r))
    (y : CommaMap K f (𝟙 A) (ofHom (commaP0 K (𝟙 B) r)) (ofHom (commaP1 K (𝟙 B) r)))
    (hy : (rightCommaClassification K f (𝟙 A) r).symm (Quotient.mk _ y) = a.counit) :
    ∃ e : Bicategory.Equivalence (of (rightRepresentation K r)) (of (leftRepresentation K f)),
      e.hom = ofHom (rightLiftingCommaSliceHomOfRealization K f (𝟙 A) r y) :=
  (isAbsKan_iff_rightCommaEquivalence K f (𝟙 A) r a.counit y
    (by rw [← hy, Equiv.apply_symm_apply])).mp ⟨AbsoluteLiftingAdjunction.isAbsoluteRightKanLift a⟩

private theorem every_cell (a : Bicategory.Adjunction (ofHom f) (ofHom r))
    {b : of X ⟶ of B} {c : of X ⟶ of A} (χ : b ⟶ c ≫ ofHom r) :
    ∃ m : CommaMap K (𝟙 B) r b c,
      (ρ_ b).inv ≫ commaPastedCell K (𝟙 B) r b c m = χ ∧
      commaPastedCell K f (𝟙 A) b c (rightLiftingCommaMapComp K f (𝟙 A) r m
        (rightLiftingCommaMap K f (𝟙 A) r a.counit)) ≫ (ρ_ c).hom =
        a.homEquiv₂.symm χ := by
  obtain ⟨q, hq⟩ := (commaClassification K (𝟙 B) r b c).surjective ((ρ_ b).hom ≫ χ)
  have hm : (ρ_ b).inv ≫ commaPastedCell K (𝟙 B) r b c q.out = χ := by
    erw [← commaClassification_mk, Quotient.out_eq, hq, Iso.inv_hom_id_assoc]
  exact ⟨q.out, hm, transposingEquivalence_pastedCell K f r a χ q.out hm⟩

attribute [local instance high + 1] nativeQCatEnrichment nativeNerveQCatEnrichedCategory

private abbrev Q := quasicategoryInfinityCosmos.{u}
private abbrev S := completeSegalSpaceInfinityCosmos.{u}

private theorem rowZero {X Y : CompleteSegalSpace.{u}} (p : X ⟶ Y) (q : Y ⟶ X) :
    CommaRightRepresentedBy S p (𝟙 Y) q ↔
      CommaRightRepresentedBy Q (rowZeroOnCompleteSegalSpaces.map p) (𝟙 _)
        (rowZeroOnCompleteSegalSpaces.map q) :=
  (adjunction_iff_commaEquivalence S p q).symm.trans
    ((rowZero_nonempty_adjunction_iff p q).trans (adjunction_iff_commaEquivalence Q _ _))

private theorem coherent {X Y : QCat.{u}} (p : X ⟶ Y) (q : Y ⟶ X) :
    CommaRightRepresentedBy Q p (𝟙 Y) q ↔
      CommaRightRepresentedBy S (coherentNerveOnQCat.map p) (𝟙 _)
        (coherentNerveOnQCat.map q) :=
  (adjunction_iff_commaEquivalence Q p q).symm.trans
    ((coherentNerve_nonempty_adjunction_iff p q).trans (adjunction_iff_commaEquivalence S _ _))

private theorem walking :
    let I : QCat.{0} := ⟨coherentIso, inferInstance⟩
    let T : QCat.{0} := ⟨⊤_ SSet, (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2
      ⟨innerFibrations.of_isIso _⟩⟩
    let p : I ⟶ T := ObjectProperty.homMk (terminal.from coherentIso)
    ∃ q : T ⟶ I, CommaRightRepresentedBy Q p (𝟙 T) q ∧
      CommaRightRepresentedBy S (coherentNerveOnQCat.map p) (𝟙 _)
        (coherentNerveOnQCat.map q) := by
  intro I T p
  have hp : IsRepresentableEquivalence p :=
    (QCat.categoricalEquivalences_iff_representable p).mp
      (categoricalEquivalence_of_rlp_monomorphisms coherentIso.rlp_terminal_from)
  let e := equivalenceOfRepresentableEquivalence Q hp
  let q : T ⟶ I := e.inv
  have h := (adjunction_iff_commaEquivalence Q p q).mp ⟨e.adj⟩
  exact ⟨q, h, (coherent p q).mp h⟩

end

end LeanFormalizations.RightCommaClassificationTests
