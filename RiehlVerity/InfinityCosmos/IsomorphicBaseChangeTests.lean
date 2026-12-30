module

import RiehlVerity.InfinityCosmos.IsomorphicBaseChange
import LeanFormalizations.CompleteSegalSpaces.ModelCosmologicalBiequivalence

/-!
# Distinct base maps with equivalent pullbacks

In the quasicategory cosmos the two constant endomorphisms of the
walking isomorphism are distinct and isomorphic. The argument works
with every isofibration over the walking isomorphism.
-/

open CategoryTheory Limits SimplicialCategory SSet
open scoped Simplicial Bicategory

namespace LeanFormalizations.IsomorphicBaseChangeTests

open InfinityCosmos HomotopyTwoCategory CompleteSegalSpaces

attribute [local instance high + 1] nativeQCatEnrichment nativeNerveQCatEnrichedCategory

noncomputable section

private abbrev I : QCat.{0} := ⟨coherentIso, inferInstance⟩
private abbrev K := quasicategoryInfinityCosmos.{0}
private def l : I ⟶ I := ObjectProperty.homMk (SSet.const coherentIso.x₀)
private def r : I ⟶ I := ObjectProperty.homMk (SSet.const coherentIso.x₁)

private theorem distinct : l ≠ r := by
  intro h
  have e := congrArg (fun a : I ⟶ I ↦ a.hom.app _ coherentIso.x₀) h
  exact Bool.false_ne_true (congrArg (fun v : coherentIso.{0} _⦋0⦌ ↦
    WalkingIso.equivBool (v.obj 0)) e)

private def changeIso : ofHom l ≅ ofHom r := by
  let T : QCat.{0} := ⟨⊤_ SSet, (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2
    ⟨innerFibrations.of_isIso _⟩⟩
  let p : I ⟶ T := ObjectProperty.homMk (terminal.from coherentIso)
  have hp : IsRepresentableEquivalence p :=
    (QCat.categoricalEquivalences_iff_representable p).1
      (categoricalEquivalence_of_rlp_monomorphisms coherentIso.rlp_terminal_from)
  let := isEquivalence_postcomp K hp I
  have h : l ≫ p = r ≫ p := by
    apply ObjectProperty.hom_ext
    exact terminal.hom_ext _ _
  exact (Bicategory.postcomp (of I) (ofHom p)).preimageIso (eqToIso h)

private theorem pullbacks {E X Y : QCat.{0}} {p : E ⟶ I}
    {q : X ⟶ I} {q' : Y ⟶ I} {g : X ⟶ E} {g' : Y ⟶ E}
    (hp : K.isofibrations p) (s : IsPullback q g l p) (t : IsPullback q' g' r p) :
    Nonempty (Bicategory.Equivalence
      (of (Slice.mk q (K.isofibration_of_isPullback s.flip hp)))
      (of (Slice.mk q' (K.isofibration_of_isPullback t.flip hp)))) := by
  obtain ⟨_, _, _, _, d, _⟩ :=
    exists_fiberedEquivalence_of_isomorphicBaseChange K hp s t changeIso
  exact ⟨d⟩

private theorem prescribed :
    ∃ (s : I ⟶ I) (β : ofHom l ≅ ofHom s ≫ ofHom r),
      s ≫ r ≠ l ∧ Arrow.mk (β.hom ▷ ofHom (𝟙 I)) =
        Arrow.mk (ofHom (𝟙 I) ◁ changeIso.hom) := by
  have hp : K.isofibrations (𝟙 I) := by
    let : IsIso (𝟙 I) := ⟨𝟙 I, Category.id_comp _, Category.id_comp _⟩
    exact K.isofibration_of_isIso _
  obtain ⟨s, hs, β, hβ, _⟩ := exists_fiberedEquivalence_of_isomorphicBaseChange K hp
    (IsPullback.id_horiz l) (IsPullback.id_horiz r) changeIso
  refine ⟨s, β, ?_, hβ⟩
  rw [Category.comp_id] at hs
  erw [hs, Category.id_comp]
  exact Ne.symm distinct

end

end LeanFormalizations.IsomorphicBaseChangeTests
