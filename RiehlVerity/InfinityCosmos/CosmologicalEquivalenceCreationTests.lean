module

import RiehlVerity.InfinityCosmos.CosmologicalEquivalenceCreation
import LeanFormalizations.CompleteSegalSpaces.ModelCosmologicalBiequivalence
import Mathlib.AlgebraicTopology.Quasicategory.Nerve

open CategoryTheory SimplicialCategory SSet Limits
open scoped Simplicial

universe u v

namespace LeanFormalizations.CosmologicalEquivalenceCreationTests

open InfinityCosmos HomotopyTwoCategory CompleteSegalSpaces

noncomputable section

private abbrev data {C : Type u} [Category.{v} C] [SimplicialCategory C]
    {A B : C} (f : A ⟶ B) (g : B ⟶ A) :=
  {a : Bicategory.Adjunction (ofHom f) (ofHom g) // IsIso a.unit ∧ IsIso a.counit}

attribute [local instance high + 1] nativeQCatEnrichment nativeNerveQCatEnrichedCategory

private def rowZero {X Y : CompleteSegalSpace.{u}} (p : X ⟶ Y) (q : Y ⟶ X) :
    data p q ≃ data (rowZeroOnCompleteSegalSpaces.map p) (rowZeroOnCompleteSegalSpaces.map q) := by
  rw [← rowZeroEnrichedUnderlying_map, ← rowZeroEnrichedUnderlying_map]
  exact rowZeroCosmologicalFunctor_isBiequivalence.adjointEquivalenceEquiv (ofHom p) (ofHom q)

private def coherent {X Y : QCat.{u}} (p : X ⟶ Y) (q : Y ⟶ X) :
    data p q ≃ data (coherentNerveOnQCat.map p) (coherentNerveOnQCat.map q) := by
  rw [← coherentNerveEnrichedUnderlying_map, ← coherentNerveEnrichedUnderlying_map]
  exact coherentNerveCosmologicalFunctor_isBiequivalence.adjointEquivalenceEquiv (ofHom p) (ofHom q)

private theorem negative :
    let X : QCat.{0} := ⟨nerve (Fin 0), inferInstance⟩
    let Y : QCat.{0} := ⟨nerve (Fin 1), inferInstance⟩
    let N := coherentNerveOnQCat
    ¬ ∃ f : N.obj X ⟶ N.obj Y, IsRepresentableEquivalence f := by
  intro X Y N h
  obtain ⟨f, hf⟩ := (coherentNerveCosmologicalFunctor_isBiequivalence.equivalentObjects_iff X Y).mpr h
  obtain ⟨g, _⟩ := exists_inverse_of_representableEquivalence quasicategoryInfinityCosmos hf
  let y : Y.obj _⦋0⦌ := (Functor.const _).obj (0 : Fin 1)
  exact Fin.elim0 ((g.hom.app _ y).obj 0)

private theorem walking :
    let I : QCat.{0} := ⟨coherentIso, inferInstance⟩
    let T : QCat.{0} := ⟨⊤_ SSet, (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2
      ⟨innerFibrations.of_isIso _⟩⟩
    let p : I ⟶ T := ObjectProperty.homMk (terminal.from coherentIso)
    ∃ (q : T ⟶ I) (a : data p q),
      let e := (coherent p q).trans (rowZero _ _)
      (e.symm (e a)).val.unit = a.val.unit ∧ (e.symm (e a)).val.counit = a.val.counit := by
  intro I T p
  have hp : IsRepresentableEquivalence p :=
    (QCat.categoricalEquivalences_iff_representable p).1
      (categoricalEquivalence_of_rlp_monomorphisms coherentIso.rlp_terminal_from)
  let e := equivalenceOfRepresentableEquivalence quasicategoryInfinityCosmos hp
  refine ⟨e.inv, ⟨e.adj, e.unit.isIso_hom, e.counit.isIso_hom⟩, ?_⟩
  intro t
  rw [Equiv.symm_apply_apply]
  exact ⟨rfl, rfl⟩

end

end LeanFormalizations.CosmologicalEquivalenceCreationTests
