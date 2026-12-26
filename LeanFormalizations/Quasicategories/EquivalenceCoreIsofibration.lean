module

public import LeanFormalizations.Quasicategories.EquivalenceCoreUniversalProperty
public import LeanFormalizations.Quasicategories.HomotopyGroupoidCriterion
public import LeanFormalizations.Quasicategories.Isofibrations
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Basic

/-!
# The equivalence-core inclusion is a conservative isofibration

Cisinski, *Higher Categories and Homotopical Algebra*, Corollary 3.5.4
(printed p. 107): <https://cisinski.app.uni-regensburg.de/CatLR.pdf#page=123>.
-/

public section

open CategoryTheory HomotopicalAlgebra MorphismProperty
open scoped SSet.modelCategoryQuillen
open LeanFormalizations.Quasicategories

universe u

namespace SSet

/-- The actual inclusion of the equivalence core of a quasicategory is an isofibration. -/
theorem quasicategoryIsofibrations_equivalenceCore_ι (X : SSet.{u}) [X.Quasicategory] :
    quasicategoryIsofibrations (equivalenceCore X).ι := by
  refine (quasicategoryIsofibrations_iff _).2 ⟨innerFibration_equivalenceCore_ι X, ⟨?_⟩⟩
  intro f g sq
  let : coherentIso.{u}.KanComplex :=
    (isFibrant_iff _).2 ((SSet.modelCategoryQuillen.fibration_iff _).2
      (antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms _ coherentIso.rlp_terminal_from))
  let e := equivalenceCoreLiftEquiv coherentIso X
  let l := e.symm g
  have hl : l ≫ (equivalenceCore X).ι = g := by
    change e (e.symm g) = g
    exact e.apply_symm_apply g
  refine CommSq.HasLift.mk' ⟨l, (cancel_mono (equivalenceCore X).ι).1 ?_, hl⟩
  rw [Category.assoc, hl]
  exact sq.w.symm

/-- The equivalence-core inclusion reflects isomorphisms on homotopy categories. -/
theorem reflectsIsomorphisms_mapHomotopyCategory_equivalenceCore_ι
    (X : SSet.{u}) [X.Quasicategory] :
    (mapHomotopyCategory (equivalenceCore X).ι).ReflectsIsomorphisms := by
  have hcore := (kanComplex_iff_quasicategory_and_isGroupoid (equivalenceCore X : SSet.{u})).1
    (kanComplex_equivalenceCore X)
  refine ⟨?_⟩
  intro _ _ f _
  exact hcore.2.all_isIso f

end SSet
