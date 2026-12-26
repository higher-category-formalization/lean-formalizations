module

public import LeanFormalizations.CompleteSegalSpaces.ModelCosmologicalBiequivalence
public import RiehlVerity.InfinityCosmos.CotensorRestrictionIsofibration

import LeanFormalizations.InfinityCosmos.SimplicialCotensorAction
import LeanFormalizations.Quasicategories.CategoricalRestrictionEquivalences

/-!
# Cotensor restriction equivalences

Emily Riehl and Dominic Verity, [*Elements of ∞-Category Theory* (2022),
Lemma 1.2.19, p. 23](https://math.jhu.edu/~eriehl/elements.pdf#page=37).
Naturality of the cotensor comparison [(1.2.7)](https://math.jhu.edu/~eriehl/elements.pdf#page=30)
in the simplicial weight identifies the actual restriction on represented homs
with precomposition. This makes restriction along a categorical equivalence a
representable equivalence [in the sense of Definition 1.2.2](https://math.jhu.edu/~eriehl/elements.pdf#page=29).
For a monomorphism it is also an isofibration, as in the cotensor case of
[Lemma 1.2.14](https://math.jhu.edu/~eriehl/elements.pdf#page=34). For the
source of the coherent isomorphism the unit cotensor gives the evaluation
into the original object used in the Brown factorization proof.

The proof uses Mathlib's [enriched whiskering and hom functor](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Enriched/Ordinary/Basic.lean#L66-L98)
([hom functor definition](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Enriched/Ordinary/Basic.lean#L161-L169)),
[enriched coyoneda](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Enriched/Ordinary/Basic.lean#L212-L213)
and [identification of maps with vertices](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialCategory/Basic.lean#L55-L66)
by Joël Riou (copyright (c) 2024 Joël Riou).
The [enriched identity and associativity laws](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Enriched/Basic.lean#L85-L105)
are by Kim Morrison (copyright (c) 2021 Kim Morrison).
[Mathlib's currying](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Monoidal/Closed/Basic.lean#L145-L204)
and [internal hom precomposition](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Monoidal/Closed/Basic.lean#L241-L270)
are by Kim Morrison, Bhavik Mehta, Daniel Carranza and Joël Riou
(copyright (c) 2020 Kim Morrison).
The [morphism property lemmas for isomorphisms and composition](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/MorphismProperty/Composition.lean#L106-L122)
and [cancellation by postcomposition](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/MorphismProperty/Composition.lean#L378-L389)
are by Andrew Yang, Joël Riou and Aras Ergus (copyright (c) 2022 Andrew Yang).

The [constant simplicial maps](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/Basic.lean#L50-L67)
are by Johan Commelin, Kim Morrison and Adam Topaz (copyright (c) 2021 Kim Morrison).
The [source vertex of the walking coherent isomorphism](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/CoherentIso.lean#L145-L147)
is by the Johns Hopkins Category Theory Seminar and Arnoud van der Leer
(copyright (c) 2026 Johns Hopkins Category Theory Seminar).
The [unit-hom equivalence and terminal zero-simplex](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/Monoidal.lean#L79-L101)
are by Joël Riou and Jack McKoen (copyright (c) 2024 Joël Riou).
The [terminal tensor unit](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Monoidal/Cartesian/Basic.lean#L51-L54)
is by Kim Morrison, Simon Hudon, Adam Topaz and Robin Carlier
(copyright (c) 2019 Kim Morrison and Adam Topaz).
[Monomorphisms from terminal objects and the terminal object comparison](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/IsTerminal.lean#L136-L146)
are by Kim Morrison and Bhavik Mehta (copyright (c) 2019 Kim Morrison).
The [isomorphism instance for an isomorphism's forward map](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Iso.lean#L265-L266)
is by Tim Baumann, Stephen Morgan, Kim Morrison and Floris van Doorn
(copyright (c) 2017 Kim Morrison).

All rights reserved. Mathlib is licensed under Apache-2.0
(see `LICENSES/Mathlib-Apache-2.0.txt`). Original contributions are licensed under
MIT OR Apache-2.0.
-/

@[expose] public section

open CategoryTheory Enriched Limits MonoidalCategory MonoidalClosed SimplicialCategory
open scoped Simplicial

universe v u

namespace LeanFormalizations.InfinityCosmos

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]

namespace SimplicialCotensor

variable {A : C} {I J : SSet.{v}}

/-- Under the cotensor hom isomorphisms, enriched postcomposition with the actual
restriction agrees with precomposition by the weight map. -/
@[reassoc]
theorem homIso_restrict (T : SimplicialCotensor J A) (U : SimplicialCotensor I A)
    (i : I ⟶ J) (X : C) :
    (eCoyoneda SSet.{v} X).map (T.restrict U i) ≫ (U.homIso X).hom =
      (T.homIso X).hom ≫ (pre i).app (sHom X A) := by
  change eHomWhiskerLeft SSet.{v} X (T.restrict U i) ≫ (U.homIso X).hom =
    (T.homIso X).hom ≫ (pre i).app (sHom X A)
  apply uncurry_injective
  rw [uncurry_pre_app, U.uncurry_homIso]
  change _ = (i ▷ _) ≫ uncurry (cotensorComparison T.eval X)
  rw [cotensorComparison, uncurry_curry]
  ext n x
  obtain ⟨j, a⟩ := x
  let r := (eHomEquiv SSet.{v} (T.restrict U i)).app n PUnit.unit
  have h :
      (sHomComp T.obj U.obj A).app n (r, U.eval.app n j) = T.eval.app n (i.app n j) :=
    congrArg (fun p ↦ p.app n j) (T.eval_restrict U i)
  change (sHomComp X U.obj A).app n
    ((sHomComp X T.obj U.obj).app n (a, r), U.eval.app n j) =
      (sHomComp X T.obj A).app n (a, T.eval.app n (i.app n j))
  rw [assoc_app, h]

/-- An arbitrary categorical equivalence of weights induces a representable equivalence
for any choices of the two cotensors. -/
theorem representableEquivalence_restrict (K : InfinityCosmos C)
    (T : SimplicialCotensor J A) (U : SimplicialCotensor I A) (i : I ⟶ J)
    (hi : SSet.categoricalEquivalences i) :
    IsRepresentableEquivalence (T.restrict U i) := by
  intro X
  let : SSet.Quasicategory (sHom X A) := K.functorSpaceQuasicategory X A
  have he := (SSet.categoricalEquivalences_iff_pre i).mp hi (sHom X A)
  refine SSet.categoricalEquivalences.of_postcomp _ (U.homIso X).hom
    (SSet.categoricalEquivalences.of_isIso (U.homIso X).hom) ?_
  rw [T.homIso_restrict U i X]
  exact SSet.categoricalEquivalences.comp_mem _ _
    (SSet.categoricalEquivalences.of_isIso (T.homIso X).hom) he

end SimplicialCotensor

variable (K : InfinityCosmos C) (A : C)

/-- Restriction of the cosmological cotensor along a categorical equivalence is a
representable equivalence. -/
theorem representableEquivalence_cotensor_restrict {I J : SSet.{v}} (i : I ⟶ J)
    (hi : SSet.categoricalEquivalences i) :
    IsRepresentableEquivalence ((K.cotensor J A).restrict (K.cotensor I A) i) :=
  SimplicialCotensor.representableEquivalence_restrict K _ _ i hi

/-- Restriction along a monomorphic categorical equivalence of weights is a trivial fibration. -/
theorem trivialFibration_cotensor_restrict {I J : SSet.{v}} (i : I ⟶ J) [Mono i]
    (hi : SSet.categoricalEquivalences i) :
    K.isofibrations ((K.cotensor J A).restrict (K.cotensor I A) i) ∧
      IsRepresentableEquivalence ((K.cotensor J A).restrict (K.cotensor I A) i) :=
  ⟨K.isofibration_cotensor_restrict A i, K.representableEquivalence_cotensor_restrict A i hi⟩

/-- Evaluation at the source of the coherent isomorphism, with the unit cotensor as target. -/
def coherentSourceEvaluation : (K.cotensor SSet.coherentIso.{v} A).obj ⟶ A :=
  (K.cotensor SSet.coherentIso.{v} A).restrict (SimplicialCotensor.unit A)
    (SSet.const SSet.coherentIso.x₀)

/-- Evaluation at the source sends the family represented by a map to its vertex at the source. -/
theorem coherentSourceEvaluation_homEquiv {X : C} (f : X ⟶ (K.cotensor SSet.coherentIso.{v} A).obj) :
    ((K.cotensor SSet.coherentIso.{v} A).homEquiv X f).app _ SSet.coherentIso.x₀ =
      homEquiv' X A (f ≫ K.coherentSourceEvaluation A) := by
  have h : eHomEquiv SSet.{v} (f ≫ K.coherentSourceEvaluation A) =
      SSet.const SSet.coherentIso.x₀ ≫ (K.cotensor SSet.coherentIso.{v} A).homEquiv X f := by
    calc
      _ = (SimplicialCotensor.unit A).homEquiv X (f ≫ K.coherentSourceEvaluation A) := by
        rw [SimplicialCotensor.homEquiv_apply]
        change _ = eId SSet.{v} A ≫ eHomWhiskerRight SSet.{v} (f ≫ K.coherentSourceEvaluation A) A
        ext n x
        exact (congrArg (fun p ↦ p.app n ((eHomEquiv SSet.{v}
          (f ≫ K.coherentSourceEvaluation A)).app n x)) (e_comp_id SSet.{v} X A)).symm
      _ = _ := by
        simp only [coherentSourceEvaluation, SimplicialCotensor.homEquiv_apply,
          eHomWhiskerRight_comp, SimplicialCotensor.eval_restrict_assoc]
  exact (congrArg (SSet.unitHomEquiv _) h).symm

/-- The actual evaluation at the source of the coherent isomorphism is an isofibration. -/
theorem isofibration_coherentSourceEvaluation :
    K.isofibrations (K.coherentSourceEvaluation A) := by
  let i : (𝟙_ SSet.{v}) ⟶ SSet.coherentIso.{v} := SSet.const SSet.coherentIso.x₀
  let : Mono i := CartesianMonoidalCategory.isTerminalTensorUnit.mono_from _
  let T := K.cotensor SSet.coherentIso.{v} A
  let U := K.cotensor (𝟙_ SSet.{v}) A
  let V := SimplicialCotensor.unit A
  let e : U.obj ≅ V.obj :=
    ⟨U.restrict V (𝟙 _), V.restrict U (𝟙 _),
      by rw [← SimplicialCotensor.restrict_comp, Category.id_comp, SimplicialCotensor.restrict_id],
      by rw [← SimplicialCotensor.restrict_comp, Category.id_comp, SimplicialCotensor.restrict_id]⟩
  have h : K.coherentSourceEvaluation A = T.restrict U i ≫ e.hom := by
    change T.restrict V i = T.restrict U i ≫ U.restrict V (𝟙 _)
    rw [← SimplicialCotensor.restrict_comp, Category.id_comp]
  rw [h]
  let : IsIso e.hom := e.isIso_hom
  exact K.isofibration_comp (K.isofibration_cotensor_restrict A i)
    (K.isofibration_of_isIso e.hom)

/-- The actual evaluation at the source of the coherent isomorphism is a representable equivalence. -/
theorem representableEquivalence_coherentSourceEvaluation :
    IsRepresentableEquivalence (K.coherentSourceEvaluation A) := by
  let e : (𝟙_ SSet.{v}) ≅ Δ[0] :=
    CartesianMonoidalCategory.isTerminalTensorUnit.uniqueUpToIso SSet.stdSimplex.isTerminalObj₀
  have h : (SSet.const SSet.coherentIso.x₀ : (𝟙_ SSet.{v}) ⟶ _) =
      e.hom ≫ SSet.coherentIso.sourceInclusion := by
    rw [SSet.coherentIso.sourceInclusion_eq_const, SSet.comp_const]
  unfold coherentSourceEvaluation
  apply SimplicialCotensor.representableEquivalence_restrict K
  rw [h]
  exact SSet.categoricalEquivalences.comp_mem _ _
    (SSet.categoricalEquivalences.of_isIso _) SSet.coherentIso.categoricalEquivalence_sourceInclusion

/-- The source evaluation used in the Brown factorization proof is a trivial fibration. -/
theorem trivialFibration_coherentSourceEvaluation :
    K.isofibrations (K.coherentSourceEvaluation A) ∧
      IsRepresentableEquivalence (K.coherentSourceEvaluation A) :=
  ⟨K.isofibration_coherentSourceEvaluation A, K.representableEquivalence_coherentSourceEvaluation A⟩

end

end LeanFormalizations.InfinityCosmos
