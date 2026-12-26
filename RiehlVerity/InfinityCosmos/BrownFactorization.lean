module

public import RiehlVerity.InfinityCosmos.CoherentEndpointPair
public import RiehlVerity.InfinityCosmos.TrivialFibrationPullback

/-!
# Brown factorization in an ∞-cosmos

Emily Riehl and Dominic Verity, [*Elements of ∞-Category Theory* (2022),
Lemma 1.2.19 and diagram (1.2.20), p. 23](https://math.jhu.edu/~eriehl/elements.pdf#page=37).
For any `f : A ⟶ B`, pull back source evaluation on the walking coherent isomorphism
cotensor along `f`. The constant coherent family defines a strict section of the resulting
trivial fibration to `A`. The map to `B` obtained by evaluating at the target is an
isofibration, as follows from the pullback square of the ordered endpoint pair along
`f × 𝟙 B`. On each representable, two out of three proves that the section is an
equivalence and that the map to `B` is an equivalence exactly when `f` is.

The proof uses Mathlib's
[conical pullbacks](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Enriched/Limits/HasConicalPullbacks.lean#L25-L32)
and [conical terminal objects](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Enriched/Limits/HasConicalTerminal.lean#L22-L33)
by Dagur Asgeirsson, Jon Eugster and Emily Riehl (copyright (c) 2025 Jon Eugster).
The [chosen pullback and its projections](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/HasPullback.lean#L85-L117)
are by Kim Morrison, Markus Himmel, Bhavik Mehta, Andrew Yang, Emily Riehl and Calle Sönne
(copyright (c) 2018 Kim Morrison).
The [pullback universal property](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/IsPullback/Defs.lean#L105-L127),
[chosen pullback square](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/IsPullback/Defs.lean#L151-L154),
[symmetry](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/IsPullback/Defs.lean#L355-L361),
[pullback cancellation](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/IsPullback/Basic.lean#L197-L215),
and the pullback squares for [products over the terminal object](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/IsPullback/Basic.lean#L55-L58)
and [products with an identity](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/IsPullback/Basic.lean#L326-L348)
are by Kim Morrison, Joël Riou and Calle Sönne (copyright (c) 2022 Kim Morrison).
[Binary product projections, lifts and extensionality](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/BinaryProducts/BinaryProducts.lean#L55-L104),
[binary product maps](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/BinaryProducts/BinaryProducts.lean#L126-L156)
and the [chosen terminal object](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Terminal.lean#L96-L105)
are by Kim Morrison and Bhavik Mehta (copyright (c) 2019 Kim Morrison).
The [enriched representable](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Enriched/Ordinary/Basic.lean#L212-L213)
is by Joël Riou (copyright (c) 2024 Joël Riou).
[Functoriality](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Functor/Basic.lean#L39-L49)
is by Tim Baumann, Stephen Morgan and Kim Morrison (copyright (c) 2017 Kim Morrison).
[Identities](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/MorphismProperty/Composition.lean#L47-L48),
[composition](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/MorphismProperty/Composition.lean#L119-L121)
and [two out of three](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/MorphismProperty/Composition.lean#L387-L393)
for morphism properties are by Andrew Yang, Joël Riou and Aras Ergus
(copyright (c) 2022 Andrew Yang).

All rights reserved. Mathlib is licensed under Apache-2.0
(see `LICENSES/Mathlib-Apache-2.0.txt`). Original contributions are licensed under
MIT OR Apache-2.0.
-/

public section

open CategoryTheory Enriched Limits MorphismProperty
open scoped Simplicial

universe v u

namespace LeanFormalizations.InfinityCosmos

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {A B : C}
variable (K : InfinityCosmos C) (f : A ⟶ B)

private abbrev brownHasPullback : HasPullback (K.coherentSourceEvaluation B) f :=
  (K.pullback _ f (K.isofibration_coherentSourceEvaluation B)).toHasLimit

/-- The Brown factorization object, obtained by pulling back source evaluation along `f`. -/
def brownObject : C :=
  let : HasPullback (K.coherentSourceEvaluation B) f := brownHasPullback K f
  Limits.pullback (K.coherentSourceEvaluation B) f

/-- The map `g` from the Brown factorization object to the coherent isomorphism cotensor. -/
def brownToCoherentIso : brownObject K f ⟶ (K.cotensor SSet.coherentIso.{v} B).obj :=
  let : HasPullback (K.coherentSourceEvaluation B) f := brownHasPullback K f
  pullback.fst (K.coherentSourceEvaluation B) f

/-- The map `q` from the Brown factorization object to the domain of `f`. -/
def brownRetraction : brownObject K f ⟶ A :=
  let : HasPullback (K.coherentSourceEvaluation B) f := brownHasPullback K f
  pullback.snd (K.coherentSourceEvaluation B) f

/-- The map `p` from the Brown factorization object to the codomain of `f`. -/
def brownProjection : brownObject K f ⟶ B :=
  brownToCoherentIso K f ≫ K.coherentTargetEvaluation B

/-- The map `p` evaluates the coherent isomorphism at its target. -/
theorem brownProjection_eq :
    brownProjection K f = brownToCoherentIso K f ≫ K.coherentTargetEvaluation B := by
  rw [brownProjection]

/-- The square defining the Brown factorization object is a pullback. -/
theorem brownRetraction_isPullback :
    IsPullback (brownToCoherentIso K f) (brownRetraction K f) (K.coherentSourceEvaluation B) f :=
  let : HasPullback (K.coherentSourceEvaluation B) f := brownHasPullback K f
  IsPullback.of_hasPullback _ f

/-- The Brown factorization square over the ordered endpoint pair is a pullback. -/
theorem brownEndpointPair_isPullback :
    let : HasBinaryProducts C := SimplicialBinaryProduct.hasBinaryProducts K
    IsPullback (brownToCoherentIso K f) (prod.lift (brownRetraction K f) (brownProjection K f))
      (prod.lift (K.coherentSourceEvaluation B) (K.coherentTargetEvaluation B))
      (prod.map f (𝟙 B)) := by
  let : HasBinaryProducts C := SimplicialBinaryProduct.hasBinaryProducts K
  apply IsPullback.of_bot _ _ (IsPullback.of_prod_fst_with_id f B).flip
  · simpa only [prod.lift_fst] using brownRetraction_isPullback K f
  · apply prod.hom_ext
    · simpa only [Category.assoc, prod.lift_fst, prod.map_fst, prod.lift_fst_assoc] using
        (brownRetraction_isPullback K f).w
    · simp only [Category.assoc, prod.lift_snd, prod.map_snd, Category.comp_id, brownProjection_eq]

/-- The map `(q, p)` to the ordered product `A × B` is an isofibration. -/
theorem isofibration_brownEndpointPair :
    let : HasBinaryProducts C := SimplicialBinaryProduct.hasBinaryProducts K
    K.isofibrations (prod.lift (brownRetraction K f) (brownProjection K f)) :=
  K.isofibration_of_isPullback (brownEndpointPair_isPullback K f)
    (K.isofibration_coherentEndpointPair_of_cosmos B)

/-- The map `p` in the Brown factorization is an isofibration. -/
theorem isofibration_brownProjection : K.isofibrations (brownProjection K f) := by
  let : HasBinaryProducts C := SimplicialBinaryProduct.hasBinaryProducts K
  let : HasConicalTerminal SSet.{v} C := K.terminal
  have h : K.isofibrations (prod.snd : A ⨯ B ⟶ B) :=
    K.isofibration_of_isPullback (IsPullback.of_hasBinaryProduct' A B)
      (K.isofibration_to_terminal terminalIsTerminal (terminal.from A))
  simpa only [prod.lift_snd] using K.isofibration_comp (isofibration_brownEndpointPair K f) h

/-- The map `q` is a trivial fibration, by base change of source evaluation. -/
theorem trivialFibration_brownRetraction :
    K.isofibrations (brownRetraction K f) ∧ IsRepresentableEquivalence (brownRetraction K f) :=
  K.trivialFibration_of_isPullback (brownRetraction_isPullback K f).flip
    (K.trivialFibration_coherentSourceEvaluation B).1
    (K.trivialFibration_coherentSourceEvaluation B).2

/-- The map `s` into the Brown factorization object, induced by the constant family at `f`. -/
def brownSection : A ⟶ brownObject K f :=
  (brownRetraction_isPullback K f).lift (f ≫ (K.cotensor SSet.coherentIso.{v} B).diagonal)
    (𝟙 A) (by simp)

/-- The factorization starts with a strict section of `q`. -/
@[reassoc (attr := simp)]
theorem brownSection_retraction : brownSection K f ≫ brownRetraction K f = 𝟙 A :=
  (brownRetraction_isPullback K f).lift_snd _ _ _

/-- The map `s` classifies the constant coherent family at `f`. -/
@[reassoc (attr := simp)]
theorem brownSection_toCoherentIso :
    brownSection K f ≫ brownToCoherentIso K f = f ≫ (K.cotensor SSet.coherentIso.{v} B).diagonal :=
  (brownRetraction_isPullback K f).lift_fst _ _ _

/-- The constant family at the domain followed by cotensoring `f` gives the same coherent family. -/
theorem brownSection_toCoherentIso_eq_diagonal_postcompose :
    brownSection K f ≫ brownToCoherentIso K f =
      (K.cotensor SSet.coherentIso.{v} A).diagonal ≫
        (K.cotensor SSet.coherentIso.{v} A).postcompose (K.cotensor SSet.coherentIso.{v} B) f := by
  rw [brownSection_toCoherentIso, SimplicialCotensor.diagonal_naturality]

/-- The factorization composite is `f`. -/
@[reassoc (attr := simp)]
theorem brownSection_projection : brownSection K f ≫ brownProjection K f = f := by
  rw [brownProjection_eq, brownSection_toCoherentIso_assoc,
    K.diagonal_coherentTargetEvaluation, Category.comp_id]

/-- The section gives the cone leg `(𝟙 A, f)` in the ordered endpoint pullback. -/
theorem brownSection_endpointPair :
    let : HasBinaryProducts C := SimplicialBinaryProduct.hasBinaryProducts K
    brownSection K f ≫ prod.lift (brownRetraction K f) (brownProjection K f) =
      prod.lift (𝟙 A) f := by
  let : HasBinaryProducts C := SimplicialBinaryProduct.hasBinaryProducts K
  apply prod.hom_ext <;>
    simp only [Category.assoc, prod.lift_fst, prod.lift_snd, brownSection_retraction,
      brownSection_projection]

/-- The strict section `s` is a representable equivalence. -/
theorem representableEquivalence_brownSection : IsRepresentableEquivalence (brownSection K f) := by
  intro X
  let F := eCoyoneda SSet.{v} X
  apply SSet.categoricalEquivalences.of_postcomp (F.map (brownSection K f))
    (F.map (brownRetraction K f)) ((trivialFibration_brownRetraction K f).2 X)
  rw [← F.map_comp, brownSection_retraction, F.map_id]
  exact SSet.categoricalEquivalences.id_mem _

/-- The input is a representable equivalence exactly when `p` is a trivial fibration. -/
theorem representableEquivalence_iff_trivialFibration_brownProjection :
    IsRepresentableEquivalence f ↔
      K.isofibrations (brownProjection K f) ∧ IsRepresentableEquivalence (brownProjection K f) := by
  constructor
  · intro hf
    refine ⟨isofibration_brownProjection K f, fun X ↦ ?_⟩
    let F := eCoyoneda SSet.{v} X
    apply SSet.categoricalEquivalences.of_precomp (F.map (brownSection K f))
      (F.map (brownProjection K f)) (representableEquivalence_brownSection K f X)
    rw [← F.map_comp, brownSection_projection]
    exact hf X
  · intro hp X
    let F := eCoyoneda SSet.{v} X
    rw [← brownSection_projection K f, F.map_comp]
    exact SSet.categoricalEquivalences.comp_mem _ _ (representableEquivalence_brownSection K f X)
      (hp.2 X)

end

end LeanFormalizations.InfinityCosmos
