module

public import Mathlib.CategoryTheory.Localization.Predicate
public import Mathlib.CategoryTheory.IsoCat

/-!
# Strict ordinary localization

[Cisinski, *Higher Categories and Homotopical Algebra*, Proposition 2.2.9,
printed p. 35 / PDF p. 51, 30 July 2026](https://cisinski.app.uni-regensburg.de/CatLR.pdf#page=51).

For an ordinary category and an arbitrary morphism property, the canonical
localization induces an actual isomorphism of functor categories by
precomposition. Its objects are literally in bijection with the original ones.
An arbitrary localization with the stronger strict property is also a bijection
on objects. The chosen targets used to prove this last assertion are explicit.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor
open CategoryTheory.Localization
open CategoryTheory.Localization.Construction
open CategoryTheory.Localization.Construction.WhiskeringLeftEquivalence

noncomputable section

namespace LeanFormalizations.StrictOrdinaryLocalization

universe u v u' v' u'' v''
variable {C : Type u} [Category.{v} C]
variable (W : MorphismProperty C)
variable (E : Type u') [Category.{v'} E]

/-- The actual functor given by precomposition with the canonical localization
is an isomorphism of categories, not just an equivalence. -/
theorem canonical_precomposition_isIso :
    (WhiskeringLeftEquivalence.functor W E).IsIso where
  faithful := (Construction.whiskeringLeftEquivalence W E).faithful_functor
  full := (Construction.whiskeringLeftEquivalence W E).full_functor
  bijective_obj := by
    constructor
    · intro F G h
      have h' := congrArg (fun T : W.FunctorsInverting E => T.obj) h
      change W.Q ⋙ F = W.Q ⋙ G at h'
      exact Construction.uniq F G h'
    · intro G
      refine ⟨Construction.lift G.obj G.property, ?_⟩
      apply MorphismProperty.FunctorsInverting.ext
      exact Construction.fac G.obj G.property

/-- The strict comparison has the actual restriction as its forward functor. -/
noncomputable def canonical_strict_comparison :
    IsoCat (W.Localization ⥤ E) (W.FunctorsInverting E) := by
  letI : (WhiskeringLeftEquivalence.functor W E).IsIso :=
    canonical_precomposition_isIso W E
  exact (WhiskeringLeftEquivalence.functor W E).asIsomorphism

/-- The forward functor is literally the canonical precomposition functor. -/
theorem canonical_strict_comparison_functor :
    (canonical_strict_comparison W E).functor = WhiskeringLeftEquivalence.functor W E :=
  rfl

/-- The canonical localization is a bijection on objects. -/
theorem canonical_Q_obj_bijective : Function.Bijective W.Q.obj :=
  (Construction.objEquiv W).bijective

/-- The canonical ordinary localization has the localization property. -/
theorem canonical_Q_localization : W.Q.IsLocalization W :=
  inferInstance

variable {D : Type u''} [Category.{v''} D]
variable (L : C ⥤ D)

/-- For a localization having the strict universal property, the two displayed
fixed targets suffice to construct a strict isomorphism with the canonical one,
compatible with the original localization functor. -/
noncomputable def isoFromStrict
    (hD : StrictUniversalPropertyFixedTarget L W D)
    (hQ : StrictUniversalPropertyFixedTarget L W W.Localization) :
    IsoCat W.Localization D := by
  let V := Construction.lift L hD.inverts
  let U := hQ.lift W.Q W.Q_inverts
  have hV : W.Q ⋙ V = L := Construction.fac L hD.inverts
  have hU : L ⋙ U = W.Q := hQ.fac W.Q W.Q_inverts
  refine ⟨V, U, ?_, ?_⟩
  · apply Construction.uniq (W := W)
    simp only [Functor.comp_id, ← Functor.assoc, hV, hU]
  · apply hD.uniq
    simp only [Functor.comp_id, ← Functor.assoc, hV, hU]

/-- The comparison factors the original functor through the canonical localization. -/
theorem isoFromStrict_fac
    (hD : StrictUniversalPropertyFixedTarget L W D)
    (hQ : StrictUniversalPropertyFixedTarget L W W.Localization) :
    W.Q ⋙ (isoFromStrict W L hD hQ).functor = L :=
  Construction.fac L hD.inverts

/-- Under the stronger strict localization property, the original functor is
bijective on objects, not merely essentially surjective. -/
theorem bijective_obj_of_strict
    (hD : StrictUniversalPropertyFixedTarget L W D)
    (hQ : StrictUniversalPropertyFixedTarget L W W.Localization) :
    Function.Bijective L.obj := by
  let e := isoFromStrict W L hD hQ
  let b := (Construction.objEquiv W).trans e.objEquiv
  have hb : (b : C → D) = L.obj := by
    funext X
    change (isoFromStrict W L hD hQ).functor.obj (W.Q.obj X) = L.obj X
    exact Functor.congr_obj (isoFromStrict_fac W L hD hQ) X
  rw [← hb]
  exact b.bijective

end LeanFormalizations.StrictOrdinaryLocalization
