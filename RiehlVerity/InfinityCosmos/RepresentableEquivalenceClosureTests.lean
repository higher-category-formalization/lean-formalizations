module

import RiehlVerity.InfinityCosmos.BrownFactorization

/-!
# Closure on the original predicate, including the Brown factorization consumer
-/

open CategoryTheory

universe v u

namespace LeanFormalizations.InfinityCosmos.RepresentableEquivalenceClosureTests

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {A B D E : C}

example {f : A ⟶ B} {g : D ⟶ E} (r : RetractArrow f g)
    (hg : IsRepresentableEquivalence g) : IsRepresentableEquivalence f :=
  (representableEquivalences C).of_retract r hg

variable (f : A ⟶ B) (g : B ⟶ D)

example (hf : IsRepresentableEquivalence f) (hg : IsRepresentableEquivalence g) :
    IsRepresentableEquivalence (f ≫ g) :=
  (representableEquivalences C).comp_mem f g hf hg

example (hfg : IsRepresentableEquivalence (f ≫ g)) :
    IsRepresentableEquivalence f ↔ IsRepresentableEquivalence g :=
  ⟨fun hf ↦ (representableEquivalences C).of_precomp (W' := representableEquivalences C)
    f g hf hfg,
   fun hg ↦ (representableEquivalences C).of_postcomp (W' := representableEquivalences C)
    f g hg hfg⟩

example (K : InfinityCosmos C) (hf : IsRepresentableEquivalence f) :
    IsRepresentableEquivalence (K.brownSection f) ∧
      K.isofibrations (K.brownProjection f) ∧ IsRepresentableEquivalence (K.brownProjection f) :=
  ⟨K.representableEquivalence_brownSection f,
    (K.representableEquivalence_iff_trivialFibration_brownProjection f).mp hf⟩

end LeanFormalizations.InfinityCosmos.RepresentableEquivalenceClosureTests
