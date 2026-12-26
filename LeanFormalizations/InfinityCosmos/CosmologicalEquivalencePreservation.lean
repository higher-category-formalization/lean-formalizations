/-
Copyright (c) 2026 Keima Akasaka (YonohaDomi). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import LeanFormalizations.InfinityCosmos.CosmologicalHomotopyTwoFunctor
public import LeanFormalizations.InfinityCosmos.RepresentableEquivalenceOfInverse
public import LeanFormalizations.InfinityCosmos.SmotheringEquivalences

/-!
# Preservation of equivalences and trivial fibrations

Riehl–Verity, *Elements of ∞-Category Theory*, Lemma 1.3.2
([author p. 28](https://elements-book.github.io/elements.pdf#page=42)).
The actual inverse-pair characterization of representable equivalences
and the native 2-functor induced by an enriched functor are existing
providers. Mapping the adjointified inverse pair gives invertible cells
for the actual image of the original map and its inverse. This proves
preservation of equivalences even for a simplicial functor between
∞-cosmoi, without a local-equivalence hypothesis. Preservation of
trivial fibrations also uses preservation of isofibrations.
-/

@[expose] public section

open CategoryTheory Bicategory Enriched

universe u v w

namespace LeanFormalizations.InfinityCosmos.HomotopyTwoCategory

variable {C : Type u} {D : Type w} [Category.{v} C] [Category.{v} D]
    [SimplicialCategory C] [SimplicialCategory D]

/-- The actual image of any prescribed opposing pair carries invertible
unit and counit cells when the original pair does. No reflection or
local-equivalence property of the enriched functor is required. -/
theorem mapEnrichedInversePair (F : EnrichedFunctor SSet.{v} C D) {X Y : C}
    {f : X ⟶ Y} {g : Y ⟶ X}
    (η : 𝟙 (of X) ≅ ofHom f ≫ ofHom g) (ε : ofHom g ≫ ofHom f ≅ 𝟙 (of Y)) :
    Nonempty (𝟙 (of ((underlyingFunctor F).obj X)) ≅
      ofHom ((underlyingFunctor F).map f) ≫ ofHom ((underlyingFunctor F).map g)) ∧
    Nonempty (ofHom ((underlyingFunctor F).map g) ≫ ofHom ((underlyingFunctor F).map f) ≅
      𝟙 (of ((underlyingFunctor F).obj Y))) := by
  let e := Bicategory.Equivalence.mkOfAdjointifyCounit η ε
  let H := mapEnriched F
  let E := mapEquivalence H e
  change Nonempty (𝟙 (H.obj (of X)) ≅ E.hom ≫ E.inv) ∧
    Nonempty (E.inv ≫ E.hom ≅ 𝟙 (H.obj (of Y)))
  exact ⟨⟨E.unit⟩, ⟨E.counit⟩⟩

/-- Simplicial functors of ∞-cosmoi preserve their representable equivalences. -/
theorem preservesRepresentableEquivalence_of_enriched (K : InfinityCosmos C)
    (L : InfinityCosmos D) (F : EnrichedFunctor SSet.{v} C D)
    {X Y : C} {f : X ⟶ Y} (hf : IsRepresentableEquivalence f) :
    IsRepresentableEquivalence ((underlyingFunctor F).map f) := by
  obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ := (isRepresentableEquivalence_iff_exists_inverse K f).mp hf
  let g' : Y ⟶ X := g
  exact (isRepresentableEquivalence_iff_exists_inverse L _).mpr
    ⟨ofHom ((underlyingFunctor F).map g'), mapEnrichedInversePair F (g := g') η ε⟩

end LeanFormalizations.InfinityCosmos.HomotopyTwoCategory

namespace LeanFormalizations.CosmologicalFunctor

open InfinityCosmos HomotopyTwoCategory

variable {C : Type u} {D : Type w} [Category.{v} C] [Category.{v} D]
    [SimplicialCategory C] [SimplicialCategory D]
    {K : InfinityCosmos C} {L : InfinityCosmos D}
    (F : CosmologicalFunctor K L) {X Y : C} {f : X ⟶ Y}

/-- Elements 1.3.2, first clause, for the actual cosmological functor. -/
theorem preservesRepresentableEquivalence (hf : IsRepresentableEquivalence f) :
    IsRepresentableEquivalence ((underlyingFunctor F.enriched).map f) :=
  preservesRepresentableEquivalence_of_enriched K L F.enriched hf

/-- Elements 1.3.2, second clause, for the original isofibration/equivalence pair. -/
theorem preservesTrivialFibration (hp : K.isofibrations f) (hf : IsRepresentableEquivalence f) :
    L.isofibrations ((underlyingFunctor F.enriched).map f) ∧
    IsRepresentableEquivalence ((underlyingFunctor F.enriched).map f) :=
  ⟨F.preservesIsofibrations hp, F.preservesRepresentableEquivalence hf⟩

end LeanFormalizations.CosmologicalFunctor
