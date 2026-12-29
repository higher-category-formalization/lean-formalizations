module

public import LeanFormalizations.InfinityCosmos.CosmologicalRepresentability

/-!
# Retracts and two out of three for equivalences

Riehl–Verity, *Elements*, [Lemma 1.2.17][rv]. At each probe the test
is the inverse image of categorical equivalences under enriched
postcomposition. The same retract diagram or composable pair can be
tested independently at every probe. This works already for the
simplicial enrichment of the ambient category.

[rv]: https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=35

Uses Mathlib's [enriched representable][rep] by Joël Riou, [inverse
image for retracts][retract] by Jack McKoen and [inverse image for
two out of three][three] by Andrew Yang, Joël Riou and Aras Ergus.
Apache-2.0, see `LICENSES/Mathlib-Apache-2.0.txt`.

[rep]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Enriched/Ordinary/Basic.lean#L212-L213
[retract]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/MorphismProperty/Retract.lean#L29-L41
[three]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/MorphismProperty/Composition.lean#L468-L478
-/

@[expose] public section

open CategoryTheory Enriched

universe v u

namespace LeanFormalizations.InfinityCosmos

variable (C : Type u) [Category.{v} C] [SimplicialCategory C]

/-- The existing predicate on ambient maps, bundled for the morphism property API. -/
def representableEquivalences : MorphismProperty C :=
  fun _ _ f ↦ IsRepresentableEquivalence f

/-- Retracts in the arrow category induce retracts at every probe. -/
instance representableEquivalences_retracts :
    (representableEquivalences C).IsStableUnderRetracts where
  of_retract h hg X :=
    (SSet.categoricalEquivalences.inverseImage (eCoyoneda SSet.{v} X)).of_retract h (hg X)

/-- Composition and cancellation on either side hold in the original category. -/
instance representableEquivalences_twoOutOfThree :
    (representableEquivalences C).HasTwoOutOfThreeProperty where
  comp_mem f g hf hg X :=
    (SSet.categoricalEquivalences.inverseImage (eCoyoneda SSet.{v} X)).comp_mem f g (hf X) (hg X)
  of_postcomp f g hg hfg X :=
    let W := SSet.categoricalEquivalences.inverseImage (eCoyoneda SSet.{v} X)
    W.of_postcomp (W' := W) f g (hg X) (hfg X)
  of_precomp f g hf hfg X :=
    let W := SSet.categoricalEquivalences.inverseImage (eCoyoneda SSet.{v} X)
    W.of_precomp (W' := W) f g (hf X) (hfg X)

end LeanFormalizations.InfinityCosmos
