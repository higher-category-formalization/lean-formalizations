module

public import LeanFormalizations.Quasicategories.CategoricalBrownFactorization
public import LeanFormalizations.Quasicategories.QuasicategoryReplacement

/-!
# Generators for categorical equivalences

Cisinski, *Higher Categories and Homotopical Algebra*, Proposition 3.6.2.
Inner-anodyne quasicategory replacement reduces the generation argument to
Brown factorization between quasicategories.
-/

public section

open CategoryTheory MorphismProperty

universe u

namespace SSet

/-- Categorical equivalences are the least class with two-out-of-three containing
the inner-anodyne extensions and the trivial fibrations between quasicategories. -/
theorem isLeast_categoricalEquivalences :
    IsLeast
      {W : MorphismProperty SSet.{u} |
        W.HasTwoOutOfThreeProperty ∧ innerAnodyneExtensions.{u} ≤ W ∧
          ∀ ⦃A B : SSet.{u}⦄, A.Quasicategory → B.Quasicategory →
            ∀ (f : A ⟶ B), (monomorphisms SSet.{u}).rlp f → W f}
      categoricalEquivalences.{u} := by
  refine ⟨⟨inferInstance, ?_, ?_⟩, ?_⟩
  · intro A B f hf
    exact hf.categoricalEquivalence
  · intro A B hA hB f hf
    exact categoricalEquivalence_of_rlp_monomorphisms hf
  · intro W hW X Y f hf
    obtain ⟨hTwo, hInner, hTrivial⟩ := hW
    let : W.HasTwoOutOfThreeProperty := hTwo
    have hf' := (categoricalEquivalences_quasicategoryReplacement_map_iff f).2 hf
    obtain ⟨P, hP, s, r, t, hsr, hst, hr, ht⟩ := hf'.exists_brownFactorization
    have hX := quasicategoryReplacement_quasicategory X
    have hY := quasicategoryReplacement_quasicategory Y
    have hId : W (𝟙 (quasicategoryReplacement.obj X)) :=
      hTrivial hX hX _ (rlp_of_isIso _ _)
    have hs : W s := W.of_postcomp s r (hTrivial hP hX r hr) (hsr.symm ▸ hId)
    have hRep : W (quasicategoryReplacement.map f) :=
      hst ▸ W.comp_mem s t hs (hTrivial hP hY t ht)
    have hNat : f ≫ quasicategoryReplacementUnit.app Y =
        quasicategoryReplacementUnit.app X ≫ quasicategoryReplacement.map f :=
      quasicategoryReplacementUnit.naturality f
    apply W.of_postcomp f _ (hInner _ (innerAnodyneExtensions_quasicategoryReplacementUnit Y))
    rw [hNat]
    exact W.comp_mem _ _ (hInner _ (innerAnodyneExtensions_quasicategoryReplacementUnit X)) hRep

end SSet
