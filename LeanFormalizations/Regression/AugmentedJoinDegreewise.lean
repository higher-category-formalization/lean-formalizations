import LeanFormalizations.Quasicategories.AugmentedJoinDegreewise

open CategoryTheory Limits MonoidalCategory Opposite
open scoped CategoryTheory.Prod CategoryTheory.MonoidalCategory.ExternalProduct Simplicial

universe u
namespace LeanFormalizations.Quasicategories.Cisinski3411
open AugmentedSimplexCategory

local notation "joinUnit" => augmentedOrdinalSum.lanUnit

-- Ordinary-import tests of all seven actual original receiver declarations.
example (X Y : AugmentedSSet.{u}) (K : AugmentedSimplexCategory)
    (c : Fin (vertexCount K + 1)) :
    augmentedCutTerms X Y K c =
      (X.obj (op (ofVertexCount c.val)) ×
        Y.obj (op (ofVertexCount (vertexCount K - c.val)))) :=
  augmentedCutTerms_eq X Y K c

noncomputable example (X Y : AugmentedSSet.{u}) (K : AugmentedSimplexCategory) :
    (Σ c : Fin (vertexCount K + 1), augmentedCutTerms X Y K c) ≃
      (augmentedJoinBifunctor.obj (X, Y)).obj (op K) :=
  augmentedDegreeEquiv X Y K

example (X Y : AugmentedSSet.{u}) (K : AugmentedSimplexCategory)
    (c : Fin (vertexCount K + 1)) (p : augmentedCutTerms X Y K c) :
    augmentedDegreeEquiv X Y K ⟨c, p⟩ =
      (((joinUnit).app (X ⊠ Y)).app (joinCutObject K c).left ≫
        (augmentedJoinBifunctor.obj (X, Y)).map (joinCutObject K c).hom) p :=
  augmentedDegreeEquiv_mk X Y K c p

example {X Y X' Y' : AugmentedSSet.{u}} (f : X ⟶ X') (g : Y ⟶ Y')
    (K : AugmentedSimplexCategory) (c : Fin (vertexCount K + 1))
    (p : augmentedCutTerms X Y K c) :
    (augmentedJoinBifunctor.map (f ×ₘ g)).app (op K) (augmentedDegreeEquiv X Y K ⟨c, p⟩) =
      augmentedDegreeEquiv X' Y' K ⟨c,
        (f.app (joinCutObject K c).left.1 p.1,
          g.app (joinCutObject K c).left.2 p.2)⟩ :=
  augmentedDegreeEquiv_map f g K c p

noncomputable example (X Y : AugmentedSSet.{u}) (K : AugmentedSimplexCategory) :
    (Σ c : Fin (vertexCount K + 1), literalCutTerms X Y K c) ≃
      (augmentedJoinBifunctor.obj (X, Y)).obj (op K) :=
  literalAugmentedJoinDegreeEquiv X Y K

example (X Y : AugmentedSSet.{u}) (K : AugmentedSimplexCategory)
    (c : Fin (vertexCount K + 1)) (p : literalCutTerms X Y K c) :
    literalAugmentedJoinDegreeEquiv X Y K ⟨c, p⟩ =
      (((joinUnit).app (X ⊠ Y)).app (joinCutObject K c).left ≫
        (augmentedJoinBifunctor.obj (X, Y)).map (joinCutObject K c).hom)
          (cast (augmentedCutTerms_eq X Y K c).symm p) :=
  literalAugmentedJoinDegreeEquiv_mk X Y K c p

example {X Y X' Y' : AugmentedSSet.{u}} (f : X ⟶ X') (g : Y ⟶ Y')
    (K : AugmentedSimplexCategory) (c : Fin (vertexCount K + 1))
    (p : literalCutTerms X Y K c) :
    (augmentedJoinBifunctor.map (f ×ₘ g)).app (op K)
        (literalAugmentedJoinDegreeEquiv X Y K ⟨c, p⟩) =
      literalAugmentedJoinDegreeEquiv X' Y' K ⟨c,
        (f.app (op (ofVertexCount c.val)) p.1,
          g.app (op (ofVertexCount (vertexCount K - c.val))) p.2)⟩ :=
  literalAugmentedJoinDegreeEquiv_map f g K c p

-- Genuinely nonterminal augmented values, so empty factors cannot be
-- replaced by a singleton as in the ordinary join.
local notation "emptyOrdinal" => (WithInitial.star : AugmentedSimplexCategory)
local notation "oneOrdinal" => (WithInitial.of ⦋1⦌ : AugmentedSimplexCategory)

abbrev boolAug : AugmentedSSet.{0} :=
  (CategoryTheory.Functor.const AugmentedSimplexCategoryᵒᵖ).obj Bool

def flipAug : boolAug ⟶ boolAug :=
  (CategoryTheory.Functor.const AugmentedSimplexCategoryᵒᵖ).map (↾Bool.not)

example :
    literalAugmentedJoinDegreeEquiv boolAug boolAug emptyOrdinal ⟨0, (false, true)⟩ ≠
      literalAugmentedJoinDegreeEquiv boolAug boolAug emptyOrdinal ⟨0, (true, true)⟩ := by
  intro h
  have hh := (literalAugmentedJoinDegreeEquiv boolAug boolAug emptyOrdinal).injective h
  have hv := congrArg (fun z : Σ c : Fin (vertexCount emptyOrdinal + 1),
      literalCutTerms boolAug boolAug emptyOrdinal c => (show Bool from z.2.1)) hh
  change false = true at hv
  contradiction

example :
    (augmentedJoinBifunctor.map (flipAug ×ₘ 𝟙 boolAug)).app (op emptyOrdinal)
        (literalAugmentedJoinDegreeEquiv boolAug boolAug emptyOrdinal ⟨0, (false, true)⟩) =
      literalAugmentedJoinDegreeEquiv boolAug boolAug emptyOrdinal ⟨0, (true, true)⟩ :=
  literalAugmentedJoinDegreeEquiv_map flipAug (𝟙 boolAug) emptyOrdinal 0 (false, true)

example :
    (augmentedJoinBifunctor.map (flipAug ×ₘ flipAug)).app (op oneOrdinal)
        (literalAugmentedJoinDegreeEquiv boolAug boolAug oneOrdinal ⟨1, (false, true)⟩) =
      literalAugmentedJoinDegreeEquiv boolAug boolAug oneOrdinal ⟨1, (true, false)⟩ :=
  literalAugmentedJoinDegreeEquiv_map flipAug flipAug oneOrdinal 1 (false, true)

example :
    literalAugmentedJoinDegreeEquiv boolAug boolAug oneOrdinal ⟨0, (false, true)⟩ ≠
      literalAugmentedJoinDegreeEquiv boolAug boolAug oneOrdinal ⟨2, (false, true)⟩ := by
  intro h
  have hh := (literalAugmentedJoinDegreeEquiv boolAug boolAug oneOrdinal).injective h
  have hc := congrArg Sigma.fst hh
  change (0 : Fin 3) = 2 at hc
  exact (by decide : (0 : Fin 3) ≠ 2) hc

end LeanFormalizations.Quasicategories.Cisinski3411
