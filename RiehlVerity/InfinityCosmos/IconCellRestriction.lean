module

public import LeanFormalizations.Quasicategories.RelativeCellPullback
public import LeanFormalizations.InfinityCosmos.CoherentBoundaryLeibnizLifting
import LeanFormalizations.InfinityCosmos.LeibnizCotensor

/-!
# Icon restriction at one enriched cell attachment

For the one-cell case of Riehl–Verity, *Homotopy coherent adjunctions
and the formal theory of monads*, 4.4.1–2, allow both the old diagram
and the target diagram to vary over every parameter. The change of
matching objects is cartesian for the whole Leibniz map. Taking the
cell to be a walking arrow reduces lifting to the one affected hom.
-/

public section

open CategoryTheory Limits EnrichedCategory MonoidalCategory MorphismProperty SSet
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories.FixedFunctionMappingSpace.Icon

open RightMappingComparison SimplicialWalkingArrow
attribute [local instance] enrichedFunctorCategory

noncomputable section

set_option backward.isDefEq.respectTransparency false

variable {C D P W : SCat.{u}}

section

variable {U V : SCat.{u}} {f : U ⟶ V} {g : U ⟶ W} {i : V ⟶ P} {j : W ⟶ P}
  (h : IsPushout f g i j) (p : C ⟶ D) (φ : P → C)

local notation "a" => post (φ ∘ j.obj) p
local notation "b" => pre (p.obj ∘ φ) j

/-- Match the original source family with the target family restricted
to the new piece. The pushout equation transports the shared labels. -/
def restrictMatching : enrichedMatching j p φ ⟶ enrichedMatching f p (φ ∘ i.obj) :=
  pullback.lift (pullback.fst a b ≫ oldSharedRestriction h φ)
    (pullback.snd a b ≫ pre (p.obj ∘ φ) i) (by
      rw [Category.assoc, oldSharedRestriction, restriction_post, ← Category.assoc,
        pullback.condition, Category.assoc, Category.assoc]
      exact congrArg (pullback.snd a b ≫ ·)
        (pushoutMapping_isPullback h (p.obj ∘ φ)).w.symm)

@[reassoc] theorem restrictMatching_fst :
    restrictMatching h p φ ≫ pullback.fst _ _ = pullback.fst a b ≫ oldSharedRestriction h φ :=
  pullback.lift_fst ..

@[reassoc] theorem restrictMatching_snd :
    restrictMatching h p φ ≫ pullback.snd _ _ = pullback.snd a b ≫ pre (p.obj ∘ φ) i :=
  pullback.lift_snd ..

/-- Changing the source by a pushout pulls back the full comparison map. -/
theorem pushout :
    IsPullback (pre φ i) (enrichedComparison j p φ)
      (enrichedComparison f p (φ ∘ i.obj)) (restrictMatching h p φ) := by
  have d := pushoutMapping_isPullback h φ
  refine IsPullback.mk' ?_ ?_ ?_
  · apply pullback.hom_ext
    · rw [Category.assoc, enrichedComparison_fst, Category.assoc, restrictMatching_fst,
        enrichedComparison_fst_assoc]
      exact d.w
    · rw [Category.assoc, enrichedComparison_snd, Category.assoc, restrictMatching_snd,
        enrichedComparison_snd_assoc, pre_post]
  · intro T x y h₁ h₂
    apply d.hom_ext h₁
    simpa only [Category.assoc, enrichedComparison_fst] using
      congrArg (· ≫ pullback.fst a b) h₂
  · intro T m n e
    have u : m ≫ pre (φ ∘ i.obj) f = (n ≫ pullback.fst a b) ≫ oldSharedRestriction h φ := by
      simpa only [Category.assoc, enrichedComparison_fst, restrictMatching_fst] using
        congrArg (· ≫ pullback.fst _ _) e
    have v : m ≫ post (φ ∘ i.obj) p = n ≫ pullback.snd a b ≫ pre (p.obj ∘ φ) i := by
      simpa only [Category.assoc, enrichedComparison_snd, restrictMatching_snd] using
        congrArg (· ≫ pullback.snd _ _) e
    refine ⟨d.lift m _ u, d.lift_fst .., ?_⟩
    apply pullback.hom_ext
    · rw [Category.assoc, enrichedComparison_fst, d.lift_snd]
    · rw [Category.assoc, enrichedComparison_snd]
      apply (pushoutMapping_isPullback h (p.obj ∘ φ)).hom_ext
      · rw [Category.assoc, ← pre_post i p φ, ← Category.assoc, d.lift_fst, v, Category.assoc]
      · rw [Category.assoc, ← pre_post j p φ, ← Category.assoc, d.lift_snd,
          Category.assoc, pullback.condition, Category.assoc]

end

variable {K L : SSet.{u}} {r : K ⟶ L} {g : asSCat K ⟶ W} {i : asSCat L ⟶ P}
  {j : W ⟶ P} (h : IsPushout (walkingSimplicialArrow.map r) g i j) (p : C ⟶ D) (φ : P → C)

local notation "ℓ" => (φ ∘ i.obj)
local notation "c" => cellHomMap p ℓ

/-- The restriction is a base change of the Leibniz cotensor of the
attaching map with the actual map between the two labelled homs. -/
theorem cell :
    IsPullback (pre φ i ≫ (walkingArrowIso ℓ).hom) (enrichedComparison j p φ)
      (KanGeneratorSquare.comparison r c)
      (restrictMatching h p φ ≫ (walkingMatchingIso r p ℓ).hom) := by
  refine (pushout h p φ).of_iso (Iso.refl _) (walkingArrowIso ℓ) (Iso.refl _)
    (walkingMatchingIso r p ℓ) ?_ ?_ ?_ ?_
  · simp only [Iso.refl_hom, Category.id_comp]
  · simp only [Iso.refl_hom, Category.id_comp, Category.comp_id]
  · exact walkingComparison r p ℓ
  · simp only [Iso.refl_hom, Category.id_comp]

include h in
/-- Only the target hom at the attaching labels must be a quasicategory. -/
theorem isofibration [Mono r]
    [Quasicategory (p.obj (ℓ .source) ⟶[SSet] p.obj (ℓ .target))]
    (hp : quasicategoryIsofibrations c) : quasicategoryIsofibrations (enrichedComparison j p φ) :=
  quasicategoryIsofibrations.of_isPullback (cell h p φ)
    (quasicategoryIsofibrations_leibnizCotensor hp
      (Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom r c))

include h in
/-- A trivial local lifting hypothesis yields relative extensions over
every parameter mono, without any fibrancy assumption on the homs. -/
theorem trivial [Mono r] (hp : (monomorphisms SSet).rlp c) :
    (monomorphisms SSet).rlp (enrichedComparison j p φ) :=
  (monomorphisms SSet).rlp.of_isPullback (cell h p φ)
    (rlp_monomorphisms_leibnizCotensor hp
      (Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom r c))

end

end LeanFormalizations.Quasicategories.FixedFunctionMappingSpace.Icon
