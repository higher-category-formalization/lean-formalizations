module

public import LeanFormalizations.Quasicategories.CategoricalPushoutSpanEquivalences

import LeanFormalizations.Quasicategories.SimplicialDependentProduct

/-!
# Pushout gluing for simplicial pullback comparisons

A comparison over a fixed simplicial base induces actual maps of pullbacks
natural in the object over the base. Since simplicial slice pullback preserves
pushouts, these maps satisfy the categorical-equivalence gluing step of the
simplex tests in
[HTT §3.2.2](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap3sec2-straight.tex#L449-L475).
-/

open CategoryTheory Limits MorphismProperty

public section

universe u

namespace LeanFormalizations.Quasicategories

open SSet

/-- The actual pullback comparisons are natural in the simplicial set over the base. -/
@[expose] noncomputable def simplicialPullbackComparisonNatTrans {X Y Z : SSet.{u}}
    {p : X ⟶ Z} {r : Y ⟶ Z} (q : X ⟶ Y) (comm : q ≫ r = p) :
    Over.pullback p ⋙ Over.forget X ⟶ Over.pullback r ⋙ Over.forget Y where
  app T := pullback.lift (pullback.fst T.hom p) (pullback.snd T.hom p ≫ q) (by
    rw [Category.assoc, comm, pullback.condition])
  naturality {T U} f := by
    apply pullback.hom_ext <;> simp [Over.pullback_map_left, Category.assoc]

@[reassoc (attr := simp)]
theorem simplicialPullbackComparisonNatTrans_app_fst {X Y Z : SSet.{u}}
    {p : X ⟶ Z} {r : Y ⟶ Z} (q : X ⟶ Y) (comm : q ≫ r = p) (T : Over Z) :
    (simplicialPullbackComparisonNatTrans q comm).app T ≫ pullback.fst T.hom r =
      pullback.fst T.hom p :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem simplicialPullbackComparisonNatTrans_app_snd {X Y Z : SSet.{u}}
    {p : X ⟶ Z} {r : Y ⟶ Z} (q : X ⟶ Y) (comm : q ≫ r = p) (T : Over Z) :
    (simplicialPullbackComparisonNatTrans q comm).app T ≫ pullback.snd T.hom r =
      pullback.snd T.hom p ≫ q :=
  pullback.lift_snd _ _ _

/-- The induced pullback map is a categorical equivalence at a pushout over
the base when it is one at the three input objects and one attaching leg is monic. -/
theorem categoricalEquivalences_simplicialPullbackComparison_of_isPushout {X Y Z : SSet.{u}}
    {p : X ⟶ Z} {r : Y ⟶ Z} (q : X ⟶ Y) (comm : q ≫ r = p)
    {A B C P : Over Z} {f : A ⟶ B} [Mono f] {g : A ⟶ C} {i : B ⟶ P} {j : C ⟶ P}
    (h : IsPushout f g i j)
    (hA : categoricalEquivalences ((simplicialPullbackComparisonNatTrans q comm).app A))
    (hB : categoricalEquivalences ((simplicialPullbackComparisonNatTrans q comm).app B))
    (hC : categoricalEquivalences ((simplicialPullbackComparisonNatTrans q comm).app C)) :
    categoricalEquivalences ((simplicialPullbackComparisonNatTrans q comm).app P) := by
  let F := Over.pullback p ⋙ Over.forget X
  let G := Over.pullback r ⋙ Over.forget Y
  let η := simplicialPullbackComparisonNatTrans q comm
  let : (Over.pullback p).IsLeftAdjoint := simplicialSlicePullback_isLeftAdjoint p
  let : (Over.pullback r).IsLeftAdjoint := simplicialSlicePullback_isLeftAdjoint r
  have hF := IsPushout.map F h
  have hG := IsPushout.map G h
  let : Mono ((Over.pullback p).map f) := by infer_instance
  let : Mono ((Over.pullback r).map f) := by infer_instance
  let : Mono (F.map f) := Over.mono_left_of_mono ((Over.pullback p).map f)
  let : Mono (G.map f) := Over.mono_left_of_mono ((Over.pullback r).map f)
  let m := pushout.map (F.map f) (F.map g) (G.map f) (G.map g)
    (η.app B) (η.app C) (η.app A) (η.naturality f) (η.naturality g)
  have hm : categoricalEquivalences m :=
    categoricalEquivalences_pushout_map_of_mono_left (F.map f) (F.map g) (G.map f) (G.map g)
      (η.app A) (η.app B) (η.app C) (η.naturality f) (η.naturality g) hA hB hC
  have compare : η.app P = hF.isoPushout.hom ≫ m ≫ hG.isoPushout.inv := by
    apply hF.hom_ext
    · rw [η.naturality i, ← Category.assoc, hF.inl_isoPushout_hom,
        ← Category.assoc, pushout.inl_desc, Category.assoc, hG.inl_isoPushout_inv]
    · rw [η.naturality j, ← Category.assoc, hF.inr_isoPushout_hom,
        ← Category.assoc, pushout.inr_desc, Category.assoc, hG.inr_isoPushout_inv]
  change categoricalEquivalences (η.app P)
  rw [compare]
  exact categoricalEquivalences.comp_mem _ _ (MorphismProperty.of_isIso _ _)
    (categoricalEquivalences.comp_mem _ _ hm (MorphismProperty.of_isIso _ _))

end LeanFormalizations.Quasicategories
