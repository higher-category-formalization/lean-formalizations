module

public import LeanFormalizations.Quasicategories.PointFatJoinConnectedColimits
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
import LeanFormalizations.Quasicategories.CategoricalPushoutSpanEquivalences
import LeanFormalizations.Quasicategories.PointFatJoinMono
import LeanFormalizations.Quasicategories.SimplicialJoinMonomorphisms

/-!
# Gluing the actual fat point join comparison

On the supplied pushout of a simplicial monomorphism both join functors
produce actual pushouts along monomorphisms. The canonical map between
those pushouts is the fat-to-ordinary comparison on the pushout object.
This supplies the attachment step of Lurie, HTT Proposition 4.2.1.2.
-/

public section

open CategoryTheory Limits MonoidalCategory MorphismProperty
open scoped CategoryTheory.Prod Simplicial

universe u

namespace LeanFormalizations.Quasicategories

open SSet

/-- The actual fat-to-ordinary point join comparison is a categorical
equivalence on a supplied pushout along a monomorphism whenever the
comparison is a categorical equivalence on the three input objects. -/
theorem categoricalEquivalences_pointFatJoinComparison_of_isPushout
    {A B C P : SSet.{u}} {f : A ⟶ B} [Mono f] {g : A ⟶ C} {i : B ⟶ P} {j : C ⟶ P}
    (h : IsPushout f g i j)
    (hA : categoricalEquivalences (pointFatJoinComparison A))
    (hB : categoricalEquivalences (pointFatJoinComparison B))
    (hC : categoricalEquivalences (pointFatJoinComparison C)) :
    categoricalEquivalences (pointFatJoinComparison P) := by
  let F := pointFatJoinFunctor.{u}
  let G := simplicialJoinUnderLeft (Δ[0] : SSet.{u}) ⋙ Under.forget (Δ[0] : SSet.{u})
  let : PreservesColimitsOfShape WalkingSpan G := simplicialJoinLeft_preservesPushouts Δ[0]
  have hF : IsPushout (F.map f) (F.map g) (F.map i) (F.map j) := isPushout_pointFatJoinMap h
  have hG := IsPushout.map G h
  let : Mono (F.map f) := mono_pointFatJoinMap_of_mono f
  let : Mono (G.map f) := simplicialJoin_map_mono (𝟙 (Δ[0] : SSet.{u})) f
  let η := Functor.whiskerRight pointFatJoinComparisonUnderNatTrans (Under.forget (Δ[0] : SSet.{u}))
  let eF := hF.isoPushout
  let eG := hG.isoPushout
  let m := pushout.map (F.map f) (F.map g) (G.map f) (G.map g)
    (η.app B) (η.app C) (η.app A) (η.naturality f) (η.naturality g)
  have hm : categoricalEquivalences m :=
    categoricalEquivalences_pushout_map_of_mono_left (F.map f) (F.map g) (G.map f) (G.map g)
      (η.app A) (η.app B) (η.app C) (η.naturality f) (η.naturality g) hA hB hC
  have compare : η.app P = eF.hom ≫ m ≫ eG.inv := by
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
