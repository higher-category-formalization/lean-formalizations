module

public import LeanFormalizations.Quasicategories.CovariantMappingSimplexFunctoriality
public import LeanFormalizations.Quasicategories.CovariantMappingSimplexFibers
public import LeanFormalizations.Quasicategories.CategoricalEquivalences

import LeanFormalizations.Quasicategories.CategoricalProducts
import LeanFormalizations.Quasicategories.CategoricalPushoutSpanEquivalences
import Mathlib.AlgebraicTopology.SimplicialSet.Boundary

/-!
# Categorical equivalences of covariant mapping simplices

An objectwise categorical equivalence induces a categorical equivalence on
covariant mapping simplices. The proof uses the dimension-zero identification
and induction along the first-coface pushouts, as in the covariant form of
[HTT §3.2.2](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap3sec2-straight.tex#L398-L402).
-/

open CategoryTheory Limits MonoidalCategory MorphismProperty SSet
open CartesianMonoidalCategory (fst snd)
open scoped Simplicial

public section

universe u

namespace LeanFormalizations.Quasicategories

private theorem mono_whiskerLeft_map (K : SSet.{u}) {L M : SSet.{u}} (j : L ⟶ M)
    [Mono j] : Mono (K ◁ j) := by
  constructor
  intro Z f g h
  apply CartesianMonoidalCategory.hom_ext
  · simpa [Category.assoc] using congrArg (· ≫ fst K M) h
  · apply (cancel_mono j).1
    simpa [Category.assoc] using congrArg (· ≫ snd K M) h

set_option backward.isDefEq.respectTransparency false in
private theorem zeroIso_inv_diagramMap {A B : Fin 1 ⥤ SSet.{u}} (η : A ⟶ B) :
    (covariantMappingSimplexZeroIso A).inv ≫ covariantMappingSimplexDiagramMap η =
      η.app 0 ≫ (covariantMappingSimplexZeroIso B).inv := by
  ext d x
  change (covariantMappingSimplexDiagramMap η).app d ((covariantMappingSimplexZeroIso A).inv.app d x) =
    (covariantMappingSimplexZeroIso B).inv.app d ((η.app 0).app d x)
  rw [covariantMappingSimplexZeroIso_inv_app, covariantMappingSimplexZeroIso_inv_app]
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- An objectwise categorical equivalence induces a categorical equivalence on covariant mapping simplices. -/
theorem categoricalEquivalences_covariantMappingSimplexDiagramMap {n : ℕ} :
    ∀ {A B : Fin (n + 1) ⥤ SSet.{u}} (η : A ⟶ B),
      (∀ i, categoricalEquivalences (η.app i)) →
        categoricalEquivalences (covariantMappingSimplexDiagramMap η) := by
  induction n with
  | zero =>
    intro A B η hη
    let e : Arrow.mk (η.app 0) ≅ Arrow.mk (covariantMappingSimplexDiagramMap η) :=
      Arrow.isoMk (covariantMappingSimplexZeroIso A).symm (covariantMappingSimplexZeroIso B).symm
        (zeroIso_inv_diagramMap η)
    exact (categoricalEquivalences.arrow_mk_iso_iff e).1 (hη 0)
  | succ n ih =>
    intro A B η hη
    let δ := SimplexCategory.δ (0 : Fin (n + 2))
    let j := stdSimplex.{u}.map δ
    let faceProductMap := η.app 0 ▷ (Δ[n] : SSet.{u})
    let fullProductMap := η.app 0 ▷ (Δ[n + 1] : SSet.{u})
    let η' := Functor.whiskerLeft δ.toOrderHom.toFunctor η
    let tailMap := covariantMappingSimplexDiagramMap η'
    let topA := covariantMappingSimplexProductRestriction A j ≫
      (isPullback_covariantMappingSimplexMap A δ).isoPullback.inv
    let topB := covariantMappingSimplexProductRestriction B j ≫
      (isPullback_covariantMappingSimplexMap B δ).isoPullback.inv
    let rightA := covariantMappingSimplexMap A δ
    let rightB := covariantMappingSimplexMap B δ
    let leftA := A.obj 0 ◁ j
    let leftB := B.obj 0 ◁ j
    let bottomA := covariantMappingSimplexInitialProductMap A
    let bottomB := covariantMappingSimplexInitialProductMap B
    let diagramMap := covariantMappingSimplexDiagramMap η
    have pA : IsPushout topA leftA rightA bottomA := isPushout_covariantMappingSimplex_firstCoface A
    have pB : IsPushout topB leftB rightB bottomB := isPushout_covariantMappingSimplex_firstCoface B
    let : Mono j := by
      change Mono (stdSimplex.δ (0 : Fin (n + 2)))
      infer_instance
    let : Mono rightB := (isPullback_covariantMappingSimplexMap B δ).mono_fst_of_mono
    have hleft : leftA ≫ fullProductMap = faceProductMap ≫ leftB := whisker_exchange (η.app 0) j
    have hright : rightA ≫ diagramMap = tailMap ≫ rightB := covariantMappingSimplexMap_diagramMap η δ
    have hbottom : bottomA ≫ diagramMap = fullProductMap ≫ bottomB :=
      covariantMappingSimplexInitialProductMap_diagramMap η
    have htop : topA ≫ tailMap = faceProductMap ≫ topB := by
      apply (cancel_mono rightB).1
      rw [Category.assoc, ← hright, ← Category.assoc, pA.w, Category.assoc, hbottom,
        ← Category.assoc, hleft, Category.assoc, ← pB.w, ← Category.assoc]
    have ha : categoricalEquivalences faceProductMap := categoricalEquivalences.whiskerRight (hη 0) _
    have hb : categoricalEquivalences tailMap := ih η' (fun i ↦ hη (δ.toOrderHom i))
    have hc : categoricalEquivalences fullProductMap := categoricalEquivalences.whiskerRight (hη 0) _
    let : Mono leftA := mono_whiskerLeft_map (A.obj 0) j
    let : Mono leftB := mono_whiskerLeft_map (B.obj 0) j
    have h := categoricalEquivalences_pushout_map_of_mono_left leftA topA leftB topB
      faceProductMap fullProductMap tailMap hleft htop ha hc hb
    let chosenMap := pushout.map leftA topA leftB topB fullProductMap tailMap faceProductMap hleft htop
    let e : Arrow.mk diagramMap ≅ Arrow.mk chosenMap :=
      Arrow.isoMk pA.flip.isoPushout pB.flip.isoPushout (by
        change pA.flip.isoPushout.hom ≫ chosenMap =
          diagramMap ≫ pB.flip.isoPushout.hom
        apply pA.flip.hom_ext
        · calc
            _ = fullProductMap ≫ pushout.inl leftB topB := by simp [chosenMap]
            _ = (fullProductMap ≫ bottomB) ≫ pB.flip.isoPushout.hom := by
              rw [Category.assoc, pB.flip.inl_isoPushout_hom]
            _ = _ := by rw [← hbottom, Category.assoc]
        · calc
            _ = tailMap ≫ pushout.inr leftB topB := by simp [chosenMap]
            _ = (tailMap ≫ rightB) ≫ pB.flip.isoPushout.hom := by
              rw [Category.assoc, pB.flip.inr_isoPushout_hom]
            _ = _ := by rw [← hright, Category.assoc])
    exact (categoricalEquivalences.arrow_mk_iso_iff e).2 h

end LeanFormalizations.Quasicategories
