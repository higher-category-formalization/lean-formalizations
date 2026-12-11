module

public import LeanFormalizations.Quasicategories.PointFatJoinAttachment
import LeanFormalizations.Quasicategories.CategoricalEquivalenceSequential
import LeanFormalizations.Quasicategories.PointedCoproductComparison
import LeanFormalizations.Quasicategories.SimplicialJoinUnderColimits
import LeanFormalizations.Quasicategories.StandardFatPointJoinEquivalence
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal

/-!
# The categorical equivalence from the fat join with a point

The canonical comparison is a categorical equivalence for every
simplicial set. The proof uses the supplied standard-simplex
comparison, Mathlib's skeletal attachments and the actual sequential
colimit. See HTT Definition 4.2.1.1 and Proposition 4.2.1.2.
-/

public section

open CategoryTheory Limits MorphismProperty
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

open SSet

noncomputable section

private abbrev ordinaryPointJoinUnder := simplicialJoinUnderLeft (Δ[0] : SSet.{u})

private theorem comparison_sigma {I : Type u} (X : I → SSet.{u})
    (h : ∀ i, categoricalEquivalences (pointFatJoinComparison (X i))) :
    categoricalEquivalences (pointFatJoinComparison (∐ X)) := by
  let F := pointFatJoinUnderLeft.{u}
  let G := ordinaryPointJoinUnder.{u}
  let η := pointFatJoinComparisonUnderNatTrans.{u}
  let : PreservesColimitsOfSize.{u,u} F := pointFatJoinUnderLeft_preservesColimits
  let : PreservesColimitsOfShape (Discrete I) G :=
    simplicialJoinUnderLeft_preservesColimitsOfShape (Δ[0] : SSet.{u}) _
  let cF := Cofan.mk (F.obj (∐ X)) (fun i ↦ F.map (Sigma.ι X i))
  let cG := Cofan.mk (G.obj (∐ X)) (fun i ↦ G.map (Sigma.ι X i))
  let hcF : IsColimit cF := isColimitCofanMkObjOfIsColimit F X _ (coproductIsCoproduct X)
  let hcG : IsColimit cG := isColimitCofanMkObjOfIsColimit G X _ (coproductIsCoproduct X)
  let eF := hcF.coconePointUniqueUpToIso (underPointCofanIsColimit (fun i ↦ F.obj (X i)))
  let eG := (underPointCofanIsColimit (fun i ↦ G.obj (X i))).coconePointUniqueUpToIso hcG
  let m := underPointCoproductMap (fun i ↦ η.app (X i))
  have hm : categoricalEquivalences m.right := categoricalEquivalences_underPointCoproductMap _ h
  have compare : η.app (∐ X) = eF.hom ≫ m ≫ eG.hom := by
    apply hcF.hom_ext
    intro i
    change F.map (Sigma.ι X i.as) ≫ η.app (∐ X) = F.map (Sigma.ι X i.as) ≫ eF.hom ≫ m ≫ eG.hom
    rw [η.naturality]
    have hf : F.map (Sigma.ι X i.as) ≫ eF.hom = (underPointCofan (fun j ↦ F.obj (X j))).inj i.as :=
      hcF.comp_coconePointUniqueUpToIso_hom _ i
    have hg : (underPointCofan (fun j ↦ G.obj (X j))).inj i.as ≫ eG.hom = G.map (Sigma.ι X i.as) :=
      (underPointCofanIsColimit (fun j ↦ G.obj (X j))).comp_coconePointUniqueUpToIso_hom hcG i
    rw [reassoc_of% hf, underPointCofan_inj_coproductMap_assoc, hg]
  have hcompare := congrArg (fun f ↦ (Under.forget (Δ[0] : SSet.{u})).map f) compare
  rw [Functor.map_comp, Functor.map_comp] at hcompare
  change categoricalEquivalences ((Under.forget (Δ[0] : SSet.{u})).map (η.app (∐ X)))
  rw [hcompare]
  exact categoricalEquivalences.comp_mem _ _ (MorphismProperty.of_isIso _ _)
    (categoricalEquivalences.comp_mem _ _ hm (MorphismProperty.of_isIso _ _))

private theorem comparison_of_iso {X Y : SSet.{u}} (e : X ≅ Y)
    (h : categoricalEquivalences (pointFatJoinComparison X)) :
    categoricalEquivalences (pointFatJoinComparison Y) := by
  let F := pointFatJoinFunctor.{u}
  let G := ordinaryPointJoinUnder.{u} ⋙ Under.forget (Δ[0] : SSet.{u})
  let η := Functor.whiskerRight pointFatJoinComparisonUnderNatTrans (Under.forget (Δ[0] : SSet.{u}))
  have he : η.app Y = F.map e.inv ≫ η.app X ≫ G.map e.hom := by
    rw [← η.naturality e.hom, ← Category.assoc, ← F.map_comp, Iso.inv_hom_id, F.map_id, Category.id_comp]
  change categoricalEquivalences (η.app Y)
  rw [he]
  exact categoricalEquivalences.comp_mem _ _ (MorphismProperty.of_isIso _ _)
    (categoricalEquivalences.comp_mem _ _ h (MorphismProperty.of_isIso _ _))

private theorem comparison_initial (X : SSet.{u}) (hX : IsInitial X) :
    categoricalEquivalences (pointFatJoinComparison X) := by
  let F := pointFatJoinUnderLeft.{u}
  let G := ordinaryPointJoinUnder.{u}
  let : PreservesColimitsOfSize.{0,0} F := pointFatJoinUnderLeft_preservesColimits
  let : PreservesColimitsOfShape (Discrete PEmpty.{1}) G :=
    simplicialJoinUnderLeft_preservesColimitsOfShape (Δ[0] : SSet.{u}) _
  let hF : IsInitial (F.obj X) := hX.isInitialObj F
  let hG : IsInitial (G.obj X) := hX.isInitialObj G
  let η := pointFatJoinComparisonUnderNatTrans.{u}
  have : IsIso (η.app X) := isIso_of_isInitial hF hG _
  change categoricalEquivalences ((Under.forget (Δ[0] : SSet.{u})).map (η.app X))
  exact MorphismProperty.of_isIso _ _

private abbrev skeletonInclusion {X : SSet.{u}} : ((⊥ : X.Subcomplex) : SSet.{u}) ⟶ X :=
  Subcomplex.ι ⊥

private theorem comparison_skeleton (n : ℕ) (X : SSet.{u}) :
    categoricalEquivalences (pointFatJoinComparison
      (SSet.skeletonOfMono (skeletonInclusion (X := X)) n : SSet.{u})) := by
  induction n generalizing X with
  | zero =>
    exact comparison_of_iso (SSet.relativeCellComplex X).isoBot.symm
      (comparison_initial _ Subcomplex.isInitialBot)
  | succ n ih =>
    let k := skeletonInclusion (X := X)
    let A := SSet.relativeCellComplexOfMono.sigmaBoundary k n
    let B := SSet.relativeCellComplexOfMono.sigmaStdSimplex k n
    have hboundary : categoricalEquivalences (pointFatJoinComparison (∂Δ[n] : SSet.{u})) := by
      let Y := (∂Δ[n] : SSet.{u})
      have ht : SSet.skeletonOfMono (skeletonInclusion (X := Y)) n = ⊤ := by
        apply (Subcomplex.eq_top_iff_of_hasDimensionLT _ n).2
        intro d hd a _
        rw [SSet.skeletonOfMono_obj_eq_top _ hd]
        exact Set.mem_univ a
      have e : (SSet.skeletonOfMono (skeletonInclusion (X := Y)) n : SSet.{u}) ≅ Y :=
        Subcomplex.eqToIso ht ≪≫ Subcomplex.topIso Y
      exact comparison_of_iso e (ih Y)
    have hA : categoricalEquivalences (pointFatJoinComparison A) :=
      comparison_sigma _ (fun _ ↦ hboundary)
    have hB : categoricalEquivalences (pointFatJoinComparison B) :=
      comparison_sigma _ (fun _ ↦ categoricalEquivalences_pointFatJoinComparison_stdSimplex n)
    exact categoricalEquivalences_pointFatJoinComparison_of_isPushout
      (SSet.relativeCellComplexOfMono.isPushout k n).flip hA hB (ih X)

/-- For every simplicial set the canonical map from its fat join with a
prefixed point to its ordinary join with that point is a categorical equivalence. -/
theorem categoricalEquivalences_pointFatJoinComparison (X : SSet.{u}) :
    categoricalEquivalences (pointFatJoinComparison X) := by
  let S := SSet.relativeCellComplex X
  let F := pointFatJoinFunctor.{u}
  let G := ordinaryPointJoinUnder.{u} ⋙ Under.forget (Δ[0] : SSet.{u})
  let η := Functor.whiskerRight pointFatJoinComparisonUnderNatTrans (Under.forget (Δ[0] : SSet.{u}))
  let : PreservesColimitsOfShape ℕ F := pointFatJoinFunctor_preservesConnectedColimits ℕ
  let : PreservesColimitsOfShape ℕ G := simplicialJoinLeft_preservesConnectedColimits ℕ (Δ[0] : SSet.{u})
  let ηS := Functor.whiskerLeft S.F η
  have hS : categoricalEquivalences (colimMap ηS) :=
    categoricalEquivalences_colimMap_of_sequence ηS (fun n ↦ comparison_skeleton n X)
  let hF := isColimitOfPreserves F S.isColimit
  let hG := isColimitOfPreserves G S.isColimit
  let eF := hF.coconePointUniqueUpToIso (colimit.isColimit (S.F ⋙ F))
  let eG := (colimit.isColimit (S.F ⋙ G)).coconePointUniqueUpToIso hG
  have compare : η.app X = eF.hom ≫ colimMap ηS ≫ eG.hom := by
    apply hF.hom_ext
    intro n
    change F.map (S.incl.app n) ≫ η.app X = F.map (S.incl.app n) ≫ eF.hom ≫ colimMap ηS ≫ eG.hom
    have hn : F.map (S.incl.app n) ≫ η.app X = η.app (S.F.obj n) ≫ G.map (S.incl.app n) :=
      η.naturality (S.incl.app n)
    rw [hn]
    have hf : F.map (S.incl.app n) ≫ eF.hom = colimit.ι (S.F ⋙ F) n :=
      hF.comp_coconePointUniqueUpToIso_hom _ n
    have hg : colimit.ι (S.F ⋙ G) n ≫ eG.hom = G.map (S.incl.app n) :=
      (colimit.isColimit (S.F ⋙ G)).comp_coconePointUniqueUpToIso_hom hG n
    rw [reassoc_of% hf, ι_colimMap_assoc, hg]
    rfl
  change categoricalEquivalences (η.app X)
  rw [compare]
  exact categoricalEquivalences.comp_mem _ _ (MorphismProperty.of_isIso _ _)
    (categoricalEquivalences.comp_mem _ _ hS (MorphismProperty.of_isIso _ _))

end

end LeanFormalizations.Quasicategories
