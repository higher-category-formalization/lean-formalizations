module

public import LeanFormalizations.Quasicategories.SimplicialPullbackComparisonColimits

import LeanFormalizations.Quasicategories.SimplicialDependentProduct
import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
import Mathlib.CategoryTheory.Limits.Over

/-!
# Simplex tests for simplicial pullback comparisons

Categorical equivalence of the actual pullback comparisons on all standard
simplices over a base implies categorical equivalence on every test over that
base. The proof assembles the actual skeletal pushouts and takes their
sequential colimit. This proves
[HTT Proposition 3.2.2.8](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap3sec2-straight.tex#L439-L475).
-/

open CategoryTheory Limits MorphismProperty SSet
open scoped Simplicial

public section

universe u

namespace LeanFormalizations.Quasicategories

private abbrev skeletonInclusion {T : SSet.{u}} : ((⊥ : T.Subcomplex) : SSet.{u}) ⟶ T :=
  Subcomplex.ι ⊥

private noncomputable abbrev skeletonOver {Z : SSet.{u}} (T : Over Z) (n : ℕ) : Over Z :=
  Over.mk (Subcomplex.ι (SSet.skeletonOfMono (skeletonInclusion (T := T.left)) n) ≫ T.hom)

private abbrev comparisonEquivalence {X Y Z : SSet.{u}} {p : X ⟶ Z} {r : Y ⟶ Z}
    (q : X ⟶ Y) (comm : q ≫ r = p) (T : Over Z) : Prop :=
  categoricalEquivalences ((simplicialPullbackComparisonNatTrans q comm).app T)

variable {X Y Z : SSet.{u}} {p : X ⟶ Z} {r : Y ⟶ Z} (q : X ⟶ Y) (comm : q ≫ r = p)

private theorem comparisonEquivalence_of_initial {T : Over Z} (hT : IsInitial T.left) :
    comparisonEquivalence q comm T := by
  let initial : IsInitial T :=
    IsInitial.ofUniqueHom (fun U ↦ Over.homMk (hT.to U.left) (hT.hom_ext _ _))
      (fun _ _ ↦ Over.OverMorphism.ext (hT.hom_ext _ _))
  let : (Over.pullback p).IsLeftAdjoint := simplicialSlicePullback_isLeftAdjoint p
  let : (Over.pullback r).IsLeftAdjoint := simplicialSlicePullback_isLeftAdjoint r
  let : IsIso ((simplicialPullbackComparisonNatTrans q comm).app T) :=
    isIso_of_isInitial (initial.isInitialObj (Over.pullback p ⋙ Over.forget X))
      (initial.isInitialObj (Over.pullback r ⋙ Over.forget Y)) _
  exact categoricalEquivalences.of_isIso _

private theorem comparisonEquivalence_of_iso {T U : Over Z} (e : T ≅ U)
    (h : comparisonEquivalence q comm T) : comparisonEquivalence q comm U := by
  let F := Over.pullback p ⋙ Over.forget X
  let G := Over.pullback r ⋙ Over.forget Y
  let η := simplicialPullbackComparisonNatTrans q comm
  let a : Arrow.mk (η.app T) ≅ Arrow.mk (η.app U) :=
    Arrow.isoMk (F.mapIso e) (G.mapIso e) (η.naturality e.hom)
  exact (categoricalEquivalences.arrow_mk_iso_iff a).1 h

private theorem comparisonEquivalence_coproduct {I : Type u} {D : I → SSet.{u}}
    (b : ∐ D ⟶ Z) (h : ∀ i, comparisonEquivalence q comm (Over.mk (Sigma.ι D i ≫ b))) :
    comparisonEquivalence q comm (Over.mk b) := by
  let E := fun i ↦ Over.mk (Sigma.ι D i ≫ b)
  let legs (i : I) : E i ⟶ Over.mk b := Over.homMk (Sigma.ι D i) rfl
  let c : Cofan E := Cofan.mk (Over.mk b) legs
  let hc : IsColimit c :=
    isColimitOfIsColimitCofanMkObj (Over.forget Z) E legs (coproductIsCoproduct D)
  exact categoricalEquivalences_simplicialPullbackComparison_of_isCofan q comm (D := E) (c := c) hc h

private theorem comparisonEquivalence_skeleton
    (h : ∀ (n : ℕ) (b : (Δ[n] : SSet.{u}) ⟶ Z), comparisonEquivalence q comm (Over.mk b))
    (n : ℕ) (T : Over Z) : comparisonEquivalence q comm (skeletonOver T n) := by
  induction n generalizing T with
  | zero =>
    exact comparisonEquivalence_of_initial q comm
      (Subcomplex.isInitialBot.ofIso (SSet.relativeCellComplex T.left).isoBot.symm)
  | succ n ih =>
    have boundaryTest (b : (∂Δ[n] : SSet.{u}) ⟶ Z) :
        comparisonEquivalence q comm (Over.mk b) := by
      let B := (∂Δ[n] : SSet.{u})
      have ht : SSet.skeletonOfMono (skeletonInclusion (T := B)) n = ⊤ := by
        apply (Subcomplex.eq_top_iff_of_hasDimensionLT _ n).2
        intro d hd a _
        rw [SSet.skeletonOfMono_obj_eq_top _ hd]
        exact Set.mem_univ a
      let e := Subcomplex.eqToIso ht ≪≫ Subcomplex.topIso B
      let eOver : skeletonOver (Over.mk b) n ≅ Over.mk b :=
        Over.isoMk e (by
          change e.hom ≫ b = Subcomplex.ι _ ≫ b
          simp [e, Subcomplex.eqToIso])
      exact comparisonEquivalence_of_iso q comm eOver (ih (Over.mk b))
    let k := skeletonInclusion (T := T.left)
    let P := skeletonOver T (n + 1)
    let C := skeletonOver T n
    let B := Over.mk (SSet.relativeCellComplexOfMono.b k n ≫ P.hom)
    let A := Over.mk (SSet.relativeCellComplexOfMono.l k n ≫ B.hom)
    have hr : SSet.relativeCellComplexOfMono.r k n ≫ P.hom = C.hom := by
      change SSet.relativeCellComplexOfMono.r k n ≫ Subcomplex.ι _ ≫ T.hom =
        Subcomplex.ι _ ≫ T.hom
      rw [← Category.assoc, Subcomplex.homOfLE_ι]
    let f : A ⟶ B := Over.homMk (SSet.relativeCellComplexOfMono.l k n) rfl
    let g : A ⟶ C := Over.homMk (SSet.relativeCellComplexOfMono.t k n) (by
      change SSet.relativeCellComplexOfMono.t k n ≫ C.hom =
        SSet.relativeCellComplexOfMono.l k n ≫ SSet.relativeCellComplexOfMono.b k n ≫ P.hom
      rw [← hr, ← Category.assoc, SSet.relativeCellComplexOfMono.w k n, Category.assoc])
    let i : B ⟶ P := Over.homMk (SSet.relativeCellComplexOfMono.b k n) rfl
    let j : C ⟶ P := Over.homMk (SSet.relativeCellComplexOfMono.r k n) hr
    have hp : IsPushout f g i j := by
      apply IsPushout.of_map_of_faithful (Over.forget Z)
      exact (SSet.relativeCellComplexOfMono.isPushout k n).flip
    let : Mono f.left := inferInstanceAs (Mono (SSet.relativeCellComplexOfMono.l k n))
    let : Mono f := Over.mono_of_mono_left f
    have hA : comparisonEquivalence q comm A :=
      comparisonEquivalence_coproduct q comm A.hom (fun _ ↦ boundaryTest _)
    have hB : comparisonEquivalence q comm B :=
      comparisonEquivalence_coproduct q comm B.hom (fun _ ↦ h n _)
    exact categoricalEquivalences_simplicialPullbackComparison_of_isPushout q comm hp hA hB (ih T)

/-- A comparison of simplicial pullbacks over every test object is a categorical
equivalence if and only if it is one over every standard simplex over the base. -/
theorem categoricalEquivalences_simplicialPullbackComparison_iff_simplex_tests :
    (∀ T : Over Z, categoricalEquivalences ((simplicialPullbackComparisonNatTrans q comm).app T)) ↔
    (∀ (n : ℕ) (b : (Δ[n] : SSet.{u}) ⟶ Z),
      categoricalEquivalences ((simplicialPullbackComparisonNatTrans q comm).app (Over.mk b))) := by
  constructor
  · intro h n b
    exact h (Over.mk b)
  · intro h T
    let S := SSet.relativeCellComplex T.left
    let D := S.F.toOver Z (fun n ↦ S.incl.app n ≫ T.hom)
      (by intro n m f; simp [← Category.assoc, S.incl.naturality])
    let c : Cocone D :=
      { pt := T
        ι :=
          { app n := Over.homMk (S.incl.app n) rfl
            naturality n m f := Over.OverMorphism.ext (S.incl.naturality f) } }
    have hc : IsColimit c := isColimitOfReflects (Over.forget Z) S.isColimit
    apply categoricalEquivalences_simplicialPullbackComparison_of_isColimit_sequence q comm (D := D) (c := c) hc
    intro n
    change comparisonEquivalence q comm (skeletonOver T n)
    exact comparisonEquivalence_skeleton q comm h n T

end LeanFormalizations.Quasicategories
