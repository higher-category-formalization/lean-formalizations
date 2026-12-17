module

public import LeanFormalizations.Quasicategories.KanReplacement
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import LeanFormalizations.Quasicategories.KanCoproductGluing
import LeanFormalizations.Quasicategories.KanSequentialGluing
import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms
import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton

/-!
# Simplex tests in the Kan homotopy category

A comparison of colimit-preserving endofunctors of simplicial sets that
send boundary inclusions to monomorphisms can be tested on the standard
simplices. We attach all cells of one degree simultaneously and then take
the sequential colimit of the skeleta.

This gives a skeletal version of the [reduction to simplices in HTT,
Proposition 2.2.2.7](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec2-equivalence.tex#L303-L326)
in the localization at anodyne extensions. The comparison with geometric
weak homotopy equivalences is separate.
-/

public section

open CategoryTheory Limits MorphismProperty SSet
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

private theorem mono_map_sigmaMap (F : SSet.{u} ⥤ SSet.{u}) [PreservesColimits F]
    {I : Type u} {A B : I → SSet.{u}} (f : ∀ i, A i ⟶ B i) (h : ∀ i, Mono (F.map (f i))) :
    Mono (F.map (Limits.Sigma.map f)) := by
  let α : Discrete.functor A ⟶ Discrete.functor B := Discrete.natTrans fun i ↦ f i.as
  refine IsStableUnderColimitsOfShape.condition (W := monomorphisms SSet.{u}) _ _ _ _
    (isColimitOfPreserves F (coproductIsCoproduct A))
    (isColimitOfPreserves F (coproductIsCoproduct B)) (Functor.whiskerRight α F)
    (fun i ↦ h i.as) (F.map (Limits.Sigma.map f)) ?_
  intro i
  change F.map (Sigma.ι A i.as) ≫ F.map (Limits.Sigma.map f) =
    F.map (f i.as) ≫ F.map (Sigma.ι B i.as)
  rw [← Functor.map_comp, ← Functor.map_comp, Sigma.ι_map]

variable {F G : SSet.{u} ⥤ SSet.{u}} [PreservesColimits F] [PreservesColimits G]
  (η : F ⟶ G)

private theorem kanTest_coproduct {I : Type u} (A : I → SSet.{u})
    (h : ∀ i, IsIso (toKanHomotopyCategory.map (η.app (A i)))) :
    IsIso (toKanHomotopyCategory.map (η.app (∐ A))) :=
  isIso_toKanHomotopyCategory_map_of_isColimit_discrete
    (isColimitOfPreserves F (coproductIsCoproduct A))
    (isColimitOfPreserves G (coproductIsCoproduct A))
    (Functor.whiskerLeft (Discrete.functor A) η) (η.app (∐ A))
    (fun i ↦ η.naturality (Sigma.ι A i.as)) (fun i ↦ h i.as)

private abbrev emptyInclusion (X : SSet.{u}) : ((⊥ : X.Subcomplex) : SSet.{u}) ⟶ X :=
  Subcomplex.ι ⊥

open SSet.relativeCellComplexOfMono in
private theorem kanTest_skeleton
    (hF : ∀ n, Mono (F.map (boundary n).ι)) (hG : ∀ n, Mono (G.map (boundary n).ι))
    (h : ∀ n : ℕ, IsIso (toKanHomotopyCategory.map (η.app Δ[n])))
    (n : ℕ) (X : SSet.{u}) :
    IsIso (toKanHomotopyCategory.map (η.app (skeletonOfMono (emptyInclusion X) n))) := by
  induction n generalizing X with
  | zero =>
    have e := Subcomplex.isInitialBot.ofIso (SSet.relativeCellComplex X).isoBot.symm
    let : IsIso (η.app (skeletonOfMono (emptyInclusion X) 0)) :=
      isIso_of_isInitial (e.isInitialObj F) (e.isInitialObj G) _
    infer_instance
  | succ n ih =>
    -- The n-boundary is already its skeleton in degrees strictly below n.
    let D := (∂Δ[n] : SSet.{u})
    have ht : skeletonOfMono (emptyInclusion D) n = ⊤ := by
      apply (Subcomplex.eq_top_iff_of_hasDimensionLT _ n).2
      intro d hd a _
      rw [skeletonOfMono_obj_eq_top _ hd]
      exact Set.mem_univ a
    let e := Subcomplex.eqToIso ht ≪≫ Subcomplex.topIso D
    have hd : IsIso (toKanHomotopyCategory.map (η.app D)) := by
      rw [← isIso_comp_left_iff (toKanHomotopyCategory.map (F.map e.hom)),
        ← Functor.map_comp, η.naturality, Functor.map_comp, isIso_comp_right_iff]
      exact ih D
    -- In the two pushouts we only need monicity on the coproduct
    -- of the boundary inclusions, the first arm of the flipped square.
    let k := emptyInclusion X
    let : Mono (F.map (l k n)) :=
      mono_map_sigmaMap F (fun _ : Cell k n ↦ (boundary n).ι) (fun _ ↦ hF n)
    let : Mono (G.map (l k n)) :=
      mono_map_sigmaMap G (fun _ : Cell k n ↦ (boundary n).ι) (fun _ ↦ hG n)
    have hp := (SSet.relativeCellComplexOfMono.isPushout k n).flip
    exact isIso_toKanHomotopyCategory_map_of_isPushout (F.map_isPushout hp) (G.map_isPushout hp)
      (η.app _) (η.app _) (η.app _) (η.app _)
      (η.naturality _) (η.naturality _) (η.naturality _) (η.naturality _)
      (kanTest_coproduct η (fun _ : Cell k n ↦ D) (fun _ ↦ hd))
      (kanTest_coproduct η (fun _ : Cell k n ↦ Δ[n]) (fun _ ↦ h n)) (ih X)

/-- For colimit-preserving endofunctors of simplicial sets sending every boundary
inclusion to a monomorphism, Kan replacement inverts a natural transformation
on every simplicial set exactly when it inverts it on each standard simplex. -/
theorem isIso_toKanHomotopyCategory_map_iff_simplex_tests
    (hF : ∀ n, Mono (F.map (boundary n).ι)) (hG : ∀ n, Mono (G.map (boundary n).ι)) :
    (∀ X, IsIso (toKanHomotopyCategory.map (η.app X))) ↔
      ∀ n : ℕ, IsIso (toKanHomotopyCategory.map (η.app Δ[n])) := by
  constructor
  · exact fun h n ↦ h Δ[n]
  · intro h X
    let := preservesSmallestColimits_of_preservesColimits F
    let := preservesSmallestColimits_of_preservesColimits G
    let S := SSet.relativeCellComplex X
    exact isIso_toKanHomotopyCategory_map_of_isColimit_sequence
      (isColimitOfPreserves F S.isColimit) (isColimitOfPreserves G S.isColimit)
      (Functor.whiskerLeft S.F η) (η.app X) (fun n ↦ η.naturality (S.incl.app n))
      (fun n ↦ kanTest_skeleton η hF hG h n X)

end LeanFormalizations.Quasicategories
