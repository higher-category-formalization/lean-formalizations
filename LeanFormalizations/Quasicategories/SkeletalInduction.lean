module

public import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
import Mathlib.AlgebraicTopology.SimplicialSet.Monomorphisms

/-!
# Skeletal induction for a collection of simplicial sets

[HTT Lemma 2.2.3.5, p. 81](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec2-equivalence.tex#L502-L533).
Mathlib numbers its skeleta by a strict upper bound on cell dimension: stage
zero is empty, and the passage from `n` to `n + 1` attaches the `n`-simplices.
The boundary of `Δ[n]` is already its own stage `n`. This permits simultaneous
induction on the skeleta of *all* simplicial sets, including the boundaries.
The boundary-stage argument follows the same-repository `KanSimplexCriterion`.
This is the simplex-category case of the induction in Cisinski, Corollary 1.3.10.
-/

public section

open CategoryTheory Limits SSet
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

private abbrev emptySubcomplexInclusion (X : SSet.{u}) : ((⊥ : X.Subcomplex) : SSet.{u}) ⟶ X :=
  Subcomplex.ι ⊥

open SSet.relativeCellComplexOfMono in
/-- HTT Lemma 2.2.3.5. A collection containing the standard simplices and closed under
isomorphisms, small coproducts, pushouts along monos and sequential colimits of monos
contains all simplicial sets. The pushout's other leg is unrestricted. -/
theorem skeletalInduction (P : SSet.{u} → Prop)
    (iso : ∀ {X Y}, (X ≅ Y) → P X → P Y)
    (coproduct : ∀ {I : Type u} (X : I → SSet.{u}), (∀ i, P (X i)) → P (∐ X))
    (simplex : ∀ n : ℕ, P Δ[n])
    (pushout : ∀ {A B C D : SSet.{u}} {f : A ⟶ B} {g : A ⟶ C} {i : B ⟶ D} {j : C ⟶ D},
      IsPushout f g i j → Mono g → P A → P B → P C → P D)
    (sequence : ∀ F : ℕ ⥤ SSet.{u}, (∀ n, Mono (F.map (homOfLE (Nat.le_succ n)))) →
      (∀ n, P (F.obj n)) → P (colimit F)) (X : SSet.{u}) : P X := by
  -- The empty family, rather than the standard zero-simplex, supplies stage zero.
  let E : PEmpty.{u + 1} → SSet.{u} := fun e ↦ e.elim
  have hE : IsInitial (∐ E) := IsInitial.ofUniqueHom (fun _ ↦ Sigma.desc (fun e ↦ e.elim)) (by
    intro Y f
    apply Sigma.hom_ext
    intro e
    exact e.elim)
  have initial {Y : SSet.{u}} (hY : IsInitial Y) : P Y :=
    iso (hE.uniqueUpToIso hY) (coproduct E fun e ↦ e.elim)
  have stages (n : ℕ) (Y : SSet.{u}) : P (skeletonOfMono (emptySubcomplexInclusion Y) n) := by
    induction n generalizing Y with
    | zero => exact initial (Subcomplex.isInitialBot.ofIso (SSet.relativeCellComplex Y).isoBot.symm)
    | succ n ih =>
      let k := emptySubcomplexInclusion Y
      let D := (∂Δ[n] : SSet.{u})
      have ht : skeletonOfMono (emptySubcomplexInclusion D) n = ⊤ := by
        apply (Subcomplex.eq_top_iff_of_hasDimensionLT _ n).2
        intro d hd a _
        rw [skeletonOfMono_obj_eq_top _ hd]
        exact Set.mem_univ a
      have hD : P D := iso (Subcomplex.eqToIso ht ≪≫ Subcomplex.topIso D) (ih D)
      exact pushout (SSet.relativeCellComplexOfMono.isPushout k n) (inferInstanceAs (Mono (l k n)))
        (coproduct (fun _ : Cell k n ↦ D) fun _ ↦ hD) (ih Y)
        (coproduct (fun _ : Cell k n ↦ Δ[n]) fun _ ↦ simplex n)
  let S := SSet.relativeCellComplex X
  exact iso ((colimit.isColimit S.F).coconePointUniqueUpToIso S.isColimit)
    (sequence S.F (fun n ↦ inferInstanceAs (Mono (r (emptySubcomplexInclusion X) n)))
      (fun n ↦ stages n X))

end LeanFormalizations.Quasicategories
