module

public import LeanFormalizations.CompleteSegalSpaces.HorizontalColumnCounit
public import LeanFormalizations.CompleteSegalSpaces.HorizontalRestrictionTranspose
public import Mathlib.AlgebraicTopology.SimplicialSet.Degenerate

import LeanFormalizations.Quasicategories.CategoricalAnodynePushouts
import LeanFormalizations.Quasicategories.PrefixPointJoinHornIntersection
import LeanFormalizations.Quasicategories.SubcomplexRangePushout

/-!
# Relative latching domains of simplicial spaces

In each degree start with the image of the given map, then attach the
degeneracy images in order. At the step for degeneracy i the overlap
pulls back to exactly the first i steps in the preceding degree.

This gives the concrete source condition for the Reedy lifting argument
of Riehl–Verity, *Elements of ∞-Category Theory*, C.5.4–6. For E.2.2
we use the vertical index and take horizontal simplicial sets as values.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped Simplicial

universe u

namespace LeanFormalizations.CompleteSegalSpaces

variable {A B : SimplicialObject SSet.{u}} (f : A ⟶ B)

/-- The image of the source together with the first `k` degeneracy
images in degree `n`. There are no degeneracies into degree zero. -/
def relativeLatchingStage : (n k : ℕ) → (B.obj (op ⦋n⦌)).Subcomplex
  | 0, _ => SSet.Subcomplex.range (f.app (op ⦋0⦌))
  | n + 1, k => SSet.Subcomplex.range (f.app (op ⦋n + 1⦌)) ⊔
      ⨆ (j : Fin (n + 1)) (_ : j.val < k), SSet.Subcomplex.range (B.σ j)

/-- The concrete relative latching domain includes every degeneracy image. -/
abbrev relativeLatchingDomain (n : ℕ) := relativeLatchingStage f n n

@[simp]
theorem relativeLatchingStage_zero (n : ℕ) :
    relativeLatchingStage f n 0 = SSet.Subcomplex.range (f.app (op ⦋n⦌)) := by
  cases n <;> simp [relativeLatchingStage]

/-- Each slice of the full domain comprises exactly the source image
and all degenerate simplices in the outer index, in every degree. -/
theorem relativeLatchingDomain_obj (n : ℕ) (d : SimplexCategoryᵒᵖ) :
    (relativeLatchingDomain f n).obj d =
      Set.range ((f.app (op ⦋n⦌)).app d) ∪ (horizontalColumn B d).degenerate n := by
  cases n with
  | zero =>
    rw [SSet.degenerate_zero, Set.union_empty]
    rfl
  | succ n =>
    rw [SSet.degenerate_eq_iUnion_range_σ]
    have hi (i : Fin (n + 1)) : i.val ≤ n := Nat.le_of_lt_succ i.isLt
    ext x
    simp [relativeLatchingDomain, relativeLatchingStage, Subfunctor.iSup_obj,
      Subfunctor.range_obj, hi]

/-- One step attaches exactly the range of the next degeneracy. -/
theorem relativeLatchingStage_succ {n : ℕ} (i : Fin (n + 1)) :
    relativeLatchingStage f (n + 1) (i.val + 1) =
      relativeLatchingStage f (n + 1) i.val ⊔ SSet.Subcomplex.range (B.σ i) := by
  simp only [relativeLatchingStage]
  refine le_antisymm (sup_le (le_sup_of_le_left le_sup_left) (iSup_le fun j ↦
    iSup_le fun hj ↦ ?_)) (sup_le (sup_le le_sup_left (iSup_le fun j ↦
      iSup_le fun hj ↦ ?_)) ?_)
  · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h | h
    · exact le_sup_of_le_left (le_sup_of_le_right (le_iSup₂_of_le j h le_rfl))
    · rw [Fin.ext h]
      exact le_sup_right
  · exact le_sup_of_le_right (le_iSup₂_of_le j (Nat.lt_succ_of_lt hj) le_rfl)
  · exact le_sup_of_le_right (le_iSup₂_of_le i (Nat.lt_succ_self _) le_rfl)

private theorem preimage_range_of_split {X Y U V : SSet.{u}}
    {a : X ⟶ U} {b : Y ⟶ V} {s : U ⟶ V} {d : V ⟶ U} {t : X ⟶ Y} {e : Y ⟶ X}
    (hs : s ≫ d = 𝟙 U) (ht : a ≫ s = t ≫ b) (he : b ≫ d = e ≫ a) :
    (SSet.Subcomplex.range b).preimage s = SSet.Subcomplex.range a := by
  ext m x
  change (∃ y, b.app m y = s.app m x) ↔ ∃ z, a.app m z = x
  constructor
  · rintro ⟨y, hy⟩
    refine ⟨e.app m y, ?_⟩
    rw [← NatTrans.comp_app_apply, ← he, NatTrans.comp_app_apply, hy,
      ← NatTrans.comp_app_apply, hs]
    rfl
  · rintro ⟨z, rfl⟩
    exact ⟨t.app m z, congrArg (fun g ↦ g.app m z) ht.symm⟩

private theorem preimage_range_σ {n : ℕ} {j r : Fin (n + 1)} (h : j ≤ r) :
    (SSet.Subcomplex.range (B.σ j.castSucc)).preimage (B.σ r.succ) =
      SSet.Subcomplex.range (B.σ j) :=
  preimage_range_of_split B.δ_comp_σ_succ (B.σ_comp_σ h).symm
    (B.δ_comp_σ_of_gt (show j.castSucc < r.succ from Nat.lt_succ_of_le h))

/-- Pulling back along the next or any later degeneracy recovers the
same stage one degree lower. No monicity assumption on `f` is needed. -/
theorem relativeLatchingStage_preimage_σ {n k : ℕ} (i : Fin (n + 1)) (hk : k ≤ i.val) :
    (relativeLatchingStage f (n + 1) k).preimage (B.σ i) =
      relativeLatchingStage f n k := by
  induction k with
  | zero =>
    rw [relativeLatchingStage_zero, relativeLatchingStage_zero]
    exact preimage_range_of_split B.δ_comp_σ_succ
      (SimplicialObject.σ_naturality f i).symm (SimplicialObject.δ_naturality f i.succ).symm
  | succ k ih =>
    have h := ih (by omega)
    cases n with
    | zero => omega
    | succ n =>
      cases i using Fin.cases with
      | zero => simp at hk
      | succ r =>
        let j : Fin (n + 1) := ⟨k, by omega⟩
        have hj : j ≤ r := Nat.le_of_succ_le_succ hk
        change (relativeLatchingStage f (n + 2) (j.castSucc.val + 1)).preimage _ =
          relativeLatchingStage f (n + 1) (j.val + 1)
        rw [relativeLatchingStage_succ, relativeLatchingStage_succ, SSet.Subcomplex.preimage_max,
          preimage_range_σ hj]
        exact congrArg (· ⊔ SSet.Subcomplex.range (B.σ j)) h

namespace relativeLatchingStage

variable {n : ℕ} (i : Fin (n + 1))

/-- The next degeneracy restricted to the preceding stage. -/
def restrictσ : (relativeLatchingStage f n i.val : SSet) ⟶
    (relativeLatchingStage f (n + 1) i.val : SSet) :=
  SSet.Subcomplex.lift ((relativeLatchingStage f n i.val).ι ≫ B.σ i) (by
    rw [← SSet.Subcomplex.image_eq_range, SSet.Subcomplex.image_le_iff,
      relativeLatchingStage_preimage_σ f i le_rfl])

@[reassoc (attr := simp)]
theorem restrictσ_ι :
    restrictσ f i ≫ (relativeLatchingStage f (n + 1) i.val).ι =
      (relativeLatchingStage f n i.val).ι ≫ B.σ i := rfl

/-- Inclusion of a stage into the next one. -/
def step : (relativeLatchingStage f (n + 1) i.val : SSet) ⟶
    (relativeLatchingStage f (n + 1) (i.val + 1) : SSet) :=
  SSet.Subcomplex.homOfLE (by rw [relativeLatchingStage_succ]; exact le_sup_left)

@[reassoc (attr := simp)]
theorem step_ι :
    step f i ≫ (relativeLatchingStage f (n + 1) (i.val + 1)).ι =
      (relativeLatchingStage f (n + 1) i.val).ι := rfl

/-- The degeneracy with codomain restricted to the new stage. -/
def attach : B.obj (op ⦋n⦌) ⟶ (relativeLatchingStage f (n + 1) (i.val + 1) : SSet) :=
  SSet.Subcomplex.lift (B.σ i) (by rw [relativeLatchingStage_succ]; exact le_sup_right)

@[reassoc (attr := simp)]
theorem attach_ι :
    attach f i ≫ (relativeLatchingStage f (n + 1) (i.val + 1)).ι = B.σ i := rfl

/-- Each degeneracy is attached along the same stage in the preceding degree. -/
theorem isPushout :
    IsPushout (restrictσ f i) (relativeLatchingStage f n i.val).ι (step f i) (attach f i) := by
  let p := (relativeLatchingStage f (n + 1) i.val).ι
  have w : CommSq (restrictσ f i) (relativeLatchingStage f n i.val).ι p (B.σ i) :=
    ⟨restrictσ_ι f i⟩
  let : Mono (B.σ i) := mono_of_mono_fac (B.δ_comp_σ_succ (i := i))
  have : Mono (restrictσ f i ≫ p) := by rw [w.w]; infer_instance
  have hp : SSet.Subcomplex.range p = relativeLatchingStage f (n + 1) i.val :=
    Subfunctor.range_ι _
  have hsup : SSet.Subcomplex.range p ⊔ SSet.Subcomplex.range (B.σ i) =
      relativeLatchingStage f (n + 1) (i.val + 1) := by
    rw [hp, relativeLatchingStage_succ]
  apply SSet.Subcomplex.isPushout_of_range_sup_inf w hsup
  rw [w.w, hp, ← LeanFormalizations.Quasicategories.image_preimage_eq_inf_range,
    relativeLatchingStage_preimage_σ f i le_rfl, SSet.Subcomplex.image_eq_range]

end relativeLatchingStage

/-- If every component is categorical anodyne, so is the inclusion of
each intermediate stage into its ambient simplicial set. -/
theorem categoricalAnodyneExtensions_relativeLatchingStage
    (hf : ∀ n : ℕ, SSet.categoricalAnodyneExtensions (f.app (op ⦋n⦌)))
    (n k : ℕ) (hk : k ≤ n) :
    SSet.categoricalAnodyneExtensions (relativeLatchingStage f n k).ι := by
  have hzero (d : ℕ) :
      SSet.categoricalAnodyneExtensions (relativeLatchingStage f d 0).ι := by
    rw [relativeLatchingStage_zero]
    let : Mono (f.app (op ⦋d⦌)) := (hf d).1
    refine ⟨inferInstance, SSet.categoricalEquivalences.of_precomp
      (SSet.Subcomplex.toRange (f.app (op ⦋d⦌))) _ (SSet.categoricalEquivalences.of_isIso _) ?_⟩
    exact (hf d).2
  induction n generalizing k with
  | zero =>
    obtain rfl : k = 0 := by omega
    exact hzero _
  | succ n ih =>
    induction k with
    | zero => exact hzero _
    | succ k step =>
      let i : Fin (n + 1) := ⟨k, hk⟩
      have h := SSet.categoricalAnodyneExtensions_of_isPushout
        (relativeLatchingStage.isPushout f i).flip (ih k (by omega))
      refine ⟨inferInstance, SSet.categoricalEquivalences.of_precomp _ _ h.2 ?_⟩
      exact (step (by omega)).2

/-- The concrete relative latching map of an objectwise categorical
anodyne extension is categorical anodyne. -/
theorem categoricalAnodyneExtensions_relativeLatchingDomain
    (hf : ∀ n : ℕ, SSet.categoricalAnodyneExtensions (f.app (op ⦋n⦌))) (n : ℕ) :
    SSet.categoricalAnodyneExtensions (relativeLatchingDomain f n).ι :=
  categoricalAnodyneExtensions_relativeLatchingStage f hf n n le_rfl

/-- Transposing a map categorical anodyne on every horizontal column
gives categorical anodyne relative latching inclusions in the vertical index. -/
theorem categoricalAnodyneExtensions_relativeLatchingDomain_transpose
    (hf : ∀ n : ℕ, SSet.categoricalAnodyneExtensions ((horizontalColumnFunctor n).map f))
    (n : ℕ) :
    SSet.categoricalAnodyneExtensions
      (relativeLatchingDomain (horizontalColumnFunctors.flip.map f) n).ι :=
  categoricalAnodyneExtensions_relativeLatchingDomain _ hf n

/-- The vertical relative latching condition for the actual counit of
vertical discreteness and row zero at a Reedy fibrant simplicial space. -/
theorem categoricalAnodyneExtensions_relativeLatchingDomain_verticallyDiscreteCounit
    {X : BisimplicialSet.{u}} (hX : IsReedyFibrant X) (n : ℕ) :
    SSet.categoricalAnodyneExtensions
      (relativeLatchingDomain
        (horizontalColumnFunctors.flip.map (verticallyDiscreteAdjRowZero.counit.app X)) n).ι :=
  categoricalAnodyneExtensions_relativeLatchingDomain_transpose _
    (categoricalAnodyneExtensions_horizontalColumn_verticallyDiscreteCounit hX) n

-- The two degeneracies of the identity edge of the interval appear at
-- different stages relative to the endpoints. The second one is new
-- because the identity edge misses the overlap in degree one.
example :
    let Y := verticallyDiscrete.obj (Δ[1] : SSet.{0})
    let f := verticallyDiscrete.map (SSet.boundary.{0} 1).ι
    let d := op ⦋0⦌
    let e := SSet.stdSimplex.objEquiv.{0}.symm (𝟙 ⦋1⦌)
    let a := (Y.σ (0 : Fin 2)).app d e
    let b := (Y.σ (1 : Fin 2)).app d e
    a ∈ (relativeLatchingStage f 2 1).obj d ∧ b ∉ (relativeLatchingStage f 2 1).obj d ∧
      a ≠ b ∧ b ∈ (relativeLatchingDomain f 2).obj d := by
  intro Y f d e a b
  have h₀ : relativeLatchingStage f 1 1 =
      SSet.Subcomplex.range (f.app (op ⦋1⦌)) ⊔ SSet.Subcomplex.range (Y.σ (0 : Fin 1)) := by
    simpa only [Fin.val_zero, relativeLatchingStage_zero] using
      relativeLatchingStage_succ f (0 : Fin 1)
  have he : e ∉ (relativeLatchingStage f 1 1).obj d := by
    rw [h₀]
    rintro (⟨x, hx⟩ | ⟨x, hx⟩)
    · have h : x.val = e := hx
      have hm : e ∈ (SSet.boundary 1).obj (op ⦋1⦌) := h ▸ x.property
      exact SSet.stdSimplex.notMem_boundary 1 hm
    · have h : (Δ[1] : SSet.{0}).σ 0 x = e := hx
      have hm : e ∈ (Δ[1] : SSet.{0}).degenerate 1 := by
        rw [← h]
        exact SSet.σ_mem_degenerate _ _ _
      exact SSet.stdSimplex.objEquiv_symm_id_mem_nonDegenerate 1 hm
  have ha : a ∈ (relativeLatchingStage f 2 1).obj d := by
    rw [show relativeLatchingStage f 2 1 = _ from relativeLatchingStage_succ f (0 : Fin 2)]
    exact Or.inr ⟨e, rfl⟩
  have hb : b ∉ (relativeLatchingStage f 2 1).obj d := by
    change e ∉ ((relativeLatchingStage f 2 1).preimage (Y.σ (1 : Fin 2))).obj d
    rw [relativeLatchingStage_preimage_σ f (1 : Fin 2) (k := 1) le_rfl]
    exact he
  refine ⟨ha, hb, fun h ↦ hb (h ▸ ha), ?_⟩
  rw [show relativeLatchingDomain f 2 = _ from relativeLatchingStage_succ f (1 : Fin 2)]
  exact Or.inr ⟨e, rfl⟩

end LeanFormalizations.CompleteSegalSpaces
