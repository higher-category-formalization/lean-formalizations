module

public import Mathlib.AlgebraicTopology.SimplicialSet.ProdStdSimplex
public import Mathlib.Order.Preorder.Chain
public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono

/-!
# Standard simplex product covered by nerves of maximal grid chains

Cisinski, *Higher Categories and Homotopical Algebra*, Lemma 3.2.2.
Mathlib's top-dimensional nondegenerate simplex criterion supplies the
covering argument. We identify each cover member with the range of the
actual nerve of the inclusion of its chain, not merely an unnamed
simplex-shaped subcomplex.
-/

@[expose] public section

open CategoryTheory MonoidalCategory
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

open SSet Opposite

/-- The original indexing family: totally ordered subsets of the grid
with exactly m+n+1 elements. -/
abbrev GridMaximalChain (m n : ℕ) :=
  {P : Set (Fin (m + 1) × Fin (n + 1)) //
    IsChain (· ≤ ·) P ∧ Nat.card (↥P) = m + n + 1}

/-- The actual inclusion of the chain in the grid, universe lifted to the
universe of the simplicial sets. -/
def gridChainInclusion {m n : ℕ} (P : GridMaximalChain m n) :
    ULift.{u} (↥P.1) →o ULift.{u} (Fin (m + 1) × Fin (n + 1)) where
  toFun x := ULift.up x.down.val
  monotone' _ _ h := h

private theorem gridChainInclusion_injective {m n : ℕ} (P : GridMaximalChain m n) :
    Function.Injective (gridChainInclusion.{u} P) := by
  intro a b h
  apply ULift.ext
  apply Subtype.ext
  exact congrArg ULift.down h

/-- The actual nerve of the inclusion of the chain, with codomain changed
by Mathlib's canonical grid nerve isomorphism. -/
def gridChainNerveMap {m n : ℕ} (P : GridMaximalChain m n) :
    nerve (ULift.{u} (↥P.1)) ⟶ (Δ[m] ⊗ Δ[n] : SSet.{u}) :=
  nerveMap (gridChainInclusion.{u} P).monotone.functor ≫
    (prodStdSimplex.isoNerve m n).inv

/-- The chain nerves really occur as subobjects of the product. -/
theorem mono_gridChainNerveMap {m n : ℕ} (P : GridMaximalChain m n) :
    Mono (gridChainNerveMap.{u} P) := by
  let F := (gridChainInclusion.{u} P).monotone.functor
  let : ∀ d, Mono ((nerveMap F).app d) := by
    rintro ⟨⟨k⟩⟩
    apply (CategoryTheory.mono_iff_injective _).2
    intro s t h
    change s ⋙ F = t ⋙ F at h
    refine CategoryTheory.Functor.ext (fun j ↦ gridChainInclusion_injective P
      (CategoryTheory.Functor.congr_obj h j)) ?_
    intro a b f
    exact Subsingleton.elim _ _
  let : Mono (nerveMap F) := NatTrans.mono_of_mono_app _
  change Mono (nerveMap F ≫ (prodStdSimplex.isoNerve m n).inv)
  infer_instance

/-- On every simplex and every vertex of it, the grid description of the
map is exactly the original inclusion of that vertex of the chain. -/
theorem gridChainNerveMap_objEquiv_apply {m n d : ℕ} (P : GridMaximalChain m n)
    (s : (nerve (ULift.{u} (↥P.1))) _⦋d⦌) (k : Fin (d + 1)) :
    prodStdSimplex.objEquiv ((gridChainNerveMap P).app _ s) k = (s.obj k).down.val := by
  let e := prodStdSimplex.isoNerve.{u} m n
  let F := (gridChainInclusion.{u} P).monotone.functor
  have h : e.hom.app _ ((gridChainNerveMap P).app _ s) = (nerveMap F).app _ s := by
    change e.hom.app _ (e.inv.app _ ((nerveMap F).app _ s)) = (nerveMap F).app _ s
    exact ConcreteCategory.congr_hom (e.inv_hom_id_app _) ((nerveMap F).app _ s)
  have h' := congrArg (fun (z : (nerve (ULift.{u}
    (Fin (m + 1) × Fin (n + 1)))) _⦋d⦌) ↦ ULift.down (z.obj k)) h
  change ULift.down (((prodStdSimplex.isoNerve m n).hom.app _
    ((gridChainNerveMap P).app _ s)).obj k) = (s.obj k).down.val at h'
  rw [prodStdSimplex.isoNerve_hom_app_obj] at h'
  exact h'

/-- Cisinski 3.2.2: the union of the actual nerves of the grid chains
of cardinality m+n+1 is the whole product. The two zero-index cases
are included. -/
theorem iSup_range_gridChainNerveMap_eq_top (m n : ℕ) :
    (⨆ P : GridMaximalChain m n, Subcomplex.range (gridChainNerveMap.{u} P)) = ⊤ := by
  apply (prodStdSimplex.subcomplex_eq_top_iff _ rfl).2
  intro z hz
  let f := prodStdSimplex.objEquiv z
  have hf : Function.Injective f := (prodStdSimplex.nonDegenerate_iff_injective_objEquiv z).1 hz
  have hc : Nat.card ↥(Set.range f) = m + n + 1 := by
    rw [Nat.card_range_of_injective hf, Nat.card_fin]
  let P : GridMaximalChain m n := ⟨Set.range f, f.monotone.isChain_range, hc⟩
  let w : Fin (m + n + 1) → ULift.{u} (↥P.1) :=
    fun k ↦ ULift.up ⟨f k, ⟨k, rfl⟩⟩
  have hw : Monotone w := fun _ _ h ↦ f.monotone h
  let s : (nerve (ULift.{u} (↥P.1))) _⦋m + n⦌ := hw.functor
  have hs : (gridChainNerveMap P).app _ s = z := by
    apply prodStdSimplex.objEquiv.injective
    apply DFunLike.ext
    intro k
    rw [gridChainNerveMap_objEquiv_apply]
    rfl
  exact (le_iSup (fun Q : GridMaximalChain m n ↦ Subcomplex.range
    (gridChainNerveMap.{u} Q)) P) _ ⟨s, hs⟩

end LeanFormalizations.Quasicategories
