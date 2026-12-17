module

public import LeanFormalizations.Quasicategories.SubdivisionLastVertex
public import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence
public import Mathlib.Order.Preorder.Finite

/-!
# The two last-vertex maps on nested chains

For a poset, subdivision of its nerve is modeled by the nerve of its nonempty
finite chains. A chain of chains gives two chains in the original poset:
the image under the maximum map, and the largest member of the outer chain.
The inclusion of the first chain in the second gives a natural simplicial
homotopy. This is the finite-chain comparison in the proof of
[Kerodon, Proposition 3.3.5.8](https://kerodon.net/tag/00Z8).
-/

public section

open CategoryTheory MonoidalCategory Opposite PartialOrder SSet
open scoped Simplicial

universe u v

namespace LeanFormalizations.Quasicategories

noncomputable section

variable {P Q : Type u} [PartialOrder P] [PartialOrder Q]

private theorem exists_greatest_member (s : NonemptyFiniteChains P) :
    ∃ p ∈ s.finset, ∀ q ∈ s.finset, q ≤ p := by
  obtain ⟨p, hp⟩ := s.finset.exists_maximal s.nonempty
  refine ⟨p, hp.1, fun q hq ↦ ?_⟩
  exact (s.comparable ⟨q, hq⟩ ⟨p, hp.1⟩).elim id (fun h ↦ hp.2 hq h)

/-- The greatest member of a finite nonempty chain, monotone under inclusion. -/
def finiteChainMaximum : NonemptyFiniteChains P →o P where
  toFun s := (exists_greatest_member s).choose
  monotone' s t h :=
    (exists_greatest_member t).choose_spec.2 _ (h (exists_greatest_member s).choose_spec.1)

/-- The maximum belongs to the chain. -/
theorem finiteChainMaximum_mem (s : NonemptyFiniteChains P) :
    finiteChainMaximum s ∈ s.finset :=
  (exists_greatest_member s).choose_spec.1

/-- Every member is below the maximum. -/
theorem le_finiteChainMaximum (s : NonemptyFiniteChains P) {p : P} (hp : p ∈ s.finset) :
    p ≤ finiteChainMaximum s :=
  (exists_greatest_member s).choose_spec.2 p hp

/-- Direct image commutes with the maximum, also for maps which identify vertices. -/
theorem finiteChainMaximum_map {R : Type v} [PartialOrder R] (f : P →o R) (s : NonemptyFiniteChains P) :
    finiteChainMaximum (s.map f) = f (finiteChainMaximum s) := by
  apply le_antisymm
  · obtain ⟨p, hp, he⟩ :=
      (s.mem_map_iff f _).mp (finiteChainMaximum_mem (s.map f))
    rw [← he]
    exact f.monotone (le_finiteChainMaximum s hp)
  · apply le_finiteChainMaximum
    exact (s.mem_map_iff f _).mpr ⟨_, finiteChainMaximum_mem s, rfl⟩

/-- On the ordinal model for a simplex this is the existing subdivision maximum. -/
theorem finiteChainMaximum_eq_subdivisionMaximum (n : ℕ) :
    (finiteChainMaximum : NonemptyFiniteChains (ULift.{u} (Fin (n + 1))) →o _) =
      subdivisionMaximum n := by
  apply OrderHom.ext
  funext s
  change finiteChainMaximum s = s.finset.max' s.nonempty
  exact le_antisymm (Finset.le_max' _ _ (finiteChainMaximum_mem s))
    (le_finiteChainMaximum s (Finset.max'_mem _ _))

/-- Every maximum in the image belongs to the largest chain of the flag. -/
theorem map_finiteChainMaximum_le (F : NonemptyFiniteChains (NonemptyFiniteChains P)) :
    F.map finiteChainMaximum ≤ finiteChainMaximum F := by
  intro q hq
  obtain ⟨s, hs, rfl⟩ := (F.mem_map_iff finiteChainMaximum q).mp hq
  exact le_finiteChainMaximum F hs (finiteChainMaximum_mem s)

private abbrev Flags (P : Type u) [PartialOrder P] :=
  NonemptyFiniteChains (NonemptyFiniteChains P)

private def chainCylinder (F : Flags P) (t : Fin 2) : NonemptyFiniteChains P :=
  if t = 0 then F.map finiteChainMaximum else finiteChainMaximum F

private theorem chainCylinder_mono {F G : Flags P} {t t' : Fin 2} (h : F ≤ G) (ht : t ≤ t') :
    chainCylinder F t ≤ chainCylinder G t' := by
  by_cases h₀ : t' = 0
  · have hz : t = 0 := by simpa [h₀] using ht
    simpa [chainCylinder, hz, h₀] using
      (NonemptyFiniteChains.orderHomMap (finiteChainMaximum (P := P))).monotone h
  · by_cases hz : t = 0
    · simp only [chainCylinder, hz, h₀, ↓reduceIte]
      exact (map_finiteChainMaximum_le F).trans (finiteChainMaximum.monotone h)
    · simpa [chainCylinder, hz, h₀] using finiteChainMaximum.monotone h

private theorem chainCylinder_map (f : P →o Q) (F : Flags P) (t : Fin 2) :
    (chainCylinder F t).map f =
      chainCylinder (F.map (NonemptyFiniteChains.orderHomMap f)) t := by
  by_cases h : t = 0
  · simp only [chainCylinder, h, ↓reduceIte]
    ext q
    simp only [NonemptyFiniteChains.mem_map_iff]
    change (∃ x, (∃ s, s ∈ F.finset ∧ finiteChainMaximum s = x) ∧ f x = q) ↔
      ∃ s, (∃ r, r ∈ F.finset ∧ r.map f = s) ∧ finiteChainMaximum s = q
    constructor
    · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      exact ⟨s.map f, ⟨s, hs, rfl⟩, finiteChainMaximum_map f s⟩
    · rintro ⟨_, ⟨s, hs, rfl⟩, rfl⟩
      exact ⟨_, ⟨s, hs, rfl⟩, (finiteChainMaximum_map f s).symm⟩
  · simpa [chainCylinder, h] using
      (finiteChainMaximum_map (NonemptyFiniteChains.orderHomMap f) F).symm

/-- The two nested-chain maps joined by the inclusion of the image of maxima. -/
def nestedChainMaximumCylinder (P : Type u) [PartialOrder P] :
    nerve (NonemptyFiniteChains (NonemptyFiniteChains P)) ⊗ Δ[1] ⟶
      nerve (NonemptyFiniteChains P) where
  app _ := ↾fun p ↦
    (show Monotone (fun i ↦ chainCylinder (p.1.obj i) ((stdSimplex.objEquiv p.2).toOrderHom i)) from fun _ _ h ↦
      chainCylinder_mono (p.1.map (homOfLE h)).le
        ((stdSimplex.objEquiv p.2).toOrderHom.monotone h)).functor
  naturality _ _ _ := rfl

/-- The zero endpoint reads the maxima of all members of the flag. -/
theorem nestedChainMaximumCylinder_zero (P : Type u) [PartialOrder P] :
    ι₀ ≫ nestedChainMaximumCylinder P =
      nerveMap (NonemptyFiniteChains.orderHomMap (finiteChainMaximum (P := P))).monotone.functor := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  exact ComposableArrows.ext (fun i ↦ by
    change chainCylinder (x.obj i) 0 = (x.obj i).map finiteChainMaximum
    simp [chainCylinder]) (fun _ _ ↦ Subsingleton.elim _ _)

/-- The one endpoint selects the largest chain of the flag. -/
theorem nestedChainMaximumCylinder_one (P : Type u) [PartialOrder P] :
    ι₁ ≫ nestedChainMaximumCylinder P =
      nerveMap (finiteChainMaximum (P := NonemptyFiniteChains P)).monotone.functor := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  exact ComposableArrows.ext (fun i ↦ by
    change chainCylinder (x.obj i) 1 = finiteChainMaximum (x.obj i)
    simp [chainCylinder]) (fun _ _ ↦ Subsingleton.elim _ _)

/-- The cylinder is natural with respect to direct image along any monotone map. -/
theorem nestedChainMaximumCylinder_naturality (f : P →o Q) :
    (nerveMap (NonemptyFiniteChains.orderHomMap
      (NonemptyFiniteChains.orderHomMap f)).monotone.functor ▷ Δ[1]) ≫
        nestedChainMaximumCylinder Q =
      nestedChainMaximumCylinder P ≫
        nerveMap (NonemptyFiniteChains.orderHomMap f).monotone.functor := by
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  exact ComposableArrows.ext (fun i ↦ (chainCylinder_map f (x.1.obj i) ((stdSimplex.objEquiv x.2).toOrderHom i)).symm)
    (fun _ _ ↦ Subsingleton.elim _ _)

/-- The oriented simplicial homotopy between the two maxima on nested chains. -/
def nestedChainMaximumHomotopy (P : Type u) [PartialOrder P] :
    SSet.Homotopy
      (nerveMap (NonemptyFiniteChains.orderHomMap (finiteChainMaximum (P := P))).monotone.functor)
      (nerveMap (finiteChainMaximum (P := NonemptyFiniteChains P)).monotone.functor) :=
  simplicialHomotopyOfCylinder (nestedChainMaximumCylinder P)
    (nestedChainMaximumCylinder_zero P) (nestedChainMaximumCylinder_one P)

end

end LeanFormalizations.Quasicategories
