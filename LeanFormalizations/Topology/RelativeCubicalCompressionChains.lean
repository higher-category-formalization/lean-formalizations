/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in LICENSES/TauCeti-Apache-2.0.txt.
Authors: The Tau Ceti contributors
-/
module

public import LeanFormalizations.Topology.CoherentCubeCompression
public import LeanFormalizations.Topology.CubicalCompressionHomotopy
public import LeanFormalizations.Topology.RelativeCubicalChains
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels
import Mathlib.Tactic.FunProp
import Mathlib.Topology.CompactOpen

/-!
# Relative cubical compression on normalized chains

A coherent deformation of the singular cubes of a pair induces a chain endomorphism
homotopic to the identity on its relative normalized cubical complex. The endomorphism
vanishes below the compression bound and sends the next degree to cycles represented
by cubes with full boundary in the subspace.

Adapted from the Tau Ceti contributors'
[Compression/Retraction](https://github.com/TauCetiProject/TauCeti/blob/aa3cfad1274c06cff25f2b58848498b3c3f68d0f/TauCeti/AlgebraicTopology/Singular/Cubical/Compression/Retraction.lean)
and [Compression/Relative](https://github.com/TauCetiProject/TauCeti/blob/aa3cfad1274c06cff25f2b58848498b3c3f68d0f/TauCeti/AlgebraicTopology/Singular/Cubical/Compression/Relative.lean).
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex Set unitInterval
open scoped Topology

universe u

namespace TopPair

/-- The classes in relative cubical homology represented by single cubes sending
their full boundary into the embedded subspace. -/
def fullBoundaryCubeClasses (P : TopPair.{u}) (R : Type u) [Ring R] (n : ℕ) :
    Set ((P.cubicalChainComplex R).homology n) :=
  {v | ∃ c : SingularCube P.fst n, MapsTo c (Cube.boundary (Fin n)) (range P.map) ∧
    ∃ z : (P.cubicalChainComplex R).cycles n,
      (P.cubicalChainComplex R).iCycles n z = TopPair.cubicalChainOfCube (P := P) R c ∧
        (P.cubicalChainComplex R).homologyπ n z = v}

open NormalizedCubicalChain

variable {P : TopPair.{u}} (R : Type u) [Ring R]

private theorem d_cubicalChainOfCube_of_mapsTo {n : ℕ} (c : SingularCube P.fst (n + 1))
    (hc : MapsTo c (Cube.boundary (Fin (n + 1))) (range P.map)) :
    (P.cubicalChainComplex R).d (n + 1) n (TopPair.cubicalChainOfCube (P := P) R c) = 0 := by
  apply TopPair.cubicalChainComplex_d_ofCube_eq_zero_of_faces R c
  intro i t ht
  rintro _ ⟨x, rfl⟩
  change c (i.insertNth t x) ∈ range P.map
  exact hc ⟨i, by rwa [Fin.insertNth_apply_same]⟩

/-- A deformation homotopic to the identity gives a generating family of full-boundary
cube classes whenever it sends every cube in that degree to such a cube. -/
theorem span_homology_fullBoundaryCubes_of_homotopy {n : ℕ}
    {e : P.cubicalChainComplex R ⟶ P.cubicalChainComplex R} (H : _root_.Homotopy e (𝟙 (P.cubicalChainComplex R)))
    (endCube : SingularCube P.fst (n + 1) → SingularCube P.fst (n + 1))
    (hboundary : ∀ c, MapsTo (endCube c) (Cube.boundary (Fin (n + 1))) (range P.map))
    (hCube : ∀ c, e.f (n + 1) (TopPair.cubicalChainOfCube (P := P) R c) =
      TopPair.cubicalChainOfCube (P := P) R (endCube c)) :
    Submodule.span R (P.fullBoundaryCubeClasses R (n + 1)) = ⊤ := by
  let L := P.cubicalChainComplex R
  let f := (P.cubicalChainComplexπ R).f (n + 1) ≫ e.f (n + 1)
  have hf (c : SingularCube P.fst (n + 1)) :
      f (ofCube P.fst R c) = TopPair.cubicalChainOfCube (P := P) R (endCube c) :=
    hCube c
  have hd : f ≫ L.d (n + 1) n = 0 := by
    apply ModuleCat.hom_ext
    apply NormalizedCubicalChain.linearMap_ext
    intro c
    change L.d (n + 1) n (f (ofCube P.fst R c)) = 0
    rw [hf]
    exact d_cubicalChainOfCube_of_mapsTo R _ (hboundary c)
  let z := L.liftCycles f n (ChainComplex.next_nat_succ n) hd
  refine top_unique (fun v hv ↦ ?_)
  clear hv
  obtain ⟨x, rfl⟩ := surjective_homologyπ_liftCycles_of_homotopy H
    (P.cubicalChainComplexπ R) (ChainComplex.next_nat_succ n) (TopPair.surjective_cubicalChainComplexπ R P (n + 1)) hd v
  let φ : NormalizedCubicalChain P.fst R (n + 1) →ₗ[R] L.homology (n + 1) :=
    (z ≫ L.homologyπ (n + 1)).hom
  change φ x ∈ _
  induction x using NormalizedCubicalChain.induction_on with
  | zero => simpa only [map_zero] using Submodule.zero_mem _
  | add a b ha hb => simpa only [map_add] using Submodule.add_mem _ ha hb
  | smul r a ha => simpa only [map_smul] using Submodule.smul_mem _ r ha
  | ofCube c =>
    have hz := ConcreteCategory.congr_hom (L.liftCycles_i f n (ChainComplex.next_nat_succ n) hd)
      (ofCube P.fst R c)
    change L.iCycles (n + 1) (z (ofCube P.fst R c)) = f (ofCube P.fst R c) at hz
    exact Submodule.subset_span ⟨endCube c, hboundary c,
      z (ofCube P.fst R c), hz.trans (hf c), rfl⟩

end TopPair

namespace Cube.SubspaceCubeDeformation

section Cubes

variable {X : Type*} [TopologicalSpace X] {A : Set X} {d : ℕ}
  (D : SubspaceCubeDeformation A d)

/-- The endpoint of the coherent deformation of a cube. -/
def endCube {n : ℕ} (c : SingularCube X n) : SingularCube X n :=
  (D.homotopy c).curry 1

@[simp]
theorem endCube_apply {n : ℕ} (c : SingularCube X n) (x : Fin n → I) :
    D.endCube c x = D.homotopy c (1, x) := rfl

theorem range_endCube_subset {n : ℕ} (hn : n < d) (c : SingularCube X n) :
    range (D.endCube c) ⊆ A := by
  rintro _ ⟨x, rfl⟩
  exact D.homotopy_one_mem hn c x

theorem mapsTo_endCube_boundary {n : ℕ} (hn : n < d) (c : SingularCube X (n + 1)) :
    MapsTo (D.endCube c) (Cube.boundary (Fin (n + 1))) A :=
  D.mapsTo_boundary hn c

private theorem endCube_of_range_subset {n : ℕ} {c : SingularCube X n} (hc : range c ⊆ A) :
    D.endCube c = c := by
  ext x
  exact D.homotopy_of_range_subset hc 1 x

private theorem face_endCube {n : ℕ} (c : SingularCube X (n + 1)) (i : Fin (n + 1)) {t : I}
    (ht : t = 0 ∨ t = 1) :
    (D.endCube c).face i t = D.endCube (c.face i t) := by
  ext x
  exact D.homotopy_insertNth c i ht 1 x

private theorem isDegenerate_endCube {n : ℕ} {c : SingularCube X n} (hc : c.IsDegenerate) :
    (D.endCube c).IsDegenerate := by
  obtain ⟨i, hi⟩ := hc
  exact ⟨i, fun x t ↦ D.homotopy_update hi 1 x t⟩

/-- Sweep a cube along its deformation with time in coordinate zero. -/
def sweep {n : ℕ} (c : SingularCube X n) : SingularCube X (n + 1) where
  toFun x := D.homotopy c (x 0, Fin.tail x)
  continuous_toFun := by fun_prop

@[simp]
theorem sweep_apply {n : ℕ} (c : SingularCube X n) (x : Fin (n + 1) → I) :
    D.sweep c x = D.homotopy c (x 0, Fin.tail x) := rfl

@[simp]
theorem face_zero_zero_sweep {n : ℕ} (c : SingularCube X n) : (D.sweep c).face 0 0 = c := by
  ext x
  simp [Fin.insertNth_zero']

@[simp]
theorem face_zero_one_sweep {n : ℕ} (c : SingularCube X n) :
    (D.sweep c).face 0 1 = D.endCube c := by
  ext x
  simp [Fin.insertNth_zero']

private theorem face_succ_sweep {n : ℕ} (c : SingularCube X (n + 1)) (i : Fin (n + 1)) {t : I}
    (ht : t = 0 ∨ t = 1) :
    (D.sweep c).face i.succ t = D.sweep (c.face i t) := by
  ext x
  rw [SingularCube.face_apply, sweep_apply, sweep_apply, ← Fin.cons_self_tail x,
    Fin.insertNth_succ_cons]
  simpa only [Fin.cons_zero, Fin.tail_cons, SingularCube.face, Cube.insertFace] using
    D.homotopy_insertNth c i ht (x 0) (Fin.tail x)

private theorem isDegenerate_sweep {n : ℕ} {c : SingularCube X n} (hc : c.IsDegenerate) :
    (D.sweep c).IsDegenerate := by
  obtain ⟨i, hi⟩ := hc
  refine ⟨i.succ, fun x t ↦ ?_⟩
  simpa only [sweep_apply, Function.update_of_ne (Fin.succ_ne_zero i).symm, Fin.tail_update_succ]
    using D.homotopy_update hi (x 0) (Fin.tail x) t

private theorem isDegenerate_sweep_of_range_subset {n : ℕ} {c : SingularCube X n}
    (hc : range c ⊆ A) : (D.sweep c).IsDegenerate := by
  refine ⟨0, fun x t ↦ ?_⟩
  simp only [sweep_apply, Fin.tail_update_zero, D.homotopy_of_range_subset hc]

end Cubes

section AbsoluteLinear

variable {X : Type u} [TopologicalSpace X] {A : Set X} {d : ℕ} (D : SubspaceCubeDeformation A d)
  (R : Type u) [Ring R]

open NormalizedCubicalChain

/-- The endpoint on normalized chains. -/
@[no_expose]
def endChain (n : ℕ) : NormalizedCubicalChain X R n →ₗ[R] NormalizedCubicalChain X R n :=
  desc (fun c ↦ ofCube X R (D.endCube c)) fun _ hc ↦ ofCube_eq_zero R (D.isDegenerate_endCube hc)

/-- The prism is the negative of the swept cube for the boundary convention (0 - 1). -/
@[no_expose]
def prismChain (n : ℕ) : NormalizedCubicalChain X R n →ₗ[R] NormalizedCubicalChain X R (n + 1) :=
  desc (fun c ↦ -ofCube X R (D.sweep c)) fun _ hc ↦ by
    rw [ofCube_eq_zero R (D.isDegenerate_sweep hc), neg_zero]

@[simp]
theorem endChain_ofCube {n : ℕ} (c : SingularCube X n) :
    D.endChain R n (ofCube X R c) = ofCube X R (D.endCube c) :=
  desc_ofCube _ _ _

@[simp]
theorem prismChain_ofCube {n : ℕ} (c : SingularCube X n) :
    D.prismChain R n (ofCube X R c) = -ofCube X R (D.sweep c) :=
  desc_ofCube _ _ _

private theorem boundary_endChain (n : ℕ) :
    NormalizedCubicalChain.boundary X R n ∘ₗ D.endChain R (n + 1) = D.endChain R n ∘ₗ NormalizedCubicalChain.boundary X R n :=
  linearMap_ext fun c ↦ by
    simp [D.face_endCube c _ (Or.inl rfl), D.face_endCube c _ (Or.inr rfl)]

private theorem prism_identity_zero :
    NormalizedCubicalChain.boundary X R 0 ∘ₗ D.prismChain R 0 = D.endChain R 0 - LinearMap.id :=
  linearMap_ext fun c ↦ by simp [neg_sub]

private theorem prism_identity (n : ℕ) :
    NormalizedCubicalChain.boundary X R (n + 1) ∘ₗ D.prismChain R (n + 1) +
        D.prismChain R n ∘ₗ NormalizedCubicalChain.boundary X R n =
      D.endChain R (n + 1) - LinearMap.id :=
  linearMap_ext fun c ↦ by
    simp only [LinearMap.add_apply, LinearMap.comp_apply, prismChain_ofCube, endChain_ofCube,
      LinearMap.sub_apply, LinearMap.id_apply]
    rw [NormalizedCubicalChain.boundary_ofCube]
    simp only [map_sum, map_smul, map_sub, prismChain_ofCube]
    exact boundary_neg_sweep_add_face_sweeps R c (D.endCube c) (D.sweep c) D.sweep
      (D.face_zero_zero_sweep c) (D.face_zero_one_sweep c) (fun i _ ht ↦ D.face_succ_sweep c i ht)

end AbsoluteLinear

section Absolute

variable {X : TopCat.{u}} {A : Set X} {d : ℕ} (D : SubspaceCubeDeformation A d)
  (R : Type u) [Ring R]

/-- The endpoint chain map of the absolute deformation. -/
def endChainMap :
    (normalizedCubicalChainComplex R).obj X ⟶ (normalizedCubicalChainComplex R).obj X :=
  ChainComplex.ofHom (fun n ↦ ModuleCat.ofHom (D.endChain R n)) fun n ↦ by
    simp only [normalizedCubicalChainComplex, normalizedCubicalChainComplexObj, ChainComplex.of_d,
      ← ModuleCat.ofHom_comp, D.boundary_endChain R n]

private def prismComponent (i j : ℕ) :
    ((normalizedCubicalChainComplex R).obj X).X i ⟶ ((normalizedCubicalChainComplex R).obj X).X j :=
  if h : i + 1 = j then
    ModuleCat.ofHom (D.prismChain R i) ≫
      eqToHom (congrArg ((normalizedCubicalChainComplex R).obj X).X h)
  else 0

private theorem prismComponent_succ (n : ℕ) :
    D.prismComponent R n (n + 1) = ModuleCat.ofHom (D.prismChain R n) := by
  rw [prismComponent, dite_eq_left rfl]
  exact Category.comp_id _

/-- The negative sweep gives a chain homotopy from the endpoint to the identity. -/
@[no_expose]
def endHomotopy : Homotopy (D.endChainMap R) (𝟙 _) where
  hom := D.prismComponent R
  zero i j hij := dite_eq_right (by simpa [ComplexShape.down_Rel] using hij)
  comm n := by
    cases n with
    | zero =>
      rw [Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex, D.prismComponent_succ, zero_add]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      have h := LinearMap.congr_fun (D.prism_identity_zero R) x
      change D.endChain R 0 x =
        ((normalizedCubicalChainComplex R).obj X).d 1 0 (D.prismChain R 0 x) + x
      rw [normalizedCubicalChainComplex_d_apply]
      exact sub_eq_iff_eq_add.mp h.symm
    | succ n =>
      rw [Homotopy.dNext_succ_chainComplex, Homotopy.prevD_chainComplex, D.prismComponent_succ, D.prismComponent_succ]
      apply ModuleCat.hom_ext
      apply LinearMap.ext
      intro x
      let x' : NormalizedCubicalChain X R (n + 1) := x
      have h := LinearMap.congr_fun (D.prism_identity R n) x'
      change D.endChain R (n + 1) x' =
        D.prismChain R n (((normalizedCubicalChainComplex R).obj X).d (n + 1) n x') +
          (show NormalizedCubicalChain X R (n + 1) from
            ((normalizedCubicalChainComplex R).obj X).d (n + 2) (n + 1)
              (D.prismChain R (n + 1) x')) + x'
      rw [normalizedCubicalChainComplex_d_apply, normalizedCubicalChainComplex_d_apply]
      rw [add_comm (D.prismChain R n _) (NormalizedCubicalChain.boundary X R (n + 1) _)]
      exact sub_eq_iff_eq_add.mp h.symm

@[simp]
theorem endHomotopy_hom_succ (n : ℕ) :
    (D.endHomotopy R).hom n (n + 1) = ModuleCat.ofHom (D.prismChain R n) :=
  D.prismComponent_succ R n

end Absolute

section Relative

variable {P : TopPair.{u}} {d : ℕ} (D : SubspaceCubeDeformation (range P.map) d)
  (R : Type u) [Ring R]

open NormalizedCubicalChain

private theorem endChain_incl (n : ℕ) :
    D.endChain R n ∘ₗ NormalizedCubicalChain.map R P.map.hom n =
      NormalizedCubicalChain.map R P.map.hom n :=
  linearMap_ext fun c ↦ by
    simp only [LinearMap.comp_apply, map_ofCube, endChain_ofCube]
    rw [D.endCube_of_range_subset]
    rintro _ ⟨x, rfl⟩
    exact ⟨c x, rfl⟩

private theorem prismChain_incl (n : ℕ) :
    D.prismChain R n ∘ₗ NormalizedCubicalChain.map R P.map.hom n = 0 :=
  linearMap_ext fun c ↦ by
    simp only [LinearMap.comp_apply, map_ofCube, prismChain_ofCube, LinearMap.zero_apply, neg_eq_zero]
    apply ofCube_eq_zero R (D.isDegenerate_sweep_of_range_subset ?_)
    rintro _ ⟨x, rfl⟩
    exact ⟨c x, rfl⟩

local notation "ιC" => CategoryTheory.Functor.map (normalizedCubicalChainComplex R) (TopPair.map (X := P))
local notation "πC" => TopPair.cubicalChainComplexπ R P

private theorem incl_comp_endChainMap : ιC ≫ D.endChainMap R = ιC := by
  ext n : 1
  apply ModuleCat.hom_ext
  exact D.endChain_incl R n

/-- The endpoint induces an endomorphism on the relative normalized cubical complex. -/
@[no_expose]
def relEndChainMap : P.cubicalChainComplex R ⟶ P.cubicalChainComplex R :=
  cokernel.desc ιC (D.endChainMap R ≫ πC) (by
    rw [← Category.assoc, D.incl_comp_endChainMap R, cokernel.condition])

@[reassoc (attr := simp)]
theorem π_relEndChainMap : πC ≫ D.relEndChainMap R = D.endChainMap R ≫ πC :=
  cokernel.π_desc _ _ _

@[simp]
theorem relEndChainMap_ofCube {n : ℕ} (c : SingularCube P.fst n) :
    (D.relEndChainMap R).f n (TopPair.cubicalChainOfCube (P := P) R c) =
      TopPair.cubicalChainOfCube (P := P) R (D.endCube c) := by
  have h := congrArg
    (fun f : (normalizedCubicalChainComplex R).obj P.fst ⟶ P.cubicalChainComplex R ↦ f.f n)
      (D.π_relEndChainMap R)
  change (πC).f n ≫ (D.relEndChainMap R).f n = (D.endChainMap R).f n ≫ (πC).f n at h
  have hc := ConcreteCategory.congr_hom h (ofCube P.fst R c)
  change (D.relEndChainMap R).f n (TopPair.cubicalChainOfCube (P := P) R c) =
    (πC).f n (D.endChain R n (ofCube P.fst R c)) at hc
  simpa only [TopPair.cubicalChainOfCube, endChain_ofCube] using hc

private theorem incl_comp_endHomotopy_hom (i j : ℕ) :
    (ιC).f i ≫ (D.endHomotopy R).hom i j ≫ (πC).f j = 0 := by
  by_cases h : i + 1 = j
  · subst j
    rw [← Category.assoc, D.endHomotopy_hom_succ]
    have hz : (ιC).f i ≫ ModuleCat.ofHom (D.prismChain R i) = 0 :=
      ModuleCat.hom_ext (D.prismChain_incl R i)
    exact (congrArg (fun k : _ ⟶ _ ↦ k ≫ (πC).f (i + 1)) hz).trans zero_comp
  · rw [(D.endHomotopy R).zero i j (by simpa [ComplexShape.down_Rel] using h),
      zero_comp, comp_zero]

/-- The prism descends to a homotopy from the relative endpoint to the identity. -/
@[no_expose]
def relEndHomotopy : Homotopy (D.relEndChainMap R) (𝟙 _) :=
  (D.endHomotopy R).descCokernel ιC πC πC
    (fun i ↦ by
      rw [← HomologicalComplex.comp_f, cokernel.condition, HomologicalComplex.zero_f_apply])
    (fun i ↦ isColimitOfHasCokernelOfPreservesColimit (HomologicalComplex.eval _ _ i) ιC)
    (D.incl_comp_endHomotopy_hom R) (D.π_relEndChainMap R) (by simp)

@[reassoc]
theorem π_relEndHomotopy_hom (i j : ℕ) :
    (πC).f i ≫ (D.relEndHomotopy R).hom i j = (D.endHomotopy R).hom i j ≫ (πC).f j := by
  unfold relEndHomotopy
  apply Homotopy.π_descCokernel_hom

/-- Below the bound, the endpoint sends all chains to the subspace. -/
theorem relEndChainMap_f_eq_zero {n : ℕ} (hn : n < d) : (D.relEndChainMap R).f n = 0 := by
  have : Epi ((πC).f n) :=
    (ModuleCat.epi_iff_surjective _).2 (TopPair.surjective_cubicalChainComplexπ R P n)
  rw [← cancel_epi ((πC).f n), comp_zero]
  apply ModuleCat.hom_ext
  apply NormalizedCubicalChain.linearMap_ext
  intro c
  change (D.relEndChainMap R).f n (TopPair.cubicalChainOfCube (P := P) R c) = 0
  rw [D.relEndChainMap_ofCube]
  exact TopPair.cubicalChainOfCube_eq_zero_of_range R (D.range_endCube_subset hn c)

include D in
/-- Relative normalized cubical homology vanishes below the compression bound. -/
theorem isZero_homology_cubicalChainComplex {n : ℕ} (hn : n < d) :
    IsZero ((P.cubicalChainComplex R).homology n) :=
  (D.relEndHomotopy R).isZero_homology_of_f_eq_zero (D.relEndChainMap_f_eq_zero R hn)

include D in
/-- Relative homology in positive degrees at most the bound is spanned by classes of actual
single cubes mapping the entire boundary into the subspace. -/
theorem span_homology_fullBoundaryCubes {n : ℕ} (hn : n < d) :
    Submodule.span R (P.fullBoundaryCubeClasses R (n + 1)) = ⊤ :=
  TopPair.span_homology_fullBoundaryCubes_of_homotopy R (D.relEndHomotopy R) D.endCube
    (D.mapsTo_endCube_boundary hn) (D.relEndChainMap_ofCube R)

end Relative

end Cube.SubspaceCubeDeformation

namespace BasedTopPair

/-- If each ambient path component meets the subspace and the relative homotopy
sets below `d` are trivial, then relative cubical homology vanishes below `d`,
and actual full-boundary cubes generate each positive degree at most `d`. -/
theorem cubicalHomology_compression (Y : BasedTopPair.{u}) [PathConnectedSpace Y.pair.snd]
    (R : Type u) [Ring R] {d : ℕ}
    (h₀ : ∀ x : Y.pair.fst, ∃ a : Y.pair.snd, Joined (Y.pair.map a) x)
    (h : ∀ k : ℕ, k + 1 < d → Subsingleton (RelHomotopySet (Fin k) Y)) :
    (∀ n < d, IsZero ((Y.pair.cubicalChainComplex R).homology n)) ∧
      ∀ n < d, Submodule.span R (Y.pair.fullBoundaryCubeClasses R (n + 1)) = ⊤ := by
  let D := Cube.relativeCubeDeformation h₀ h
  exact ⟨fun _ hn ↦ D.isZero_homology_cubicalChainComplex R hn,
    fun _ hn ↦ D.span_homology_fullBoundaryCubes R hn⟩

end BasedTopPair
