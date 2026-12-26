/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in LICENSES/TauCeti-Apache-2.0.txt.
Authors: The Tau Ceti contributors

Adapted from Tau Ceti, Singular/Cubical/ChainComplex.lean and
Singular/Cubical/Comparison/Relative/Basic.lean,
revision aa3cfad1274c06cff25f2b58848498b3c3f68d0f.
-/
module

public import LeanFormalizations.Topology.NormalizedCubicalChains
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Topology.Category.TopPair
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Homology.HomologicalComplexKernels

/-!
# Relative normalized cubical chains

The complex of an embedded pair is the cokernel of the inclusion on
normalized cubical chains. Its terms are the quotients by the images of
the actual subspace chains.
-/

@[expose] public section

noncomputable section

open CategoryTheory Limits
open scoped unitInterval

universe u

variable (R : Type u) [Ring R]

/-- The normalized cubical complex with differential given by the cubical boundary. -/
def normalizedCubicalChainComplexObj (X : TopCat.{u}) : ChainComplex (ModuleCat.{u} R) ℕ :=
  ChainComplex.of (fun n ↦ ModuleCat.of R (NormalizedCubicalChain X R n))
    (fun n ↦ ModuleCat.ofHom (NormalizedCubicalChain.boundary X R n))
    fun n ↦ by
      rw [← ModuleCat.ofHom_comp, NormalizedCubicalChain.boundary_boundary]
      rfl

/-- Postcomposition makes normalized cubical chains a functor on spaces. -/
def normalizedCubicalChainComplex : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} R) ℕ where
  obj X := normalizedCubicalChainComplexObj R X
  map f := ChainComplex.ofHom
    (fun n ↦ ModuleCat.ofHom (NormalizedCubicalChain.map R f.hom n)) fun n ↦ by
      simp only [normalizedCubicalChainComplexObj, ChainComplex.of_d,
        ← ModuleCat.ofHom_comp, NormalizedCubicalChain.map_boundary]
  map_id X := by
    ext n x
    simp [normalizedCubicalChainComplexObj]
  map_comp f g := by
    ext n x
    simp [normalizedCubicalChainComplexObj, NormalizedCubicalChain.map_comp]

variable {R} in
@[simp]
theorem normalizedCubicalChainComplex_d_apply (X : TopCat.{u}) (n : ℕ)
    (x : NormalizedCubicalChain X R (n + 1)) :
    ((normalizedCubicalChainComplex R).obj X).d (n + 1) n x =
      NormalizedCubicalChain.boundary X R n x := by
  simp only [normalizedCubicalChainComplex, normalizedCubicalChainComplexObj, ChainComplex.of_d]
  rfl

variable {R} in
@[simp]
theorem normalizedCubicalChainComplex_map_f_apply {X Y : TopCat.{u}} (f : X ⟶ Y) (n : ℕ)
    (x : NormalizedCubicalChain X R n) :
    ((normalizedCubicalChainComplex R).map f).f n x =
      NormalizedCubicalChain.map R f.hom n x := rfl

namespace TopPair

/-- The normalized cubical chain complex of the actual subspace includes in that of the ambient
space. -/
instance mono_normalizedCubicalChainComplex_map (P : TopPair.{u}) :
    Mono ((normalizedCubicalChainComplex R).map P.map) :=
  HomologicalComplex.mono_of_mono_f _ fun n ↦ (ModuleCat.mono_iff_injective _).2
    (NormalizedCubicalChain.map_injective R P.map.hom P.isEmbedding_map.injective n)

/-- The relative normalized cubical chain complex of an embedded pair. -/
abbrev cubicalChainComplex (P : TopPair.{u}) : ChainComplex (ModuleCat.{u} R) ℕ :=
  cokernel ((normalizedCubicalChainComplex R).map P.map)

/-- The projection of ambient cubical chains to relative chains. -/
abbrev cubicalChainComplexπ (P : TopPair.{u}) :
    (normalizedCubicalChainComplex R).obj P.fst ⟶ P.cubicalChainComplex R :=
  cokernel.π _

/-- The cubical sequence of the subspace, ambient space and pair. -/
abbrev cubicalChainComplexShortComplex (P : TopPair.{u}) :
    ShortComplex (ChainComplex (ModuleCat.{u} R) ℕ) :=
  ShortComplex.mk _ _ (cokernel.condition ((normalizedCubicalChainComplex R).map P.map))

/-- The cubical chain sequence of an embedded pair is short exact. -/
theorem shortExact_cubicalChainComplexShortComplex (P : TopPair.{u}) :
    (P.cubicalChainComplexShortComplex R).ShortExact :=
  ShortComplex.ShortExact.mk' (ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _))
    (mono_normalizedCubicalChainComplex_map R P) (by dsimp; infer_instance)

/-- The degreewise form of the cubical short exact sequence. -/
theorem shortExact_cubicalChainComplex_degree (P : TopPair.{u}) (n : ℕ) :
    ((P.cubicalChainComplexShortComplex R).map (HomologicalComplex.eval _ _ n)).ShortExact :=
  (HomologicalComplex.shortExact_iff_degreewise_shortExact _).1
    (P.shortExact_cubicalChainComplexShortComplex R) n

/-- The projection to relative chains is surjective in each degree. -/
theorem surjective_cubicalChainComplexπ (P : TopPair.{u}) (n : ℕ) :
    Function.Surjective ((P.cubicalChainComplexπ R).f n) :=
  (ModuleCat.epi_iff_surjective _).1 (P.shortExact_cubicalChainComplex_degree R n).epi_g

/-- An ambient chain projects to zero precisely when it is the image of a subspace chain. -/
theorem cubicalChainComplexπ_apply_eq_zero_iff (P : TopPair.{u}) {n : ℕ}
    (c : NormalizedCubicalChain P.fst R n) :
    (P.cubicalChainComplexπ R).f n c = 0 ↔
      c ∈ LinearMap.range (NormalizedCubicalChain.map R P.map.hom n) := by
  let S := (P.cubicalChainComplexShortComplex R).map (HomologicalComplex.eval _ _ n)
  have hS : S.ShortExact := P.shortExact_cubicalChainComplex_degree R n
  have h : ∀ (x : S.X₂), S.g x = 0 ↔ x ∈ S.f.hom.range := by
    intro x
    change x ∈ S.g.hom.ker ↔ x ∈ S.f.hom.range
    rw [hS.exact.moduleCat_range_eq_ker]
  exact h c

/-- The degreewise cokernel, identified with the concrete quotient by the subspace chains. -/
def cubicalChainComplexXEquiv (P : TopPair.{u}) (n : ℕ) :
    (NormalizedCubicalChain P.fst R n ⧸ LinearMap.range
      (NormalizedCubicalChain.map R P.map.hom n)) ≃ₗ[R] (P.cubicalChainComplex R).X n := by
  let π : NormalizedCubicalChain P.fst R n →ₗ[R] (P.cubicalChainComplex R).X n :=
    ((P.cubicalChainComplexπ R).f n).hom
  have h : LinearMap.range (NormalizedCubicalChain.map R P.map.hom n) = LinearMap.ker π :=
    (P.shortExact_cubicalChainComplex_degree R n).exact.moduleCat_range_eq_ker
  exact LinearEquiv.trans (Submodule.quotEquivOfEq _ _ h)
    (LinearMap.quotKerEquivOfSurjective π (P.surjective_cubicalChainComplexπ R n))

@[simp]
theorem cubicalChainComplexXEquiv_mk (P : TopPair.{u}) {n : ℕ}
    (c : NormalizedCubicalChain P.fst R n) :
    P.cubicalChainComplexXEquiv R n (Submodule.Quotient.mk c) =
      (P.cubicalChainComplexπ R).f n c :=
  rfl

/-- The relative cubical chain map induced by a strict map of pairs. -/
def cubicalChainComplexMap {P Q : TopPair.{u}} (f : P ⟶ Q) :
    P.cubicalChainComplex R ⟶ Q.cubicalChainComplex R :=
  cokernel.map _ _ ((normalizedCubicalChainComplex R).map (Hom.snd f))
    ((normalizedCubicalChainComplex R).map (Hom.fst f)) (by
      rw [← Functor.map_comp, ← Functor.map_comp, Hom.w])

@[reassoc (attr := simp)]
theorem cubicalChainComplexπ_naturality {P Q : TopPair.{u}} (f : P ⟶ Q) :
    P.cubicalChainComplexπ R ≫ cubicalChainComplexMap R f =
      (normalizedCubicalChainComplex R).map (Hom.fst f) ≫ Q.cubicalChainComplexπ R := by
  simp [cubicalChainComplexMap]

/-- The relative normalized cubical chain complex functor on actual topological pairs. -/
def cubicalChainComplexFunctor : TopPair.{u} ⥤ ChainComplex (ModuleCat.{u} R) ℕ where
  obj P := P.cubicalChainComplex R
  map f := cubicalChainComplexMap R f
  map_id P := coequalizer.hom_ext <| by
    have h : Hom.fst (𝟙 P) = 𝟙 P.fst := rfl
    simp [h]
  map_comp f g := coequalizer.hom_ext <| by
    have h : Hom.fst (f ≫ g) = Hom.fst f ≫ Hom.fst g := rfl
    simp [h, Functor.map_comp]

@[simp]
theorem cubicalChainComplexMap_π_apply {P Q : TopPair.{u}} (f : P ⟶ Q) (n : ℕ)
    (c : NormalizedCubicalChain P.fst R n) :
    (cubicalChainComplexMap R f).f n ((P.cubicalChainComplexπ R).f n c) =
      (Q.cubicalChainComplexπ R).f n (NormalizedCubicalChain.map R (Hom.fst f).hom n c) :=
  congrArg (fun φ : (normalizedCubicalChainComplex R).obj P.fst ⟶ Q.cubicalChainComplex R ↦
    (φ.f n).hom c) (cubicalChainComplexπ_naturality R f)

/-- A singular cube of the ambient space, viewed as a relative cubical chain. -/
def cubicalChainOfCube {P : TopPair.{u}} {n : ℕ} (c : SingularCube P.fst n) :
    (P.cubicalChainComplex R).X n :=
  (P.cubicalChainComplexπ R).f n (NormalizedCubicalChain.ofCube P.fst R c)

@[simp]
theorem cubicalChainComplexMap_ofCube {P Q : TopPair.{u}} (f : P ⟶ Q)
    {n : ℕ} (c : SingularCube P.fst n) :
    (cubicalChainComplexMap R f).f n (cubicalChainOfCube R c) =
      cubicalChainOfCube R ((Hom.fst f).hom.comp c) := by
  simp [cubicalChainOfCube]

/-- A cube whose range lies in the actual subspace vanishes in relative chains. -/
theorem cubicalChainOfCube_eq_zero_of_range {P : TopPair.{u}} {n : ℕ}
    {c : SingularCube P.fst n} (hc : Set.range c ⊆ Set.range P.map) :
    cubicalChainOfCube R c = 0 :=
  (P.cubicalChainComplexπ_apply_eq_zero_iff R _).2
    (NormalizedCubicalChain.ofCube_mem_range_map R P.isEmbedding_map.isInducing hc)

@[simp]
theorem cubicalChainComplex_d_ofCube {P : TopPair.{u}} {n : ℕ}
    (c : SingularCube P.fst (n + 1)) :
    (P.cubicalChainComplex R).d (n + 1) n (cubicalChainOfCube R c) =
      ∑ i : Fin (n + 1), (-1 : R) ^ (i : ℕ) •
        (cubicalChainOfCube R (c.face i 0) - cubicalChainOfCube R (c.face i 1)) := by
  let π := P.cubicalChainComplexπ R
  let x := NormalizedCubicalChain.ofCube P.fst R c
  let q : NormalizedCubicalChain P.fst R n →ₗ[R] (P.cubicalChainComplex R).X n :=
    (π.f n).hom
  have h := congrArg (fun f : ((normalizedCubicalChainComplex R).obj P.fst).X (n + 1) ⟶
    (P.cubicalChainComplex R).X n ↦ f.hom x) (π.comm (n + 1) n)
  change _ = ∑ i : Fin (n + 1), (-1 : R) ^ (i : ℕ) •
    (q (NormalizedCubicalChain.ofCube P.fst R (c.face i 0)) -
      q (NormalizedCubicalChain.ofCube P.fst R (c.face i 1)))
  calc
    _ = q (NormalizedCubicalChain.boundary P.fst R n x) :=
      h.trans (congrArg q (normalizedCubicalChainComplex_d_apply P.fst n x))
    _ = _ := by simp only [x, NormalizedCubicalChain.boundary_ofCube, map_sum, map_smul, map_sub]

/-- A cube whose zero and one faces have image in the subspace has zero relative boundary. -/
theorem cubicalChainComplex_d_ofCube_eq_zero_of_faces {P : TopPair.{u}} {n : ℕ}
    (c : SingularCube P.fst (n + 1))
    (hc : ∀ (i : Fin (n + 1)) (t : I), t = 0 ∨ t = 1 →
      Set.range (c.face i t) ⊆ Set.range P.map) :
    (P.cubicalChainComplex R).d (n + 1) n (cubicalChainOfCube R c) = 0 := by
  rw [cubicalChainComplex_d_ofCube]
  simp only [cubicalChainOfCube_eq_zero_of_range R (hc _ 0 (Or.inl rfl)),
    cubicalChainOfCube_eq_zero_of_range R (hc _ 1 (Or.inr rfl)),
    sub_zero, smul_zero, Finset.sum_const_zero]

private def cubicalCubeSummand {P : TopPair.{u}} {n : ℕ} (c : SingularCube P.fst n) :
    ModuleCat.of R R ⟶ (P.cubicalChainComplex R).X n :=
  ModuleCat.ofHom (LinearMap.toSpanSingleton R _ (cubicalChainOfCube R c))

/-- The cycle of a positive-dimensional cube with all faces in the subspace. Evaluation at one
gives its cycle with unit coefficient. -/
@[no_expose]
def cubicalCycleOfCube {P : TopPair.{u}} {n : ℕ} (c : SingularCube P.fst (n + 1))
    (hc : ∀ (i : Fin (n + 1)) (t : I), t = 0 ∨ t = 1 →
      Set.range (c.face i t) ⊆ Set.range P.map) :
    ModuleCat.of R R ⟶ (P.cubicalChainComplex R).cycles (n + 1) :=
  (P.cubicalChainComplex R).liftCycles (cubicalCubeSummand R c) n (ChainComplex.next_nat_succ n)
    (by
      apply ModuleCat.hom_ext
      refine LinearMap.ext_ring ?_
      simpa [cubicalCubeSummand, ModuleCat.comp_apply] using
        cubicalChainComplex_d_ofCube_eq_zero_of_faces R c hc)

@[simp]
theorem iCycles_cubicalCycleOfCube_apply_one {P : TopPair.{u}} {n : ℕ}
    (c : SingularCube P.fst (n + 1))
    (hc : ∀ (i : Fin (n + 1)) (t : I), t = 0 ∨ t = 1 →
      Set.range (c.face i t) ⊆ Set.range P.map) :
    ((P.cubicalChainComplex R).iCycles (n + 1)) (cubicalCycleOfCube R c hc 1) =
      cubicalChainOfCube R c := by
  rw [← ModuleCat.comp_apply, cubicalCycleOfCube, HomologicalComplex.liftCycles_i]
  simp [cubicalCubeSummand]

end TopPair

end
