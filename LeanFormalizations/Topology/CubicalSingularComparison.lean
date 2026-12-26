/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 as described in LICENSES/TauCeti-Apache-2.0.txt.
Authors: The Tau Ceti contributors

Adapted from Tau Ceti, Singular/Cubical/Comparison/{Models,Basic}.lean and
Singular/ModuleChains/{Basic,Contractible}.lean, Topology/Homotopy/Cube/Basic.lean,
and Geometry/Convex/ConvexSpace/ContractibleSpaceStdSimplex.lean,
revision aa3cfad1274c06cff25f2b58848498b3c3f68d0f.
-/
module

public import LeanFormalizations.Topology.RelativeCubicalChains
public import LeanFormalizations.Topology.CubicalAcyclicModels
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.AlgebraicTopology.SingularHomology.Basic
public import LeanFormalizations.Topology.CubicalChainContraction
import LeanFormalizations.Topology.CubicalNormalizationSection
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero
import Mathlib.AlgebraicTopology.SingularHomology.HomotopyInvariance
import Mathlib.Analysis.Convex.Contractible

/-!
# Comparison with simplicial singular chains

The cube and simplex chain functors are naturally chain homotopy equivalent.
The acyclic models are the topological cubes and simplices, with the
degree-zero comparison preserving augmentation.
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicTopology Finsupp Simplicial Convexity
open scoped unitInterval

universe u

namespace CubicalComparison

variable (k : Type u) [Ring k]

/-- The **simplicial singular chain complex** functor with coefficients in the ring `k`. -/
abbrev singularChains : TopCat.{u} ⥤ ChainComplex (ModuleCat.{u} k) ℕ :=
  TopCat.toSSet ⋙ (SSet.chainComplexFunctor (ModuleCat.{u} k)).obj (ModuleCat.of k k)

section SingularChains

variable {k}

/-- The chain of a singular simplex, with coefficient `a`. -/
abbrev simplexChain {X : TopCat.{u}} {n : ℕ} (simplex : (TopCat.toSSet.obj X) _⦋n⦌) (a : k) :
    ((singularChains k).obj X).X n :=
  (TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of k k) simplex a

/-- Linear maps out of simplicial singular chains agree when they agree on simplices. -/
theorem singularChains_linearMap_ext {X : TopCat.{u}} {n : ℕ} {V : Type u} [AddCommGroup V]
    [Module k V] {L L' : ((singularChains k).obj X).X n →ₗ[k] V}
    (h : ∀ simplex, L (simplexChain simplex 1) = L' (simplexChain simplex 1)) : L = L' := by
  have : ModuleCat.ofHom L = ModuleCat.ofHom L' := by
    refine SSet.chainComplex_hom_ext fun simplex ↦ ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    exact h simplex
  exact congrArg ModuleCat.Hom.hom this

theorem singularChains_map_f_simplexChain {X Y : TopCat.{u}} (f : X ⟶ Y) {n : ℕ}
    (simplex : (TopCat.toSSet.obj X) _⦋n⦌) (a : k) :
    ((singularChains k).map f).f n (simplexChain simplex a) =
      simplexChain ((TopCat.toSSet.map f).app _ simplex) a := by
  -- `singularChains k` is defined through `TopCat.toSSet`; its map on chains is, by definition,
  -- the simplicial chain map of `TopCat.toSSet.map f`, on which `ι_chainComplexMap_f` applies.
  change (SSet.chainComplexMap (TopCat.toSSet.map f) (ModuleCat.of k k)).f n
    ((TopCat.toSSet.obj X).ιChainComplex (R := ModuleCat.of k k) simplex a) =
      (TopCat.toSSet.obj Y).ιChainComplex (R := ModuleCat.of k k) _ a
  rw [← ModuleCat.comp_apply, SSet.ι_chainComplexMap_f]

/-- The linear map out of the singular `n`-chains with the given values on singular simplices. -/
def chainsDesc {X : TopCat.{u}} {n : ℕ} {V : Type u} [AddCommGroup V] [Module k V]
    (f : (TopCat.toSSet.obj X) _⦋n⦌ → V) : ((singularChains k).obj X).X n →ₗ[k] V :=
  (Cofan.IsColimit.desc ((TopCat.toSSet.obj X).isColimitChainComplexXCofan (ModuleCat.of k k) n)
    (fun s ↦ ModuleCat.ofHom (LinearMap.toSpanSingleton k V (f s)))).hom

/-- The linear map with given values on simplices takes the chain of a simplex with coefficient
`a` to `a` times the value on the simplex. -/
@[simp]
theorem chainsDesc_simplexChain {X : TopCat.{u}} {n : ℕ} {V : Type u} [AddCommGroup V]
    [Module k V] (f : (TopCat.toSSet.obj X) _⦋n⦌ → V) (s : (TopCat.toSSet.obj X) _⦋n⦌) (a : k) :
    chainsDesc f (simplexChain s a) = a • f s := by
  have h := Cofan.IsColimit.fac
    ((TopCat.toSSet.obj X).isColimitChainComplexXCofan (ModuleCat.of k k) n)
    (fun s ↦ ModuleCat.ofHom (LinearMap.toSpanSingleton k V (f s))) s
  simp only [SSet.chainComplexXCofan, Cofan.inj, Cofan.mk_ι_app] at h
  exact congrArg (fun g ↦ g.hom a) h

end SingularChains

/-- The augmentation of the simplicial singular chains: the sum of the coefficients. -/
def singularAugment (X : TopCat.{u}) : ((singularChains k).obj X).X 0 →ₗ[k] k :=
  chainsDesc fun _ ↦ (1 : k)

variable {k} in
/-- The augmentation of the chain of a `0`-simplex with coefficient `a` is `a`. -/
@[simp]
theorem singularAugment_simplexChain (X : TopCat.{u}) (simplex : (TopCat.toSSet.obj X) _⦋0⦌)
    (a : k) : singularAugment k X (simplexChain simplex a) = a := by
  rw [singularAugment, chainsDesc_simplexChain, smul_eq_mul, mul_one]

variable {k}

/-- The augmentation of the simplicial singular chains is natural. -/
theorem singularAugment_map {X Y : TopCat.{u}} (f : X ⟶ Y) (x : ((singularChains k).obj X).X 0) :
    singularAugment k Y (((singularChains k).map f).f 0 x) = singularAugment k X x := by
  have := singularChains_linearMap_ext
    (L := singularAugment k Y ∘ₗ (((singularChains k).map f).f 0).hom)
    (L' := singularAugment k X) fun simplex ↦ by
      simp only [LinearMap.coe_comp, Function.comp_apply, singularChains_map_f_simplexChain,
        singularAugment_simplexChain]
  exact LinearMap.congr_fun this x

/-- The boundary of a singular simplex is the alternating sum of its faces. -/
@[simp]
theorem singularChains_d_simplexChain {X : TopCat.{u}} {n : ℕ}
    (simplex : (TopCat.toSSet.obj X) _⦋n + 1⦌) (a : k) :
    ((singularChains k).obj X).d (n + 1) n (simplexChain simplex a) =
      ∑ i : Fin (n + 2), ((-1 : ℤ) ^ (i : ℕ)) • simplexChain ((TopCat.toSSet.obj X).δ i simplex) a := by
  have h := congrArg (fun g ↦ g.hom a)
    (SSet.ιChainComplex_d (R := ModuleCat.of k k) (TopCat.toSSet.obj X) (n := n) simplex)
  simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_sum, ModuleCat.hom_zsmul,
    LinearMap.sum_apply, LinearMap.smul_apply] at h
  exact h

/-- The augmentation of the simplicial singular chains vanishes on boundaries. -/
@[simp]
theorem singularAugment_d (X : TopCat.{u}) (x : ((singularChains k).obj X).X 1) :
    singularAugment k X (((singularChains k).obj X).d 1 0 x) = 0 := by
  have := singularChains_linearMap_ext
    (L := singularAugment k X ∘ₗ (((singularChains k).obj X).d 1 0).hom) (L' := 0) fun simplex ↦ by
      rw [LinearMap.comp_apply, singularChains_d_simplexChain, map_sum]
      calc
        _ = ∑ i : Fin 2, ((-1 : ℤ) ^ (i : ℕ)) • (1 : k) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [map_zsmul, singularAugment_simplexChain]
        _ = _ := by simp [Fin.sum_univ_two]
  exact LinearMap.congr_fun this x


private theorem isZero_singularHomology_of_contractible (X : TopCat.{u})
    [ContractibleSpace X] {n : ℕ} (hn : n ≠ 0) :
    IsZero (((singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k k)).obj X) := by
  obtain ⟨x, ⟨H⟩⟩ := id_nullhomotopic X
  let pt : TopCat.{u} := TopCat.of PUnit
  let p : X ⟶ pt := TopCat.ofHom (ContinuousMap.const X PUnit.unit)
  let s : pt ⟶ X := TopCat.ofHom (ContinuousMap.const pt x)
  let F := (singularHomologyFunctor (ModuleCat.{u} k) n).obj (ModuleCat.of k k)
  have hpt : IsZero (F.obj pt) :=
    isZero_singularHomologyFunctor_of_totallyDisconnectedSpace (ModuleCat.{u} k) n
      (ModuleCat.of k k) pt hn
  have hid : F.map (p ≫ s) = 𝟙 _ := by
    rw [← F.map_id]
    exact TopCat.Homotopy.congr_homologyMap_singularChainComplexFunctor
      (f := p ≫ s) (g := 𝟙 X) H.symm (ModuleCat.of k k) n
  rw [IsZero.iff_id_eq_zero, ← hid, F.map_comp, hpt.eq_of_src (F.map s) 0, comp_zero]

/-- The positive-degree cycles of the simplicial singular chains of a contractible space are
boundaries. -/
theorem singularChains_exists_d_eq_of_d_eq_zero (X : TopCat.{u}) [ContractibleSpace X] (q : ℕ)
    (z : ((singularChains k).obj X).X (q + 1))
    (hz : ((singularChains k).obj X).d (q + 1) q z = 0) :
    ∃ b, ((singularChains k).obj X).d (q + 2) (q + 1) b = z := by
  have hzero := isZero_singularHomology_of_contractible (k := k) X (n := q + 1) (Nat.succ_ne_zero q)
  have hexact : ((singularChains k).obj X).ExactAt (q + 1) :=
    (HomologicalComplex.exactAt_iff_isZero_homology _ _).2 hzero
  rw [HomologicalComplex.exactAt_iff' _ (q + 2) (q + 1) q (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff] at hexact
  exact hexact z hz

/-- In a connected simplicial set, the map from `0`-chains to the coproduct over the path
components followed by the codiagonal is the augmentation, and the codiagonal is injective. -/
private theorem singularAugment_eq_zero {X : TopCat.{u}} [PathConnectedSpace X]
    {z : ((TopCat.toSSet.obj X).chainComplex (ModuleCat.of k k)).X 0}
    (hz : singularAugment k X z = 0) :
    SSet.π₀.fromChainComplexXZero (TopCat.toSSet.obj X) (ModuleCat.of k k) z = 0 := by
  let D : (∐ fun _ : (TopCat.toSSet.obj X).π₀ ↦ ModuleCat.of k k) ⟶ ModuleCat.of k k :=
    Sigma.desc fun _ ↦ 𝟙 _
  have hD : SSet.π₀.fromChainComplexXZero (TopCat.toSSet.obj X) (ModuleCat.of k k) ≫ D =
      ModuleCat.ofHom (singularAugment k X) := by
    refine SSet.chainComplex_hom_ext fun simplex ↦ ModuleCat.hom_ext (LinearMap.ext_ring ?_)
    simp only [SSet.π₀.comp_fromChainComplexXZero_assoc, Sigma.ι_comp_desc, D]
    exact (singularAugment_simplexChain X simplex 1).symm
  obtain ⟨c⟩ : Nonempty (TopCat.toSSet.obj X).π₀ := inferInstance
  let ιc : ModuleCat.of k k ⟶ ∐ fun _ : (TopCat.toSSet.obj X).π₀ ↦ ModuleCat.of k k :=
    Sigma.ι (fun _ : (TopCat.toSSet.obj X).π₀ ↦ ModuleCat.of k k) c
  have hsec : D ≫ ιc = 𝟙 _ := by
    refine Sigma.hom_ext _ _ fun c' ↦ ?_
    obtain rfl : c = c' := Subsingleton.elim _ _
    simp [D, ιc]
  set w := SSet.π₀.fromChainComplexXZero (TopCat.toSSet.obj X) (ModuleCat.of k k) z
  have h1 : D w = 0 := by
    have h := congrArg (fun g : ((TopCat.toSSet.obj X).chainComplex (ModuleCat.of k k)).X 0 ⟶
      ModuleCat.of k k ↦ g z) hD
    exact h.trans hz
  calc w = (D ≫ ιc) w := by rw [hsec]; rfl
    _ = 0 := by rw [ModuleCat.comp_apply, h1, map_zero]

/-- A `0`-chain of augmentation zero of the simplicial singular chains of a path-connected space
is a boundary. -/
theorem singularChains_exists_d_eq_of_augment_eq_zero (X : TopCat.{u}) [PathConnectedSpace X]
    (z : ((singularChains k).obj X).X 0) (hz : singularAugment k X z = 0) :
    ∃ b, ((singularChains k).obj X).d 1 0 b = z := by
  have hexact := ShortComplex.exact_of_g_is_cokernel
    (ShortComplex.mk _ _ (SSet.π₀.d_fromChainComplexXZero (TopCat.toSSet.obj X)
      (ModuleCat.of k k) 1))
    (SSet.isColimitCokernelCoforkChainComplexDOneZero _ _)
  rw [ShortComplex.moduleCat_exact_iff] at hexact
  exact hexact z (singularAugment_eq_zero hz)


variable (k)

/-- The topological simplex representing simplicial chains in degree `n`. -/
abbrev simplexModel (n : ℕ) : TopCat.{u} := SimplexCategory.toTop.{u}.obj ⦋n⦌

private def idSimplex (n : ℕ) : (TopCat.toSSet.obj (simplexModel.{u} n)) _⦋n⦌ :=
  ULift.up (𝟙 _)

@[simp]
private theorem toSSet_map_app_down {X Y : TopCat.{u}} (f : X ⟶ Y) {n : ℕ}
    (simplex : (TopCat.toSSet.obj X) _⦋n⦌) : ((TopCat.toSSet.map f).app _ simplex).down = simplex.down ≫ f :=
  rfl

private theorem toSSet_map_down_idSimplex {X : TopCat.{u}} {n : ℕ}
    (simplex : (TopCat.toSSet.obj X) _⦋n⦌) :
    (TopCat.toSSet.map simplex.down).app _ (idSimplex n) = simplex :=
  ULift.ext (Category.id_comp simplex.down)

/-- The coefficients of a simplicial singular chain on the maps from the topological simplex. -/
def singularCoord (X : TopCat.{u}) (n : ℕ) :
    ((singularChains k).obj X).X n →ₗ[k] ((simplexModel.{u} n ⟶ X) →₀ k) :=
  chainsDesc fun simplex ↦ single simplex.down (1 : k)

variable {k} in
@[simp]
theorem singularCoord_simplexChain (X : TopCat.{u}) {n : ℕ} (simplex : (TopCat.toSSet.obj X) _⦋n⦌)
    (a : k) : singularCoord k X n (simplexChain simplex a) = single simplex.down a := by
  rw [singularCoord, chainsDesc_simplexChain, smul_single, smul_eq_mul, mul_one]

/-- **The simplicial singular chains are free on the topological simplices.** -/
def singularModelPresentation : AcyclicModels.ModelPresentation (singularChains k) where
  model := simplexModel
  gen n := simplexChain (idSimplex n) 1
  coord := singularCoord k
  coord_map {X Y} f n x := by
    have := singularChains_linearMap_ext
      (L := singularCoord k Y n ∘ₗ (((singularChains k).map f).f n).hom)
      (L' := lmapDomain k k (· ≫ f) ∘ₗ singularCoord k X n) fun simplex ↦ by
        simp only [LinearMap.coe_comp, Function.comp_apply, singularChains_map_f_simplexChain,
          singularCoord_simplexChain, toSSet_map_app_down,
          lmapDomain_apply, mapDomain_single]
    exact LinearMap.congr_fun this x
  sum_coord X n x := by
    have := singularChains_linearMap_ext
      (L := linearCombination k (fun simplex ↦ ((singularChains k).map simplex).f n
        (simplexChain (idSimplex n) 1)) ∘ₗ singularCoord k X n) (L' := LinearMap.id) fun simplex ↦ by
        simp only [LinearMap.coe_comp, Function.comp_apply, singularCoord_simplexChain,
          linearCombination_single, singularChains_map_f_simplexChain, one_smul,
          LinearMap.id_apply]
        exact congrArg (simplexChain · 1) (toSSet_map_down_idSimplex simplex)
    simpa [linearCombination_apply] using LinearMap.congr_fun this x

/-- The lifted standard cube representing cubical chains in degree `n`. -/
abbrev cubeModel (n : ℕ) : TopCat.{u} := TopCat.of (ULift.{u} (Fin n → unitInterval))

/-- The identity cube of the model, up to the universe lift. -/
@[expose] def upCube (n : ℕ) : SingularCube (cubeModel.{u} n) n := ⟨ULift.up, continuous_uliftUp⟩

/-- A singular cube, as a map from the model. -/
@[expose] def cubeToHom {X : TopCat.{u}} {n : ℕ} (c : SingularCube X n) : cubeModel.{u} n ⟶ X :=
  TopCat.ofHom (c.comp ⟨ULift.down, continuous_uliftDown⟩)

@[simp]
theorem cubeToHom_apply {X : TopCat.{u}} {n : ℕ} (c : SingularCube X n) (x : cubeModel.{u} n) :
    cubeToHom c x = c x.down :=
  (rfl)

@[simp]
theorem cubeToHom_comp {X Y : TopCat.{u}} (f : X ⟶ Y) {n : ℕ} (c : SingularCube X n) :
    cubeToHom (f.hom.comp c) = cubeToHom c ≫ f :=
  (rfl)

@[simp]
theorem cubeToHom_hom_comp_upCube {X : TopCat.{u}} {n : ℕ} (c : SingularCube X n) :
    (cubeToHom c).hom.comp (upCube n) = c :=
  (rfl)

/-- The coefficients of a normalized cubical chain on the maps from the cube: the coefficients of
its normalization. -/
def cubicalCoord (X : TopCat.{u}) (n : ℕ) :
    NormalizedCubicalChain X k n →ₗ[k] ((cubeModel.{u} n ⟶ X) →₀ k) :=
  lmapDomain k k cubeToHom ∘ₗ NormalizedCubicalChain.toCubicalChain X k n

variable {k} in
theorem mapDomain_cubeToHom_map {X Y : TopCat.{u}} (f : X ⟶ Y) {n : ℕ} (c : CubicalChain X k n) :
    mapDomain cubeToHom (CubicalChain.map k f.hom n c) =
      mapDomain (· ≫ f) (mapDomain cubeToHom c) := by
  induction c using Finsupp.induction_linear with
  | zero => simp
  | add c d hc hd => simp only [map_add, mapDomain_add, hc, hd]
  | single c a => simp [mapDomain_single]

variable {k} in
theorem cubicalCoord_map {X Y : TopCat.{u}} (f : X ⟶ Y) {n : ℕ}
    (x : NormalizedCubicalChain X k n) :
    cubicalCoord k Y n (NormalizedCubicalChain.map k f.hom n x) =
      mapDomain (· ≫ f) (cubicalCoord k X n x) := by
  simp only [cubicalCoord, LinearMap.coe_comp, Function.comp_apply,
    NormalizedCubicalChain.toCubicalChain_map, lmapDomain_apply, mapDomain_cubeToHom_map]

variable {k} in
theorem sum_cubicalCoord {X : TopCat.{u}} {n : ℕ} (x : NormalizedCubicalChain X k n) :
    (cubicalCoord k X n x).sum (fun simplex a ↦ a • NormalizedCubicalChain.map k simplex.hom n
      (NormalizedCubicalChain.ofCube (cubeModel n) k (upCube n))) = x := by
  rw [cubicalCoord, LinearMap.comp_apply, lmapDomain_apply]
  refine (sum_mapDomain_index (fun _ ↦ ?_) (fun _ _ _ ↦ ?_)).trans ?_
  · exact zero_smul k _
  · exact add_smul _ _ _
  · simp only [NormalizedCubicalChain.map_ofCube]
    exact NormalizedCubicalChain.sum_toCubicalChain k x

/-- **The normalized cubical chains are free on the cubes**, through the normalization. -/
@[expose] def cubicalModelPresentation :
    AcyclicModels.ModelPresentation (normalizedCubicalChainComplex.{u} k) where
  model := cubeModel
  gen n := NormalizedCubicalChain.ofCube (cubeModel n) k (upCube n)
  coord := cubicalCoord k
  coord_map f _ x := cubicalCoord_map f x
  sum_coord _ _ x := sum_cubicalCoord x

private theorem contractible_cubeModel (n : ℕ) : ContractibleSpace (cubeModel.{u} n) := by
  let H : ContinuousMap.Homotopy (ContinuousMap.const (Fin n → I) 0)
      (ContinuousMap.id _) :=
    { toFun := fun p i ↦ Set.Icc.convexComb 0 (p.2 i) p.1
      continuous_toFun := continuous_pi fun i ↦
        Set.Icc.continuous_convexComb_prod.comp
          (show Continuous (fun p : I × (Fin n → I) ↦ ((0 : I), p.2 i, p.1)) by fun_prop)
      map_zero_left := by intro x; ext i; simp
      map_one_left := by intro x; ext i; simp }
  have : ContractibleSpace (Fin n → I) :=
    (contractible_iff_id_nullhomotopic _).2 ⟨0, ⟨H.symm⟩⟩
  exact Homeomorph.ulift.contractibleSpace

private theorem contractible_simplexModel (n : ℕ) : ContractibleSpace (simplexModel.{u} n) := by
  let vertex : StdSimplex ℝ (Fin (n + 1)) := .single 0
  let contraction (p : I × StdSimplex ℝ (Fin (n + 1))) :=
    convexCombPair (R := ℝ) (unitInterval.symm p.1) p.1
      (unitInterval.nonneg _) (unitInterval.nonneg _) (by simp) p.2 vertex
  have hcont : Continuous contraction := by
    rw [(StdSimplex.isEmbedding_toFun_comp_weights ℝ _).continuous_iff]
    refine continuous_pi fun i ↦ ?_
    simp only [contraction, Function.comp_apply, StdSimplex.weights_convexCombPair,
      unitInterval.coe_symm_eq, Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    fun_prop
  have : ContractibleSpace (StdSimplex ℝ (Fin (n + 1))) :=
    (contractible_iff_id_nullhomotopic _).2 ⟨vertex,
      ⟨⟨⟨contraction, hcont⟩, by intro x; simp [contraction], by intro x; simp [contraction]⟩⟩⟩
  change ContractibleSpace (ULift.{u} (StdSimplex ℝ (Fin (n + 1))))
  exact Homeomorph.ulift.contractibleSpace

attribute [local instance] contractible_cubeModel contractible_simplexModel

/-- The augmentation on the zero term of the normalized cubical complex. -/
abbrev cubicalAugment (X : TopCat.{u}) : ((normalizedCubicalChainComplex k).obj X).X 0 →ₗ[k] k :=
  NormalizedCubicalChain.augment X k

variable {k}

/-- **The normalized cubical chains are acyclic on contractible models.** -/
theorem isAcyclicOn_normalizedCubicalChainComplex (M : ℕ → TopCat.{u})
    [∀ n, ContractibleSpace (M n)] :
    AcyclicModels.IsAcyclicOn (normalizedCubicalChainComplex k) M (cubicalAugment k) where
  exists_d_eq_of_d_eq_zero n q z hz := by
    have hz' : NormalizedCubicalChain.boundary (M n) k q z = 0 :=
      (normalizedCubicalChainComplex_d_apply _ _ z).symm.trans hz
    obtain ⟨g, hg⟩ := NormalizedCubicalChain.exists_boundary_eq_of_boundary_eq_zero k hz'
    exact ⟨g, (normalizedCubicalChainComplex_d_apply _ _ g).trans hg⟩
  exists_d_eq_of_augment_eq_zero n z hz := by
    obtain ⟨g, hg⟩ := NormalizedCubicalChain.exists_boundary_eq_of_augment_eq_zero k hz
    exact ⟨g, (normalizedCubicalChainComplex_d_apply _ _ g).trans hg⟩

/-- **The simplicial singular chains are acyclic on contractible models.** -/
theorem isAcyclicOn_singularChains (M : ℕ → TopCat.{u}) [∀ n, ContractibleSpace (M n)] :
    AcyclicModels.IsAcyclicOn (singularChains k) M (singularAugment k) where
  exists_d_eq_of_d_eq_zero n q z hz := singularChains_exists_d_eq_of_d_eq_zero (M n) q z hz
  exists_d_eq_of_augment_eq_zero n z hz := singularChains_exists_d_eq_of_augment_eq_zero (M n) z hz

variable (k) in
/-- The simplicial singular chains are acyclic on the models of the normalized cubical chains. -/
theorem isAcyclicOn_singularChains_cubicalModelPresentation :
    AcyclicModels.IsAcyclicOn (singularChains k) (cubicalModelPresentation k).model
      (singularAugment k) :=
  isAcyclicOn_singularChains cubeModel

variable (k) in
/-- The normalized cubical chains are acyclic on the models of the simplicial singular chains. -/
theorem isAcyclicOn_normalizedCubicalChainComplex_singularModelPresentation :
    AcyclicModels.IsAcyclicOn (normalizedCubicalChainComplex k) (singularModelPresentation k).model
      (cubicalAugment k) :=
  isAcyclicOn_normalizedCubicalChainComplex simplexModel

variable (k) in
/-- The simplicial singular chains are acyclic on their own models. -/
theorem isAcyclicOn_singularChains_singularModelPresentation :
    AcyclicModels.IsAcyclicOn (singularChains k) (singularModelPresentation k).model
      (singularAugment k) :=
  isAcyclicOn_singularChains simplexModel

variable (k) in
/-- The normalized cubical chains are acyclic on their own models. -/
theorem isAcyclicOn_normalizedCubicalChainComplex_cubicalModelPresentation :
    AcyclicModels.IsAcyclicOn (normalizedCubicalChainComplex k) (cubicalModelPresentation k).model
      (cubicalAugment k) :=
  isAcyclicOn_normalizedCubicalChainComplex cubeModel

/-- The augmentation of the normalized cubical chains is natural. -/
theorem cubicalAugment_map {X Y : TopCat.{u}} (f : X ⟶ Y)
    (x : ((normalizedCubicalChainComplex k).obj X).X 0) :
    cubicalAugment k Y (((normalizedCubicalChainComplex k).map f).f 0 x) = cubicalAugment k X x :=
  NormalizedCubicalChain.augment_map k f.hom x

/-- The augmentation of the normalized cubical chains vanishes on boundaries. -/
theorem cubicalAugment_d (X : TopCat.{u}) (x : ((normalizedCubicalChainComplex k).obj X).X 1) :
    cubicalAugment k X (((normalizedCubicalChainComplex k).obj X).d 1 0 x) = 0 :=
  (congrArg (cubicalAugment k X) (normalizedCubicalChainComplex_d_apply X 0 x)).trans
    (NormalizedCubicalChain.augment_boundary k x)

/-! ### The degree-zero data of the comparison maps -/

variable (k)

/-- The point of the `0`-cube. -/
def cubeModelPoint : cubeModel.{u} 0 := ULift.up fun i ↦ i.elim0

/-- The `0`-simplex at the point of the `0`-cube: the value on the model of the comparison map
from cubical to simplicial chains in degree zero. -/
def cubicalToSingularGen₀ :
    ((singularChains k).obj ((cubicalModelPresentation.{u} k).model 0)).X 0 :=
  simplexChain (TopCat.toSSetObj₀Equiv.symm cubeModelPoint) 1

/-- The `0`-cube at the vertex of the `0`-simplex: the value on the model of the comparison map
from simplicial to cubical chains in degree zero. -/
def singularToCubicalGen₀ :
    ((normalizedCubicalChainComplex k).obj ((singularModelPresentation.{u} k).model 0)).X 0 :=
  NormalizedCubicalChain.ofCube (simplexModel 0) k
    (SingularCube.point (ULift.up (StdSimplex.single (0 : Fin 1))))

/-- The comparison map to simplicial chains in degree zero preserves augmentations. -/
theorem singularAugment_extend_cubicalToSingularGen₀ (X : TopCat.{u})
    (x : ((normalizedCubicalChainComplex k).obj X).X 0) :
    singularAugment k X ((cubicalModelPresentation k).extend (cubicalToSingularGen₀ k) X x) =
      cubicalAugment k X x :=
  (cubicalModelPresentation k).augment_extend (fun f x ↦ cubicalAugment_map f x)
    (fun f x ↦ singularAugment_map f x) _
    ((singularAugment_simplexChain _ _ 1).trans (NormalizedCubicalChain.augment_ofCube _ k _).symm)
    X x

/-- The comparison map to cubical chains in degree zero preserves augmentations. -/
theorem cubicalAugment_extend_singularToCubicalGen₀ (X : TopCat.{u})
    (x : ((singularChains k).obj X).X 0) :
    cubicalAugment k X ((singularModelPresentation k).extend (singularToCubicalGen₀ k) X x) =
      singularAugment k X x :=
  (singularModelPresentation k).augment_extend (fun f x ↦ singularAugment_map f x)
    (fun f x ↦ cubicalAugment_map f x) _
    ((NormalizedCubicalChain.augment_ofCube _ k _).trans (singularAugment_simplexChain _ _ 1).symm)
    X x


/-- The natural comparison from normalized cubical to simplicial singular chains. -/
def cubicalToSingular : normalizedCubicalChainComplex.{u} k ⟶ singularChains k :=
  (cubicalModelPresentation k).chainMap (isAcyclicOn_singularChains_cubicalModelPresentation k)
    (fun X x ↦ cubicalAugment_d X x) (cubicalToSingularGen₀ k)
    (singularAugment_extend_cubicalToSingularGen₀ k)

/-- **The comparison map from simplicial singular to normalized cubical chains**: the natural
chain map sending a point to the same point, built by acyclic models. -/
def singularToCubical : singularChains k ⟶ normalizedCubicalChainComplex.{u} k :=
  (singularModelPresentation k).chainMap
    (isAcyclicOn_normalizedCubicalChainComplex_singularModelPresentation k)
    (fun X x ↦ singularAugment_d X x) (singularToCubicalGen₀ k)
    (cubicalAugment_extend_singularToCubicalGen₀ k)

variable {k}

/-- The comparison map to simplicial chains is compatible with the augmentations. -/
theorem singularAugment_cubicalToSingular (X : TopCat.{u})
    (x : ((normalizedCubicalChainComplex k).obj X).X 0) :
    singularAugment k X (((cubicalToSingular k).app X).f 0 x) = cubicalAugment k X x := by
  rw [cubicalToSingular, AcyclicModels.ModelPresentation.chainMap_app_f_zero_apply]
  exact singularAugment_extend_cubicalToSingularGen₀ k X x

/-- The comparison map to cubical chains is compatible with the augmentations. -/
theorem cubicalAugment_singularToCubical (X : TopCat.{u}) (x : ((singularChains k).obj X).X 0) :
    cubicalAugment k X (((singularToCubical k).app X).f 0 x) = singularAugment k X x := by
  rw [singularToCubical, AcyclicModels.ModelPresentation.chainMap_app_f_zero_apply]
  exact cubicalAugment_extend_singularToCubicalGen₀ k X x

variable (k)

/-- The composite of the comparison maps on simplicial chains is homotopic to the identity. -/
def singularToCubicalCompHomotopy (X : TopCat.{u}) :
    Homotopy ((singularToCubical k).app X ≫ (cubicalToSingular k).app X) (𝟙 _) :=
  (singularModelPresentation k).homotopy (isAcyclicOn_singularChains_singularModelPresentation k)
    (singularToCubical k ≫ cubicalToSingular k) (𝟙 _) (fun X x ↦ by
      simp only [NatTrans.comp_app, HomologicalComplex.comp_f, ModuleCat.comp_apply,
        NatTrans.id_app, HomologicalComplex.id_f, ModuleCat.id_apply]
      rw [singularAugment_cubicalToSingular, cubicalAugment_singularToCubical]) X

/-- The composite of the comparison maps on cubical chains is homotopic to the identity. -/
def cubicalToSingularCompHomotopy (X : TopCat.{u}) :
    Homotopy ((cubicalToSingular k).app X ≫ (singularToCubical k).app X) (𝟙 _) :=
  (cubicalModelPresentation k).homotopy
    (isAcyclicOn_normalizedCubicalChainComplex_cubicalModelPresentation k)
    (cubicalToSingular k ≫ singularToCubical k) (𝟙 _) (fun X x ↦ by
      simp only [NatTrans.comp_app, HomologicalComplex.comp_f, ModuleCat.comp_apply,
        NatTrans.id_app, HomologicalComplex.id_f, ModuleCat.id_apply]
      rw [cubicalAugment_singularToCubical, singularAugment_cubicalToSingular]) X

/-- **Cubical and simplicial singular chains are naturally chain homotopy equivalent.** -/
def cubicalSingularHomotopyEquiv (X : TopCat.{u}) :
    HomotopyEquiv ((singularChains k).obj X) ((normalizedCubicalChainComplex k).obj X) where
  hom := (singularToCubical k).app X
  inv := (cubicalToSingular k).app X
  homotopyHomInvId := singularToCubicalCompHomotopy k X
  homotopyInvHomId := cubicalToSingularCompHomotopy k X


/-- The cubical-to-singular comparison is a quasi-isomorphism on every space. -/
instance (X : TopCat.{u}) : QuasiIso ((cubicalToSingular k).app X) :=
  (cubicalSingularHomotopyEquiv k X).quasiIso_inv

end CubicalComparison

end
