module

public import LeanFormalizations.Topology.CubicalSingularComparison
import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Uniform grid subdivision of normalized cubical chains

Each cube is replaced by the sum of its restrictions to a uniform grid.
The interior faces cancel, and the boundary is the grid subdivision of the original faces.
-/

@[expose] public section

noncomputable section

open CategoryTheory
open scoped unitInterval

universe u

namespace CubicalGrid

/-- The affine parametrization of segment `j` in the grid with `m + 1` segments. -/
def segment {m : ℕ} (j : Fin (m + 1)) : C(I, I) where
  toFun t := ⟨((j : ℝ) + t) / (m + 1), by
    have hj : (j : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.le_of_lt_succ j.isLt
    constructor
    · exact div_nonneg (add_nonneg (Nat.cast_nonneg _) t.property.1) (by positivity)
    · exact (div_le_one (by positivity)).2 (by linarith [t.property.2])⟩
  continuous_toFun := (continuous_const.add continuous_subtype_val).div_const _ |>.subtype_mk _

theorem segment_value {m : ℕ} (j : Fin (m + 1)) (t : I) :
    (segment j t : ℝ) = ((j : ℝ) + t) / (m + 1) := rfl

@[simp]
theorem segment_zero {m : ℕ} : segment (0 : Fin (m + 1)) 0 = 0 := by
  apply Subtype.ext
  simp [segment_value, Set.Icc.coe_zero]

@[simp]
theorem segment_last {m : ℕ} : segment (Fin.last m) 1 = 1 := by
  apply Subtype.ext
  simp [segment_value, Set.Icc.coe_one, div_self (by positivity : (m : ℝ) + 1 ≠ 0)]

theorem segment_adjacent {m : ℕ} (j : Fin m) :
    segment j.castSucc 1 = segment j.succ 0 := by
  apply Subtype.ext
  simp [segment_value, Set.Icc.coe_zero, Set.Icc.coe_one]

/-- The affine parametrization of a grid cell. -/
def cell {n m : ℕ} (p : Fin n → Fin (m + 1)) : C(Fin n → I, Fin n → I) :=
  ⟨fun t i => segment (p i) (t i),
    continuous_pi fun i => (segment (p i)).continuous.comp (continuous_apply i)⟩

@[simp]
theorem cell_apply {n m : ℕ} (p : Fin n → Fin (m + 1)) (t : Fin n → I) (i : Fin n) :
    cell p t i = segment (p i) (t i) := rfl

theorem dist_cell_le {n m : ℕ} (p : Fin n → Fin (m + 1)) (t s : Fin n → I) :
    dist (cell p t) (cell p s) ≤ 1 / ((m : ℝ) + 1) := by
  apply (dist_pi_le_iff (by positivity)).2
  intro i
  change dist ((segment (p i) (t i) : I) : ℝ) ((segment (p i) (s i) : I) : ℝ) ≤ _
  rw [Real.dist_eq, segment_value, segment_value, ← sub_div,
    show (p i : ℝ) + t i - ((p i : ℝ) + s i) = (t i : ℝ) - s i by ring,
    abs_div, abs_of_pos (by positivity : 0 < (m : ℝ) + 1)]
  exact div_le_div_of_nonneg_right
    (abs_le.2 ⟨by linarith [(t i).property.1, (s i).property.2],
      by linarith [(t i).property.2, (s i).property.1]⟩) (by positivity)

/-- A face of a grid cell is the corresponding restriction of a coordinate slice. -/
theorem face_cell {X : Type*} [TopologicalSpace X] {n m : ℕ}
    (c : SingularCube X (n + 1)) (i : Fin (n + 1)) (j : Fin (m + 1))
    (p : Fin n → Fin (m + 1)) (t : I) :
    SingularCube.face i t (c.comp (cell (i.insertNth j p))) = (c.face i (segment j t)).comp (cell p) := by
  apply ContinuousMap.ext
  intro x
  simp only [SingularCube.face_apply, ContinuousMap.comp_apply]
  apply congrArg c
  funext k
  rcases i.eq_self_or_eq_succAbove k with rfl | ⟨l, rfl⟩
  · simp only [cell_apply, Fin.insertNth_apply_same]
  · simp only [cell_apply, Fin.insertNth_apply_succAbove]

/-- Restriction to a grid cell preserves degeneracy. -/
theorem degenerate_comp_cell {X : Type*} [TopologicalSpace X] {n m : ℕ}
    {c : SingularCube X n} (hc : c.IsDegenerate) (p : Fin n → Fin (m + 1)) :
    SingularCube.IsDegenerate (c.comp (cell p)) := by
  obtain ⟨i, hi⟩ := hc
  refine ⟨i, fun x t => ?_⟩
  change c (cell p (Function.update x i t)) = c (cell p x)
  rw [show cell p (Function.update x i t) = Function.update (cell p x) i (segment (p i) t) by
    funext j
    by_cases h : j = i
    · subst j
      simp
    · simp [Function.update_of_ne h]]
  exact hi _ _

variable {X : Type*} [TopologicalSpace X] (R : Type u) [Ring R]

open NormalizedCubicalChain in
/-- The operator on normalized chains obtained by summing the grid restrictions. -/
def subdivide (m n : ℕ) : NormalizedCubicalChain X R n →ₗ[R] NormalizedCubicalChain X R n :=
  desc (fun c => ∑ p : Fin n → Fin (m + 1), ofCube X R (c.comp (cell p))) fun c hc => by
    exact Finset.sum_eq_zero fun p _ => ofCube_eq_zero R (degenerate_comp_cell hc p)

@[simp]
theorem subdivide_ofCube (m : ℕ) {n : ℕ} (c : SingularCube X n) :
    subdivide R m n (NormalizedCubicalChain.ofCube X R c) =
      ∑ p : Fin n → Fin (m + 1), NormalizedCubicalChain.ofCube X R (c.comp (cell p)) :=
  NormalizedCubicalChain.desc_ofCube _ _ _

private theorem sum_face_diff {A : Type*} [AddCommGroup A] {n : ℕ}
    (F : I → A) :
    ∑ j : Fin (n + 1), (F (segment j 0) - F (segment j 1)) = F 0 - F 1 := by
  rw [Finset.sum_sub_distrib, Fin.sum_univ_succ (f := fun j => F (segment j 0)),
    Fin.sum_univ_castSucc (f := fun j => F (segment j 1))]
  simp only [segment_zero, segment_last, segment_adjacent]
  abel

open NormalizedCubicalChain in
theorem boundary_subdivide (m n : ℕ) (x : NormalizedCubicalChain X R (n + 1)) :
    boundary X R n (subdivide R m (n + 1) x) = subdivide R m n (boundary X R n x) := by
  have e : (boundary X R n).comp (subdivide R m (n + 1)) =
      (subdivide R m n).comp (boundary X R n) := by
    apply NormalizedCubicalChain.linearMap_ext
    intro c
    simp only [LinearMap.comp_apply, subdivide_ofCube, map_sum, boundary_ofCube, map_smul, map_sub]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.smul_sum, ← (i.insertNthEquiv (fun _ => Fin (m + 1))).sum_comp,
      Fintype.sum_prod_type, Finset.sum_comm, ← Finset.sum_sub_distrib]
    apply congrArg ((-1 : R) ^ (i : ℕ) • ·)
    apply Finset.sum_congr rfl
    intro p _
    change (∑ j : Fin (m + 1),
      (ofCube X R (SingularCube.face i 0 (c.comp (cell (i.insertNth j p)))) -
       ofCube X R (SingularCube.face i 1 (c.comp (cell (i.insertNth j p)))))) = _
    simp only [face_cell]
    exact sum_face_diff (fun t => ofCube X R ((c.face i t).comp (cell p)))
  exact LinearMap.congr_fun e x

open NormalizedCubicalChain in
theorem map_subdivide {Y : Type*} [TopologicalSpace Y] (f : C(X, Y)) (m n : ℕ)
    (x : NormalizedCubicalChain X R n) :
    map R f n (subdivide R m n x) = subdivide R m n (map R f n x) := by
  have e : (map R f n).comp (subdivide R m n) = (subdivide R m n).comp (map R f n) := by
    apply NormalizedCubicalChain.linearMap_ext
    intro c
    simp only [LinearMap.comp_apply, subdivide_ofCube, map_sum, map_ofCube,
      ContinuousMap.comp_assoc]
  exact LinearMap.congr_fun e x

end CubicalGrid

namespace CubicalGrid

open CategoryTheory HomologicalComplex

variable (R : Type u) [Ring R]

/-- Uniform subdivision as a natural endomorphism of the normalized cubical chain functor. -/
def subdivision (m : ℕ) :
    normalizedCubicalChainComplex.{u} R ⟶ normalizedCubicalChainComplex.{u} R where
  app X := ChainComplex.ofHom
    (X := (normalizedCubicalChainComplex R).obj X) (Y := (normalizedCubicalChainComplex R).obj X)
    (fun n => ModuleCat.ofHom (subdivide (X := X) R m n)) fun n => by
      simp only [normalizedCubicalChainComplex, normalizedCubicalChainComplexObj, ChainComplex.of_d,
        ← ModuleCat.ofHom_comp]
      exact congrArg ModuleCat.ofHom (LinearMap.ext (boundary_subdivide (X := X) R m n))
  naturality X Y f := by
    refine HomologicalComplex.hom_ext _ _ ?_
    intro n
    change ModuleCat.ofHom (NormalizedCubicalChain.map R f.hom n) ≫
        ModuleCat.ofHom (subdivide (X := Y) R m n) =
      ModuleCat.ofHom (subdivide (X := X) R m n) ≫
        ModuleCat.ofHom (NormalizedCubicalChain.map R f.hom n)
    rw [← ModuleCat.ofHom_comp, ← ModuleCat.ofHom_comp]
    exact congrArg ModuleCat.ofHom (LinearMap.ext fun x => (map_subdivide R f.hom m n x).symm)

theorem subdivision_apply (m : ℕ) (X : TopCat.{u}) (n : ℕ)
    (x : NormalizedCubicalChain X R n) :
    ((subdivision R m).app X).f n x = subdivide R m n x := (rfl)

theorem subdivide_zero (m : ℕ) (X : TopCat.{u}) (x : NormalizedCubicalChain X R 0) :
    subdivide R m 0 x = x := by
  have h : (subdivide R m 0 : NormalizedCubicalChain X R 0 →ₗ[R] _) = LinearMap.id := by
    apply NormalizedCubicalChain.linearMap_ext
    intro c
    rw [subdivide_ofCube, Fintype.sum_subsingleton _ (fun i => i.elim0), LinearMap.id_apply]
    apply congrArg (NormalizedCubicalChain.ofCube X R)
    apply ContinuousMap.ext
    intro z
    exact congrArg c (Subsingleton.elim _ _)
  exact LinearMap.congr_fun h x

open Limits CubicalComparison

private theorem subdivision_augment (m : ℕ) (X : TopCat.{u})
    (x : ((normalizedCubicalChainComplex R).obj X).X 0) :
    cubicalAugment R X (((subdivision R m).app X).f 0 x) =
      cubicalAugment R X ((NatTrans.app (𝟙 (normalizedCubicalChainComplex R)) X).f 0 x) :=
  congrArg (cubicalAugment R X) (subdivide_zero R m X x)

/-- Uniform subdivision is naturally chain homotopic to the identity. -/
@[no_expose]
def subdivisionHomotopy (m : ℕ) (X : TopCat.{u}) :
    Homotopy ((subdivision R m).app X) (𝟙 ((normalizedCubicalChainComplex R).obj X)) :=
  (cubicalModelPresentation R).homotopy
    (isAcyclicOn_normalizedCubicalChainComplex_cubicalModelPresentation R)
    (subdivision R m) (𝟙 _) (subdivision_augment R m) X

/-- The chain homotopy commutes with ambient postcomposition in all degrees. -/
theorem subdivisionHomotopy_naturality (m : ℕ) {X Y : TopCat.{u}} (f : X ⟶ Y) (i j : ℕ) :
    ((normalizedCubicalChainComplex R).map f).f i ≫ (subdivisionHomotopy R m Y).hom i j =
      (subdivisionHomotopy R m X).hom i j ≫ ((normalizedCubicalChainComplex R).map f).f j :=
  (cubicalModelPresentation R).homotopy_naturality
    (isAcyclicOn_normalizedCubicalChainComplex_cubicalModelPresentation R)
    (subdivision R m) (𝟙 _) (subdivision_augment R m) f i j

/-- The homotopy of a cube is the push-forward of a fixed chain on its model cube.
Consequently, it is a sum of cubes with images contained in the original cube's image. -/
theorem subdivisionHomotopy_ofCube (m : ℕ) {X : TopCat.{u}} {n : ℕ}
    (c : SingularCube X n) :
    (subdivisionHomotopy R m X).hom n (n + 1) (NormalizedCubicalChain.ofCube X R c) =
      NormalizedCubicalChain.map R (cubeToHom c).hom (n + 1)
        ((subdivisionHomotopy R m (cubeModel n)).hom n (n + 1)
          (NormalizedCubicalChain.ofCube (cubeModel n) R (upCube n))) := by
  let x := NormalizedCubicalChain.ofCube (cubeModel n) R (upCube n)
  have eq := congrArg (fun f :
      ((normalizedCubicalChainComplex R).obj (cubeModel n)).X n ⟶
        ((normalizedCubicalChainComplex R).obj X).X (n + 1) => f.hom x)
    (subdivisionHomotopy_naturality R m (cubeToHom c) n (n + 1))
  simp only [ModuleCat.hom_comp] at eq
  change (subdivisionHomotopy R m X).hom n (n + 1)
      (NormalizedCubicalChain.map R (cubeToHom c).hom n x) = _ at eq
  rw [show x = NormalizedCubicalChain.ofCube (cubeModel n) R (upCube n) from rfl,
    NormalizedCubicalChain.map_ofCube, cubeToHom_hom_comp_upCube] at eq
  exact eq

/-- Uniform subdivision induces the identity on absolute cubical homology. -/
theorem homologyMap_subdivision (m : ℕ) (X : TopCat.{u}) (n : ℕ) :
    homologyMap ((subdivision R m).app X) n = 𝟙 _ := by
  simpa only [homologyMap_id] using (subdivisionHomotopy R m X).homologyMap_eq n

/-- Subdivision on the relative cubical chain complex of an embedded pair. -/
def relativeSubdivision (m : ℕ) (P : TopPair.{u}) :
    P.cubicalChainComplex R ⟶ P.cubicalChainComplex R :=
  cokernel.map _ _ ((subdivision R m).app P.snd) ((subdivision R m).app P.fst)
    ((subdivision R m).naturality P.map)

@[reassoc (attr := simp)]
theorem π_relativeSubdivision (m : ℕ) (P : TopPair.{u}) :
    P.cubicalChainComplexπ R ≫ relativeSubdivision R m P =
      (subdivision R m).app P.fst ≫ P.cubicalChainComplexπ R := by
  simp [relativeSubdivision]

theorem relativeSubdivision_π_apply (m : ℕ) (P : TopPair.{u}) {n : ℕ}
    (x : NormalizedCubicalChain P.fst R n) :
    (relativeSubdivision R m P).f n ((P.cubicalChainComplexπ R).f n x) =
      (P.cubicalChainComplexπ R).f n (subdivide R m n x) := by
  exact congrArg
    (fun f : (normalizedCubicalChainComplex R).obj P.fst ⟶ P.cubicalChainComplex R =>
      (f.f n).hom x) (π_relativeSubdivision R m P)

private def relativeSubdivisionHom (m : ℕ) (P : TopPair.{u}) (i j : ℕ) :
    { h : (P.cubicalChainComplex R).X i ⟶ (P.cubicalChainComplex R).X j //
      (P.cubicalChainComplexπ R).f i ≫ h =
        (subdivisionHomotopy R m P.fst).hom i j ≫ (P.cubicalChainComplexπ R).f j } := by
  let S := (P.cubicalChainComplexShortComplex R).map (HomologicalComplex.eval _ _ i)
  have hS : S.ShortExact := P.shortExact_cubicalChainComplex_degree R i
  refine CokernelCofork.IsColimit.desc' hS.gIsCokernel _ ?_
  change ((normalizedCubicalChainComplex R).map P.map).f i ≫
    (subdivisionHomotopy R m P.fst).hom i j ≫ (P.cubicalChainComplexπ R).f j = 0
  have hz : ((normalizedCubicalChainComplex R).map P.map).f j ≫
      (P.cubicalChainComplexπ R).f j = 0 := by
    simpa only [HomologicalComplex.comp_f, HomologicalComplex.zero_f] using
      congrArg (fun f : (normalizedCubicalChainComplex R).obj P.snd ⟶ P.cubicalChainComplex R =>
        f.f j) (cokernel.condition ((normalizedCubicalChainComplex R).map P.map))
  rw [← Category.assoc, subdivisionHomotopy_naturality, Category.assoc, hz, comp_zero]

/-- The absolute subdivision homotopy descends to the quotient for any embedded pair. -/
@[no_expose]
def relativeSubdivisionHomotopy (m : ℕ) (P : TopPair.{u}) :
    Homotopy (relativeSubdivision R m P) (𝟙 _) where
  hom i j := (relativeSubdivisionHom R m P i j).1
  zero i j hij := by
    have : Epi ((P.cubicalChainComplexπ R).f i) :=
      (ModuleCat.epi_iff_surjective _).2 (P.surjective_cubicalChainComplexπ R i)
    apply (cancel_epi ((P.cubicalChainComplexπ R).f i)).1
    rw [(relativeSubdivisionHom R m P i j).2, (subdivisionHomotopy R m P.fst).zero i j hij,
      zero_comp, comp_zero]
  comm n := by
    let π := P.cubicalChainComplexπ R
    let H := subdivisionHomotopy R m P.fst
    have : Epi (π.f n) :=
      (ModuleCat.epi_iff_surjective _).2 (P.surjective_cubicalChainComplexπ R n)
    apply (cancel_epi (π.f n)).1
    have hπ : π.f n ≫ (relativeSubdivision R m P).f n =
        ((subdivision R m).app P.fst).f n ≫ π.f n := by
      simpa only [HomologicalComplex.comp_f] using
        congrArg (fun f : (normalizedCubicalChainComplex R).obj P.fst ⟶ P.cubicalChainComplex R =>
          f.f n) (π_relativeSubdivision R m P)
    rw [hπ, Preadditive.comp_add, Preadditive.comp_add, id_f, Category.comp_id,
      ← dNext_comp_left, ← prevD_comp_left]
    have hH (i j : ℕ) : π.f i ≫ (relativeSubdivisionHom R m P i j).1 =
        H.hom i j ≫ π.f j := (relativeSubdivisionHom R m P i j).2
    simp_rw [hH]
    rw [dNext_comp_right, prevD_comp_right]
    simpa only [Preadditive.add_comp, id_f, Category.id_comp] using
      congrArg (fun f => f ≫ π.f n) (H.comm n)

/-- The relative homotopy agrees with the absolute one after projection. -/
@[reassoc]
theorem π_relativeSubdivisionHomotopy (m : ℕ) (P : TopPair.{u}) (i j : ℕ) :
    (P.cubicalChainComplexπ R).f i ≫ (relativeSubdivisionHomotopy R m P).hom i j =
      (subdivisionHomotopy R m P.fst).hom i j ≫ (P.cubicalChainComplexπ R).f j :=
  (relativeSubdivisionHom R m P i j).2

/-- Uniform subdivision induces the identity on relative cubical homology. -/
theorem homologyMap_relativeSubdivision (m : ℕ) (P : TopPair.{u}) (n : ℕ) :
    homologyMap (relativeSubdivision R m P) n = 𝟙 _ := by
  simpa only [homologyMap_id] using (relativeSubdivisionHomotopy R m P).homologyMap_eq n

end CubicalGrid
