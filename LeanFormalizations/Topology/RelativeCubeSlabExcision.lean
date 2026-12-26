module

public import LeanFormalizations.Topology.RelativeCubeSlabHomology
public import LeanFormalizations.Topology.CubicalGridSubdivision
import LeanFormalizations.Topology.RelativeCubicalComparison
import LeanFormalizations.Topology.RelativeSingularCoefficientComparison
import all LeanFormalizations.Topology.RelativeCubeSlabHomology
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# The two enlargements of the relative cube slab

The enlarged subspaces have interiors covering the cube, and their intersection is the
subspace of the middle-slab pair. Clamping the distinguished coordinate defines a map from each
enlarged pair to the middle pair. For a cubical chain generator in either strip, the two composites
of projection and clamping add up to the original relative chain. Uniform subdivision
extends this identity to relative cubical homology. The natural comparison with singular
homology then gives joint injectivity for the original two maps with lifted integral coefficients.
-/

public section

open scoped unitInterval Topology

universe u

namespace Cube

variable {d : ℕ}

/-- The middle-slab subspace is the intersection of the two enlarged subspaces. -/
theorem slab_range_eq_inter (i : Fin d) :
    Set.range (slabPair.{u} i).map =
      Set.range (upperSlabPair.{u} i).map ∩ Set.range (lowerSlabPair.{u} i).map := by
  change Set.range (Subtype.val : {z : (boundaryPair.{u} d).fst |
      z.down ∈ Cube.boundary (Fin d) ∨ (1 / 4 : ℝ) ≤ z.down i ∧ (z.down i : ℝ) ≤ 1 / 2} → _) =
    Set.range (Subtype.val : {z : (boundaryPair.{u} d).fst |
      z.down ∈ Cube.boundary (Fin d) ∨ (1 / 4 : ℝ) ≤ z.down i} → _) ∩
    Set.range (Subtype.val : {z : (boundaryPair.{u} d).fst |
      z.down ∈ Cube.boundary (Fin d) ∨ (z.down i : ℝ) ≤ 1 / 2} → _)
  simp only [Subtype.range_coe]
  ext z
  simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, or_and_left]

/-- The interiors of the two enlarged subspaces cover the cube. -/
theorem slab_interiors_cover (i : Fin d) :
    interior (Set.range (upperSlabPair.{u} i).map) ∪
      interior (Set.range (lowerSlabPair.{u} i).map) = Set.univ := by
  let t : (boundaryPair.{u} d).fst → ℝ := fun z => z.down i
  have ht : Continuous t :=
    continuous_subtype_val.comp ((continuous_apply i).comp continuous_uliftDown)
  have hu : t ⁻¹' Set.Ioi (1 / 4) ⊆ interior (Set.range (upperSlabPair.{u} i).map) :=
    interior_maximal (fun z hz => ⟨⟨z, Or.inr (le_of_lt hz)⟩, rfl⟩)
      (isOpen_Ioi.preimage ht)
  have hl : t ⁻¹' Set.Iio (1 / 2) ⊆ interior (Set.range (lowerSlabPair.{u} i).map) :=
    interior_maximal (fun z hz => ⟨⟨z, Or.inr (le_of_lt hz)⟩, rfl⟩)
      (isOpen_Iio.preimage ht)
  apply Set.eq_univ_of_forall
  intro z
  rcases lt_or_ge (1 / 4 : ℝ) (t z) with h | h
  · exact Or.inl (hu h)
  · exact Or.inr (hl (lt_of_le_of_lt h (by norm_num)))

/-- The interior point at three eighths belongs to both enlarged subspaces. -/
example :
    let t : I := ⟨3 / 8, by constructor <;> norm_num⟩
    let z : (boundaryPair.{0} 1).fst := ULift.up (fun _ => t)
    z ∈ Set.range (upperSlabPair.{0} (0 : Fin 1)).map ∩
      Set.range (lowerSlabPair.{0} (0 : Fin 1)).map := by
  intro t z
  rw [← slab_range_eq_inter]
  exact ⟨⟨z, Or.inr ⟨by norm_num [z, t], by norm_num [z, t]⟩⟩, rfl⟩

end Cube

open CategoryTheory

noncomputable section

namespace Cube

variable {d : ℕ}

private def cutBelow : C(I, I) where
  toFun t := ⟨min (t : ℝ) (1 / 2), ⟨le_min t.property.1 (by norm_num),
    (min_le_left _ _).trans t.property.2⟩⟩
  continuous_toFun := (continuous_subtype_val.min continuous_const).subtype_mk _

private def cutAbove : C(I, I) where
  toFun t := ⟨max (t : ℝ) (1 / 4), ⟨t.property.1.trans (le_max_left _ _),
    max_le t.property.2 (by norm_num)⟩⟩
  continuous_toFun := (continuous_subtype_val.max continuous_const).subtype_mk _

private def updateCoordinate (i : Fin d) (f : C(I, I)) :
    C((boundaryPair.{u} d).fst, (boundaryPair.{u} d).fst) :=
  ⟨fun z => ULift.up (Function.update z.down i (f (z.down i))),
    continuous_uliftUp.comp (continuous_uliftDown.update i
      (f.continuous.comp ((continuous_apply i).comp continuous_uliftDown)))⟩

private theorem updateCoordinate_eq {i : Fin d} {f : C(I, I)} {z : (boundaryPair.{u} d).fst}
    (h : f (z.down i) = z.down i) : updateCoordinate i f z = z := by
  change ULift.up (Function.update z.down i (f (z.down i))) = z
  rw [h, Function.update_eq_self]
  rfl

private theorem cutBelow_slab {i : Fin d} {z : (boundaryPair.{u} d).fst}
    (hz : (1 / 4 : ℝ) ≤ z.down i) :
    updateCoordinate i cutBelow z ∈ Set.range (slabPair.{u} i).map := by
  refine ⟨⟨_, Or.inr ?_⟩, rfl⟩
  change (1 / 4 : ℝ) ≤ Function.update z.down i (cutBelow (z.down i)) i ∧
    (Function.update z.down i (cutBelow (z.down i)) i : ℝ) ≤ 1 / 2
  rw [Function.update_self]
  exact ⟨le_min hz (by norm_num), min_le_right _ _⟩

private theorem cutAbove_slab {i : Fin d} {z : (boundaryPair.{u} d).fst}
    (hz : (z.down i : ℝ) ≤ 1 / 2) :
    updateCoordinate i cutAbove z ∈ Set.range (slabPair.{u} i).map := by
  refine ⟨⟨_, Or.inr ?_⟩, rfl⟩
  change (1 / 4 : ℝ) ≤ Function.update z.down i (cutAbove (z.down i)) i ∧
    (Function.update z.down i (cutAbove (z.down i)) i : ℝ) ≤ 1 / 2
  rw [Function.update_self]
  exact ⟨le_max_right _ _, max_le hz (by norm_num)⟩

private theorem updateCoordinate_boundary_of_ne {i j : Fin d} {f : C(I, I)}
    {z : (boundaryPair.{u} d).fst} (hji : j ≠ i) (hj : z.down j = 0 ∨ z.down j = 1) :
    (updateCoordinate i f z).down ∈ boundary (Fin d) := by
  refine ⟨j, ?_⟩
  change Function.update z.down i (f (z.down i)) j = 0 ∨
    Function.update z.down i (f (z.down i)) j = 1
  rwa [Function.update_of_ne hji]

/-- Clamp at one half to map the upper enlargement back to the middle pair. -/
def upperToSlab (i : Fin d) : upperSlabPair.{u} i ⟶ slabPair.{u} i := by
  let φ := updateCoordinate i cutBelow
  have hφ : ∀ z : (upperSlabPair.{u} i).snd, φ z.val ∈ Set.range (slabPair.{u} i).map := by
    intro z
    rcases z.property with h | h
    · obtain ⟨j, hj⟩ := h
      by_cases hji : j = i
      · subst j
        rcases hj with h | h
        · have e : cutBelow (z.val.down i) = z.val.down i :=
            Subtype.ext (min_eq_left (by rw [h, Set.Icc.coe_zero]; norm_num))
          exact ⟨⟨z.val, Or.inl ⟨i, Or.inl h⟩⟩, (updateCoordinate_eq e).symm⟩
        · exact cutBelow_slab (by rw [h, Set.Icc.coe_one]; norm_num)
      · exact ⟨⟨_, Or.inl (updateCoordinate_boundary_of_ne hji hj)⟩, rfl⟩
    · exact cutBelow_slab h
  exact TopPair.ofHom (TopCat.ofHom φ)
    (TopCat.ofHom ((slabPair i).liftContinuousMap
      (φ.comp ⟨Subtype.val, continuous_subtype_val⟩) hφ))
    (by apply TopCat.hom_ext; apply ContinuousMap.ext; intro z
        exact TopPair.map_liftContinuousMap_apply (slabPair i) _ hφ z)

/-- Clamp at one quarter to map the lower enlargement back to the middle pair. -/
def lowerToSlab (i : Fin d) : lowerSlabPair.{u} i ⟶ slabPair.{u} i := by
  let φ := updateCoordinate i cutAbove
  have hφ : ∀ z : (lowerSlabPair.{u} i).snd, φ z.val ∈ Set.range (slabPair.{u} i).map := by
    intro z
    rcases z.property with h | h
    · obtain ⟨j, hj⟩ := h
      by_cases hji : j = i
      · subst j
        rcases hj with h | h
        · exact cutAbove_slab (by rw [h, Set.Icc.coe_zero]; norm_num)
        · have e : cutAbove (z.val.down i) = z.val.down i :=
            Subtype.ext (max_eq_left (by rw [h, Set.Icc.coe_one]; norm_num))
          exact ⟨⟨z.val, Or.inl ⟨i, Or.inr h⟩⟩, (updateCoordinate_eq e).symm⟩
      · exact ⟨⟨_, Or.inl (updateCoordinate_boundary_of_ne hji hj)⟩, rfl⟩
    · exact cutAbove_slab h
  exact TopPair.ofHom (TopCat.ofHom φ)
    (TopCat.ofHom ((slabPair i).liftContinuousMap
      (φ.comp ⟨Subtype.val, continuous_subtype_val⟩) hφ))
    (by apply TopCat.hom_ext; apply ContinuousMap.ext; intro z
        exact TopPair.map_liftContinuousMap_apply (slabPair i) _ hφ z)

theorem upperToSlab_fst_eq_of_le (i : Fin d) (z : (boundaryPair.{u} d).fst)
    (h : (z.down i : ℝ) ≤ 1 / 2) : TopPair.Hom.fst (upperToSlab i) z = z :=
  updateCoordinate_eq (Subtype.ext (min_eq_left h))

theorem lowerToSlab_fst_eq_of_le (i : Fin d) (z : (boundaryPair.{u} d).fst)
    (h : (1 / 4 : ℝ) ≤ z.down i) : TopPair.Hom.fst (lowerToSlab i) z = z :=
  updateCoordinate_eq (Subtype.ext (max_eq_left h))

theorem upperToSlab_fst_mem_slab (i : Fin d) (z : (boundaryPair.{u} d).fst)
    (h : (1 / 4 : ℝ) ≤ z.down i) :
    TopPair.Hom.fst (upperToSlab i) z ∈ Set.range (slabPair.{u} i).map :=
  cutBelow_slab h

theorem lowerToSlab_fst_mem_slab (i : Fin d) (z : (boundaryPair.{u} d).fst)
    (h : (z.down i : ℝ) ≤ 1 / 2) :
    TopPair.Hom.fst (lowerToSlab i) z ∈ Set.range (slabPair.{u} i).map :=
  cutAbove_slab h

end Cube

namespace Cube

/-- The upper clamp moves the point at three quarters to the middle slab. -/
example :
    let z : (boundaryPair.{0} 1).fst :=
      ULift.up (fun _ => (⟨3 / 4, by constructor <;> norm_num⟩ : I))
    (TopPair.Hom.fst (upperToSlab (0 : Fin 1)) z).down 0 ≠ z.down 0 := by
  intro z h
  have h' := congrArg Subtype.val h
  change (Function.update z.down 0 (cutBelow (z.down 0)) 0 : ℝ) = z.down 0 at h'
  rw [Function.update_self] at h'
  change min (3 / 4 : ℝ) (1 / 2) = 3 / 4 at h'
  rw [min_eq_right (by norm_num)] at h'
  norm_num at h'

end Cube

open TopPair (cubicalChainComplexMap cubicalChainOfCube)
open CategoryTheory Limits HomologicalComplex

namespace Cube

variable {d : ℕ} (R : Type u) [Ring R]

private abbrev cutUpper (i : Fin d) : slabPair.{u} i ⟶ slabPair.{u} i :=
  slabToUpper i ≫ upperToSlab i

private abbrev cutLower (i : Fin d) : slabPair.{u} i ⟶ slabPair.{u} i :=
  slabToLower i ≫ lowerToSlab i

private theorem cutUpper_fst (i : Fin d) (z : (boundaryPair.{u} d).fst) :
    TopPair.Hom.fst (cutUpper i) z = TopPair.Hom.fst (upperToSlab i) z := by
  rfl

private theorem cutLower_fst (i : Fin d) (z : (boundaryPair.{u} d).fst) :
    TopPair.Hom.fst (cutLower i) z = TopPair.Hom.fst (lowerToSlab i) z := by
  rfl

/-- A cube in either strip equals the sum of its two projection-and-clamp images in the
relative cubical chain group of the middle slab. -/
theorem cubicalChain_split_of_small (i : Fin d) {n : ℕ}
    (c : SingularCube (slabPair.{u} i).fst n)
    (hc : (∀ t, (c t).down i ≤ (1 / 2 : ℝ)) ∨ (∀ t, (1 / 4 : ℝ) ≤ (c t).down i)) :
    (cubicalChainComplexMap R (slabToUpper i ≫ upperToSlab i)).f n
        (cubicalChainOfCube (P := slabPair i) R c) +
      (cubicalChainComplexMap R (slabToLower i ≫ lowerToSlab i)).f n
        (cubicalChainOfCube (P := slabPair i) R c) =
        cubicalChainOfCube (P := slabPair i) R c := by
  rw [TopPair.cubicalChainComplexMap_ofCube R (cutUpper i) c,
    TopPair.cubicalChainComplexMap_ofCube R (cutLower i) c]
  rcases hc with h | h
  · have h₁ : (TopPair.Hom.fst (cutUpper i)).hom.comp c = c := by
      ext t
      exact (cutUpper_fst i (c t)).trans (upperToSlab_fst_eq_of_le i (c t) (h t))
    have h₂ : cubicalChainOfCube (P := slabPair i) R
        ((TopPair.Hom.fst (cutLower i)).hom.comp c) = 0 := by
      apply TopPair.cubicalChainOfCube_eq_zero_of_range
      rintro _ ⟨t, rfl⟩
      change TopPair.Hom.fst (cutLower i) (c t) ∈ _
      exact (cutLower_fst i (c t)).symm ▸ lowerToSlab_fst_mem_slab i (c t) (h t)
    rw [h₁, h₂, add_zero]
  · have h₁ : cubicalChainOfCube (P := slabPair i) R
        ((TopPair.Hom.fst (cutUpper i)).hom.comp c) = 0 := by
      apply TopPair.cubicalChainOfCube_eq_zero_of_range
      rintro _ ⟨t, rfl⟩
      change TopPair.Hom.fst (cutUpper i) (c t) ∈ _
      exact (cutUpper_fst i (c t)).symm ▸ upperToSlab_fst_mem_slab i (c t) (h t)
    have h₂ : (TopPair.Hom.fst (cutLower i)).hom.comp c = c := by
      ext t
      exact (cutLower_fst i (c t)).trans (lowerToSlab_fst_eq_of_le i (c t) (h t))
    rw [h₁, h₂, zero_add]

private theorem eventually_small_cells (i : Fin d) {n : ℕ}
    (c : SingularCube (slabPair.{u} i).fst n) :
    ∃ N : ℕ, ∀ m ≥ N, ∀ p : Fin n → Fin (m + 1),
      (∀ t, (c (CubicalGrid.cell p t)).down i ≤ (1 / 2 : ℝ)) ∨
        (∀ t, (1 / 4 : ℝ) ≤ (c (CubicalGrid.cell p t)).down i) := by
  let f : (Fin n → I) → ℝ := fun z => (c z).down i
  have hf : Continuous f :=
    continuous_subtype_val.comp ((continuous_apply i).comp (continuous_uliftDown.comp c.continuous))
  obtain ⟨δ, hδ, hcont⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous hf) (1 / 8) (by norm_num)
  obtain ⟨N, hN⟩ := exists_nat_one_div_lt hδ
  refine ⟨N, fun m hm p => ?_⟩
  have hm' : (1 : ℝ) / (m + 1) < δ :=
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hm)).trans_lt hN
  let z : Fin n → I := CubicalGrid.cell p (fun _ => 0)
  have hc (t : Fin n → I) : |f (CubicalGrid.cell p t) - f z| < 1 / 8 := by
    rw [← Real.dist_eq]
    exact hcont ((CubicalGrid.dist_cell_le p t _).trans_lt hm')
  rcases le_or_gt (f z) (3 / 8) with hz | hz
  · exact Or.inl fun t => by change f (CubicalGrid.cell p t) ≤ _; linarith [(abs_lt.1 (hc t)).2]
  · exact Or.inr fun t => by change _ ≤ f (CubicalGrid.cell p t); linarith [(abs_lt.1 (hc t)).1]

/-- After sufficiently fine grid subdivision, the relative projection of an ambient chain
equals the sum of its two projection-and-clamp images. -/
theorem cubicalChain_split_of_subdivision (i : Fin d) {n : ℕ}
    (a : NormalizedCubicalChain (slabPair.{u} i).fst R n) :
    ∃ N : ℕ, ∀ m ≥ N,
      let x := ((slabPair i).cubicalChainComplexπ R).f n (CubicalGrid.subdivide R m n a)
      (cubicalChainComplexMap R (slabToUpper i ≫ upperToSlab i)).f n x +
        (cubicalChainComplexMap R (slabToLower i ≫ lowerToSlab i)).f n x = x := by
  let P := slabPair.{u} i
  let π : NormalizedCubicalChain (slabPair.{u} i).fst R n →ₗ[R] (P.cubicalChainComplex R).X n :=
    ((P.cubicalChainComplexπ R).f n).hom
  let f := ((cubicalChainComplexMap R (cutUpper i)).f n).hom
  let g := ((cubicalChainComplexMap R (cutLower i)).f n).hom
  change ∃ N : ℕ, ∀ m ≥ N,
    f (π (CubicalGrid.subdivide R m n a)) + g (π (CubicalGrid.subdivide R m n a)) =
      π (CubicalGrid.subdivide R m n a)
  induction a using NormalizedCubicalChain.induction_on with
  | zero => exact ⟨0, fun _ _ => by simp only [map_zero, add_zero]⟩
  | add a b ha hb =>
    obtain ⟨Na, ha⟩ := ha
    obtain ⟨Nb, hb⟩ := hb
    refine ⟨max Na Nb, fun m hm => ?_⟩
    simp only [map_add]
    rw [add_add_add_comm, ha m ((le_max_left _ _).trans hm), hb m ((le_max_right _ _).trans hm)]
  | smul r a ha =>
    obtain ⟨N, h⟩ := ha
    refine ⟨N, fun m hm => ?_⟩
    simp only [map_smul, ← smul_add, h m hm]
  | ofCube c =>
    obtain ⟨N, h⟩ := eventually_small_cells i c
    refine ⟨N, fun m hm => ?_⟩
    simp only [CubicalGrid.subdivide_ofCube, map_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun p _ => cubicalChain_split_of_small R i (c.comp (CubicalGrid.cell p)) (h m hm p)

private theorem cut_homology_split (i : Fin d)
    (x : ((slabPair.{u} i).cubicalChainComplex R).homology d) :
    homologyMap (cubicalChainComplexMap R (cutUpper i)) d x +
      homologyMap (cubicalChainComplexMap R (cutLower i)) d x = x := by
  let P := slabPair.{u} i
  let K := P.cubicalChainComplex R
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (K.homologyπ d)).1 inferInstance x
  obtain ⟨a, ha⟩ := P.surjective_cubicalChainComplexπ R d (K.iCycles d z)
  obtain ⟨m, hm⟩ := cubicalChain_split_of_subdivision R i a
  let s := CubicalGrid.relativeSubdivision R m P
  let w := cyclesMap s d z
  have cycles_apply (f : K ⟶ K) (y : K.cycles d) :
      K.iCycles d (cyclesMap f d y) = f.f d (K.iCycles d y) :=
    congrArg (fun g : K.cycles d ⟶ K.X d => g y) (cyclesMap_i f d)
  have homology_apply (f : K ⟶ K) (y : K.cycles d) :
      homologyMap f d (K.homologyπ d y) = K.homologyπ d (cyclesMap f d y) :=
    congrArg (fun g : K.cycles d ⟶ K.homology d => g y)
      (homologyπ_naturality f d)
  have hw : K.iCycles d w =
      (P.cubicalChainComplexπ R).f d (CubicalGrid.subdivide R m d a) := by
    change K.iCycles d (cyclesMap s d z) = _
    rw [cycles_apply, ← ha]
    exact CubicalGrid.relativeSubdivision_π_apply R m P a
  have hz : K.homologyπ d w = K.homologyπ d z := by
    change K.homologyπ d (cyclesMap s d z) = _
    rw [← homology_apply, CubicalGrid.homologyMap_relativeSubdivision R m P d]
    rfl
  rw [← hz, homology_apply, homology_apply, ← map_add]
  apply congrArg (K.homologyπ d)
  apply (ModuleCat.mono_iff_injective (K.iCycles d)).1 inferInstance
  rw [map_add, cycles_apply (cubicalChainComplexMap R (cutUpper i)) w,
    cycles_apply (cubicalChainComplexMap R (cutLower i)) w, hw]
  exact hm m le_rfl

/-- The two literal slab maps jointly detect cubical homology in the dimension of the cube. -/
theorem cubicalSlab_jointly_injective (i : Fin d) :
    Function.Injective (fun x : ((slabPair.{u} i).cubicalChainComplex R).homology d =>
      (homologyMap (cubicalChainComplexMap R (slabToUpper i)) d x,
       homologyMap (cubicalChainComplexMap R (slabToLower i)) d x)) := by
  intro x y h
  rw [← cut_homology_split R i x, ← cut_homology_split R i y]
  have map_comp {P Q T : TopPair.{u}} (f : P ⟶ Q) (g : Q ⟶ T) :
      cubicalChainComplexMap R (f ≫ g) =
        cubicalChainComplexMap R f ≫ cubicalChainComplexMap R g :=
    (TopPair.cubicalChainComplexFunctor R).map_comp f g
  simp only [cutUpper, cutLower, map_comp, homologyMap_comp, ModuleCat.comp_apply]
  have hu := congrArg Prod.fst h
  have hl := congrArg Prod.snd h
  dsimp only at hu hl
  rw [hu, hl]

end Cube

open TopPair (toSSetPair)

namespace Cube

variable {d : ℕ}

private def cubicalToIntegralHomologyIso (P : TopPair.{u}) (n : ℕ) :
    SSetPair.liftedIntToAddCommGrp.obj ((P.cubicalChainComplex (ULift.{u} ℤ)).homology n) ≅
      (toSSetPair.obj P).homology (AddCommGrpCat.of (ULift.{u} ℤ)) n :=
  SSetPair.liftedIntToAddCommGrp.mapIso (P.cubicalToSingularHomologyIso (ULift.{u} ℤ) n) ≪≫
    (SSetPair.liftedIntRelativeHomologyIso n).app (toSSetPair.obj P)

private theorem cubicalToIntegralHomology_naturality {P Q : TopPair.{u}} (f : P ⟶ Q) (n : ℕ) :
    SSetPair.liftedIntToAddCommGrp.map
      (homologyMap (cubicalChainComplexMap (ULift.{u} ℤ) f) n) ≫
        (cubicalToIntegralHomologyIso Q n).hom =
      (cubicalToIntegralHomologyIso P n).hom ≫
        SSetPair.homologyMap (toSSetPair.map f) (AddCommGrpCat.of (ULift.{u} ℤ)) n := by
  let F := SSetPair.liftedIntToAddCommGrp.{u}
  let e := SSetPair.liftedIntRelativeHomologyIso.{u} n
  have h := e.hom.naturality (toSSetPair.map f)
  change F.map (SSetPair.homologyMap (toSSetPair.map f) (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ)) n) ≫
      e.hom.app (toSSetPair.obj Q) =
    e.hom.app (toSSetPair.obj P) ≫
      SSetPair.homologyMap (toSSetPair.map f) (AddCommGrpCat.of (ULift.{u} ℤ)) n at h
  change F.map (homologyMap (cubicalChainComplexMap (ULift.{u} ℤ) f) n) ≫
      (F.map (Q.cubicalToSingularHomologyIso (ULift.{u} ℤ) n).hom ≫ e.hom.app (toSSetPair.obj Q)) =
    (F.map (P.cubicalToSingularHomologyIso (ULift.{u} ℤ) n).hom ≫ e.hom.app (toSSetPair.obj P)) ≫ _
  rw [← Category.assoc, ← F.map_comp, TopPair.cubicalToSingularHomology_naturality,
    F.map_comp, Category.assoc, h, Category.assoc]

private theorem cubicalToIntegralHomology_apply {P Q : TopPair.{u}} (f : P ⟶ Q) (n : ℕ)
    (x : (P.cubicalChainComplex (ULift.{u} ℤ)).homology n) :
    (cubicalToIntegralHomologyIso Q n).hom
        (homologyMap (cubicalChainComplexMap (ULift.{u} ℤ) f) n x) =
      SSetPair.homologyMap (toSSetPair.map f) (AddCommGrpCat.of (ULift.{u} ℤ)) n
        ((cubicalToIntegralHomologyIso P n).hom x) :=
  congrArg (fun g : SSetPair.liftedIntToAddCommGrp.obj
    ((P.cubicalChainComplex (ULift.{u} ℤ)).homology n) ⟶
      (toSSetPair.obj Q).homology (AddCommGrpCat.of (ULift.{u} ℤ)) n => g x)
    (cubicalToIntegralHomology_naturality f n)

/-- The two literal slab maps jointly detect singular homology with lifted integral coefficients. -/
theorem slab_jointly_injective (i : Fin d) :
    Function.Injective
      (fun x : (toSSetPair.obj (slabPair.{u} i)).homology
          (C := AddCommGrpCat.{u}) (AddCommGrpCat.of (ULift.{u} ℤ)) d =>
        (SSetPair.homologyMap (toSSetPair.map (slabToUpper i))
            (AddCommGrpCat.of (ULift.{u} ℤ)) d x,
         SSetPair.homologyMap (toSSetPair.map (slabToLower i))
            (AddCommGrpCat.of (ULift.{u} ℤ)) d x)) := by
  let e := (cubicalToIntegralHomologyIso (slabPair.{u} i) d).hom
  intro x y h
  obtain ⟨x', rfl⟩ := (ConcreteCategory.bijective_of_isIso e).2 x
  obtain ⟨y', rfl⟩ := (ConcreteCategory.bijective_of_isIso e).2 y
  apply congrArg e
  apply cubicalSlab_jointly_injective (ULift.{u} ℤ) i
  apply Prod.ext
  · apply (ConcreteCategory.bijective_of_isIso
      (cubicalToIntegralHomologyIso (upperSlabPair.{u} i) d).hom).1
    rw [cubicalToIntegralHomology_apply (slabToUpper i) d x',
      cubicalToIntegralHomology_apply (slabToUpper i) d y']
    exact congrArg Prod.fst h
  · apply (ConcreteCategory.bijective_of_isIso
      (cubicalToIntegralHomologyIso (lowerSlabPair.{u} i) d).hom).1
    rw [cubicalToIntegralHomology_apply (slabToLower i) d x',
      cubicalToIntegralHomology_apply (slabToLower i) d y']
    exact congrArg Prod.snd h

end Cube
