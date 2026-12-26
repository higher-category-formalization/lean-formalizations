module

public import LeanFormalizations.Topology.RelativeHurewicz
import LeanFormalizations.Topology.RelativeCubeCompression
import LeanFormalizations.Topology.RelativeCubePinch
import LeanFormalizations.Topology.RelativeCubeSlabExcision
import LeanFormalizations.Topology.RelativeCubicalComparison
import LeanFormalizations.Topology.RelativeCubicalCompressionChains
import LeanFormalizations.Topology.RelativeSingularCoefficientComparison
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Zero

/-!
# The relative Hurewicz theorem

For a based topological pair with path-connected subspace meeting every ambient path component,
triviality of the relative homotopy sets below degree `n + 2` gives vanishing of lower relative
integral singular homology and surjectivity of the relative cube class map in degree `n + 2`.

Coherent cubical compression gives the vanishing and the generators. The natural comparison sends
each generating cube to a class determined by its actual map of pairs. Normalizing that map into
a based cube and using the pinch identity gives a single based representative for every class.
-/

public section

open CategoryTheory Limits
open scoped unitInterval Topology

universe u

namespace BasedTopPair

open TopPair (toSSetPair)

private noncomputable def fullBoundaryPairMap {P : TopPair.{u}} {d : ℕ}
    (c : C(I^(Fin d), P.fst))
    (hc : Set.MapsTo c (Cube.boundary (Fin d)) (Set.range P.map)) :
    Cube.boundaryPair.{u} d ⟶ P := by
  let f : C((Cube.boundaryPair.{u} d).fst, P.fst) :=
    c.comp ⟨ULift.down, continuous_uliftDown⟩
  let i := (Cube.boundaryPair.{u} d).map
  have hf (z : (Cube.boundaryPair.{u} d).snd) : f (i z) ∈ Set.range P.map :=
    hc z.property
  refine TopPair.ofHom (TopCat.ofHom f)
    (TopCat.ofHom (P.liftContinuousMap (f.comp i.hom) hf)) ?_
  ext z
  exact P.map_liftContinuousMap_apply _ _ z

private theorem fullBoundaryPairMap_fst_comp_up {P : TopPair.{u}} {d : ℕ}
    (c : C(I^(Fin d), P.fst))
    (hc : Set.MapsTo c (Cube.boundary (Fin d)) (Set.range P.map)) :
    (TopPair.Hom.fst (fullBoundaryPairMap c hc)).hom.comp
      (⟨ULift.up, continuous_uliftUp⟩ : C(I^(Fin d), (Cube.boundaryPair.{u} d).fst)) = c := by
  ext z
  rfl

/-- An arbitrary class of the oriented cube pair maps into the integer multiples of
actual based relative cube classes when the subspace is path connected. -/
private theorem normalizedPairMapImage
    (X : BasedTopPair.{u}) [PathConnectedSpace X.pair.snd] (n : ℕ)
    (orientation : AddCommGrpCat.of (ULift.{u} ℤ) ≅
      (TopPair.toSSetPair.obj (Cube.boundaryPair.{u} (n + 2))).homology
        (AddCommGrpCat.of (ULift.{u} ℤ)) (n + 2))
    (q : Cube.boundaryPair.{u} (n + 2) ⟶ X.pair)
    (z : (TopPair.toSSetPair.obj (Cube.boundaryPair.{u} (n + 2))).homology
      (C := AddCommGrpCat.{u}) (AddCommGrpCat.of (ULift.{u} ℤ)) (n + 2)) :
    ∃ p : RelGenLoop (Fin (n + 1)) X, ∃ k : ℤ,
      k • RelHomotopySet.integralHomologyClass (orientation.hom (ULift.up 1))
          (RelHomotopySet.mk p) =
        SSetPair.homologyMap (C := AddCommGrpCat.{u}) (TopPair.toSSetPair.map q)
          (AddCommGrpCat.of (ULift.{u} ℤ)) (n + 2) z := by
  obtain ⟨p, h⟩ := Cube.exists_homotopic_relGenLoop (X := X) (n := n + 1) q
  exact ⟨p, RelHomotopySet.exists_zsmul_integralHomologyClass_mk_eq_of_homotopic
    orientation p (h.map TopPair.Homotopy.symm) z⟩

private noncomputable def comparisonInAddCommGrp (P : TopPair.{u}) (m : ℕ) :
    SSetPair.liftedIntToAddCommGrp.{u}.obj ((P.cubicalChainComplex (ULift.{u} ℤ)).homology m) ≅
      (toSSetPair.obj P).homology (AddCommGrpCat.of (ULift.{u} ℤ)) m :=
  SSetPair.liftedIntToAddCommGrp.{u}.mapIso (P.cubicalToSingularHomologyIso (ULift.{u} ℤ) m) ≪≫
    (SSetPair.liftedIntRelativeHomologyIso.{u} m).app (toSSetPair.obj P)

/-- Transfer lower cubical vanishing to the lifted integral singular groups of the same pair. -/
theorem isZero_integralRelativeHomology_below (X : BasedTopPair.{u}) [PathConnectedSpace X.pair.snd]
    (n : ℕ) (h₀ : ∀ x : X.pair.fst, ∃ a : X.pair.snd, Joined (X.pair.map a) x)
    (hLower : ∀ k : ℕ, k + 1 < n + 2 → Subsingleton (RelHomotopySet (Fin k) X)) :
    ∀ m : ℕ, m < n + 2 →
      IsZero ((toSSetPair.obj X.pair).homology (AddCommGrpCat.of (ULift.{u} ℤ)) m) := by
  intro m hm
  have hc := (X.cubicalHomology_compression (ULift.{u} ℤ) h₀ hLower).1 m hm
  exact (SSetPair.liftedIntToAddCommGrp.{u}.map_isZero hc).of_iso
    (comparisonInAddCommGrp X.pair m).symm

/-- A generating full-boundary cubical class compares to an integer multiple of an
actual based cube class at the chosen orientation. -/
private theorem comparedFullBoundaryCubeClass (X : BasedTopPair.{u}) [PathConnectedSpace X.pair.snd]
    (n : ℕ)
    (orientation : AddCommGrpCat.of (ULift.{u} ℤ) ≅
      (toSSetPair.obj (Cube.boundaryPair.{u} (n + 2))).homology
        (AddCommGrpCat.of (ULift.{u} ℤ)) (n + 2))
    {v : (X.pair.cubicalChainComplex (ULift.{u} ℤ)).homology (n + 2)}
    (hv : v ∈ X.pair.fullBoundaryCubeClasses (ULift.{u} ℤ) (n + 2)) :
    ∃ p : RelGenLoop (Fin (n + 1)) X, ∃ k : ℤ,
      k • RelHomotopySet.integralHomologyClass (orientation.hom (ULift.up 1))
          (RelHomotopySet.mk p) = (comparisonInAddCommGrp X.pair (n + 2)).hom v := by
  let R := ULift.{u} ℤ
  let P := X.pair
  let H := (SSetPair.liftedIntRelativeHomologyIso.{u} (n + 2))
  obtain ⟨c, hc, z, hz, rfl⟩ := hv
  let q := fullBoundaryPairMap c hc
  have hcycle : z = TopPair.cubicalCycleOfPairCube R q 1 := by
    apply (ModuleCat.mono_iff_injective ((P.cubicalChainComplex R).iCycles (n + 2))).mp inferInstance
    rw [hz, TopPair.iCycles_cubicalCycleOfPairCube_apply_one]
    change _ = TopPair.cubicalChainOfCube (P := P) R
      ((TopPair.Hom.fst q).hom.comp ⟨ULift.up, continuous_uliftUp⟩)
    rw [fullBoundaryPairMap_fst_comp_up]
  let w := Cube.comparisonClass R (n + 1) 1
  have hcompare :
      (P.cubicalToSingularHomologyIso R (n + 2)).hom
          ((P.cubicalChainComplex R).homologyπ (n + 2) z) =
        SSetPair.homologyMap (C := ModuleCat.{u} R) (toSSetPair.map q) (ModuleCat.of R R) (n + 2) w := by
    rw [hcycle]
    exact ConcreteCategory.congr_hom (TopPair.compare_cubicalCycleOfPairCube R q) (1 : R)
  have he :=
    ConcreteCategory.congr_hom (H.hom.naturality (toSSetPair.map q)) w
  change (H.app (toSSetPair.obj P)).hom
      (SSetPair.homologyMap (C := ModuleCat.{u} R) (toSSetPair.map q) (ModuleCat.of R R) (n + 2) w) =
    SSetPair.homologyMap (C := AddCommGrpCat.{u}) (toSSetPair.map q)
      (AddCommGrpCat.of (ULift.{u} ℤ)) (n + 2)
      ((H.app (toSSetPair.obj (Cube.boundaryPair.{u} (n + 2)))).hom w) at he
  obtain ⟨p, k, hk⟩ := normalizedPairMapImage X n orientation q
    ((H.app (toSSetPair.obj (Cube.boundaryPair.{u} (n + 2)))).hom w)
  refine ⟨p, k, hk.trans ?_⟩
  rw [← he]
  change _ = (H.app (toSSetPair.obj P)).hom
    ((P.cubicalToSingularHomologyIso R (n + 2)).hom
      ((P.cubicalChainComplex R).homologyπ (n + 2) z))
  rw [hcompare]

/-- The singular classes of actual based cubes span the first possible nonzero group. -/
private theorem singularSpan (X : BasedTopPair.{u}) [PathConnectedSpace X.pair.snd]
    (n : ℕ) (h₀ : ∀ x : X.pair.fst, ∃ a : X.pair.snd, Joined (X.pair.map a) x)
    (hLower : ∀ k : ℕ, k + 1 < n + 2 → Subsingleton (RelHomotopySet (Fin k) X))
    (orientation : AddCommGrpCat.of (ULift.{u} ℤ) ≅
      (toSSetPair.obj (Cube.boundaryPair.{u} (n + 2))).homology
        (AddCommGrpCat.of (ULift.{u} ℤ)) (n + 2)) :
    Submodule.span ℤ (Set.range (fun p : RelGenLoop (Fin (n + 1)) X =>
      RelHomotopySet.integralHomologyClass (orientation.hom (ULift.up 1)) (RelHomotopySet.mk p))) = ⊤ := by
  let R := ULift.{u} ℤ
  let K := (X.pair.cubicalChainComplex R).homology (n + 2)
  let G := (toSSetPair.obj X.pair).homology (AddCommGrpCat.of (ULift.{u} ℤ)) (n + 2)
  let S : Submodule ℤ G := Submodule.span ℤ (Set.range (fun p : RelGenLoop (Fin (n + 1)) X =>
    RelHomotopySet.integralHomologyClass (orientation.hom (ULift.up 1)) (RelHomotopySet.mk p)))
  change S = ⊤
  let e := comparisonInAddCommGrp X.pair (n + 2)
  let f : K →+ G := e.hom.hom
  let T : Submodule R K :=
    { carrier := {v | f v ∈ S}
      zero_mem' := by
        change f 0 ∈ S
        rw [map_zero]
        exact S.zero_mem
      add_mem' := by
        intro a b ha hb
        change f (a + b) ∈ S
        rw [map_add]
        exact S.add_mem ha hb
      smul_mem' := by
        intro r v hv
        simp only [Set.mem_ofPred_eq] at hv ⊢
        have hr : (r.down : R) = r := by cases r; rfl
        rw [← hr, Int.cast_smul_eq_zsmul, map_zsmul]
        exact S.smul_mem r.down hv }
  have hle : Submodule.span R (X.pair.fullBoundaryCubeClasses R (n + 2)) ≤ T := by
    refine Submodule.span_le.mpr (fun v hv => ?_)
    obtain ⟨p, k, hk⟩ := comparedFullBoundaryCubeClass X n orientation hv
    change f v ∈ S
    rw [show f v = k • RelHomotopySet.integralHomologyClass
      (orientation.hom (ULift.up 1)) (RelHomotopySet.mk p) from hk.symm]
    exact S.smul_mem k (Submodule.subset_span ⟨p, rfl⟩)
  have hg := (X.cubicalHomology_compression R h₀ hLower).2 (n + 1) (Nat.lt_succ_self (n + 1))
  apply top_unique
  intro y _
  have hf : Function.Surjective f :=
    (AddCommGrpCat.epi_iff_surjective e.hom).mp inferInstance
  obtain ⟨v, hv⟩ := hf y
  rw [← hv]
  have hvT : v ∈ T := hle (by rw [hg]; exact Submodule.mem_top)
  exact hvT

/-- In the first possible nonzero degree, every integral relative singular homology class is the
class of a based relative cube. The lower integral relative singular homology groups vanish. -/
theorem relativeHurewicz (X : BasedTopPair.{u}) [PathConnectedSpace X.pair.snd]
    (n : ℕ) (h₀ : ∀ x : X.pair.fst, ∃ a : X.pair.snd, Joined (X.pair.map a) x)
    (hLower : ∀ k : ℕ, k + 1 < n + 2 → Subsingleton (RelHomotopySet (Fin k) X))
    (orientation : AddCommGrpCat.of (ULift.{u} ℤ) ≅
      (toSSetPair.obj (Cube.boundaryPair.{u} (n + 2))).homology
        (AddCommGrpCat.of (ULift.{u} ℤ)) (n + 2)) :
    (∀ m : ℕ, m < n + 2 →
      IsZero ((toSSetPair.obj X.pair).homology (AddCommGrpCat.of (ULift.{u} ℤ)) m)) ∧
    Function.Surjective (RelHomotopySet.integralHomologyClass
      (X := X) (n := n + 1) (orientation.hom (ULift.up 1))) := by
  refine ⟨X.isZero_integralRelativeHomology_below n h₀ hLower, ?_⟩
  have hs := singularSpan X n h₀ hLower orientation
  let z := orientation.hom (ULift.up 1)
  let i : Fin (n + 2) := (0 : Fin (n + 1)).succ
  have hp := Cube.integralPinchClass_of_jointly_injective i (Cube.slab_jointly_injective i) z
  intro y
  obtain ⟨p, hpy⟩ := RelHomotopySet.exists_mk_integralHomologyClass_eq_of_pinch_of_cycles_mem_span
    (X := X) z hp (fun c => by rw [hs]; simp) y
  exact ⟨RelHomotopySet.mk p, hpy⟩

end BasedTopPair
