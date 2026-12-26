module

public import LeanFormalizations.Topology.RelativeCubicalChains
public import Mathlib.Topology.Homotopy.HomotopyGroup

import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat

/-!
# Ambient boundary witnesses for relative cubical cycles

Vanishing relative cubical homology writes a cube with full boundary in the subspace as an
ambient cubical boundary plus an included subspace chain.
-/

public section

open CategoryTheory Limits Set
open scoped Topology unitInterval

universe u

namespace TopPair

/-- In vanishing relative homology, an actual cube of the pair is an ambient boundary modulo
chains of the subspace. The relative chain is its normalized class with unit coefficient. -/
theorem exists_cubicalBoundary_add_map_of_isZero_homology (P : TopPair.{u}) {n : ℕ}
    (c : SingularCube P.fst (n + 1))
    (hc : MapsTo c (Cube.boundary (Fin (n + 1))) (range P.map))
    (hzero : IsZero ((P.cubicalChainComplex (ULift.{u} ℤ)).homology (n + 1))) :
    ∃ (w : NormalizedCubicalChain P.fst (ULift.{u} ℤ) (n + 2))
      (v : NormalizedCubicalChain P.snd (ULift.{u} ℤ) (n + 1)),
      NormalizedCubicalChain.ofCube P.fst (ULift.{u} ℤ) c =
        NormalizedCubicalChain.boundary P.fst (ULift.{u} ℤ) (n + 1) w +
          NormalizedCubicalChain.map (ULift.{u} ℤ) P.map.hom (n + 1) v := by
  let R := ULift.{u} ℤ
  let C := P.cubicalChainComplex R
  let π := P.cubicalChainComplexπ R
  let a := NormalizedCubicalChain.ofCube P.fst R c
  let z := cubicalChainOfCube R c
  have hcFaces (i : Fin (n + 1)) (t : I) (ht : t = 0 ∨ t = 1) :
      range (c.face i t) ⊆ range P.map := by
    rintro _ ⟨x, rfl⟩
    rw [SingularCube.face_apply]
    exact hc ⟨i, by simpa only [Fin.insertNth_apply_same] using ht⟩
  have hz : C.d (n + 1) n z = 0 := cubicalChainComplex_d_ofCube_eq_zero_of_faces R c hcFaces
  have hExact : C.ExactAt (n + 1) := (HomologicalComplex.exactAt_iff_isZero_homology _ _).2 hzero
  rw [HomologicalComplex.exactAt_iff' _ (n + 2) (n + 1) n (by simp) (by simp),
    ShortComplex.moduleCat_exact_iff] at hExact
  obtain ⟨q, hq⟩ := hExact z hz
  change C.d (n + 2) (n + 1) q = z at hq
  obtain ⟨w, hw⟩ := P.surjective_cubicalChainComplexπ R (n + 2) q
  let b := NormalizedCubicalChain.boundary P.fst R (n + 1) w
  have hb : (π.f (n + 1)) b = z := by
    have hComm := congrArg (fun f : ((normalizedCubicalChainComplex R).obj P.fst).X (n + 2) ⟶
      C.X (n + 1) => f.hom w) (π.comm (n + 2) (n + 1))
    change C.d (n + 2) (n + 1) ((π.f (n + 2)) w) =
      (π.f (n + 1)) (((normalizedCubicalChainComplex R).obj P.fst).d (n + 2) (n + 1) w) at hComm
    rw [hw, hq] at hComm
    have hBoundary : ((normalizedCubicalChainComplex R).obj P.fst).d (n + 2) (n + 1) w = b :=
      normalizedCubicalChainComplex_d_apply P.fst (n + 1) w
    exact (hComm.trans (congrArg ((π.f (n + 1)).hom) hBoundary)).symm
  have hKernel : (π.f (n + 1)) (a - b) = 0 := by
    let proj : NormalizedCubicalChain P.fst R (n + 1) →ₗ[R] C.X (n + 1) := (π.f (n + 1)).hom
    exact (map_sub proj a b).trans (sub_eq_zero.mpr hb.symm)
  obtain ⟨v, hv⟩ := (P.cubicalChainComplexπ_apply_eq_zero_iff R (a - b)).1 hKernel
  refine ⟨w, v, ?_⟩
  change a = b + NormalizedCubicalChain.map R P.map.hom (n + 1) v
  calc
    a = a - b + b := (sub_add_cancel a b).symm
    _ = NormalizedCubicalChain.map R P.map.hom (n + 1) v + b :=
      congrArg (fun x => x + b) hv.symm
    _ = _ := add_comm _ _

end TopPair
