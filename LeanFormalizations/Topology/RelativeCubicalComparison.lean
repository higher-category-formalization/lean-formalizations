/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 as described in LICENSES/TauCeti-Apache-2.0.txt.
Authors: The Tau Ceti contributors

Adapted from Tau Ceti, Singular/Cubical/Comparison/Relative/{Basic,CubePair}.lean,
revision aa3cfad1274c06cff25f2b58848498b3c3f68d0f.
-/
module

public import LeanFormalizations.Topology.CubicalSingularComparison
public import LeanFormalizations.Topology.RelativeCubeHomologyClass
import Mathlib.Algebra.Homology.HomologySequenceLemmas

/-!
# Relative cubical and simplicial singular chain comparison

Naturality on the actual inclusion gives a map of relative complexes.
The two short exact chain sequences make this map a quasi-isomorphism.
-/

public section

noncomputable section

open CategoryTheory Limits HomologicalComplex
open scoped unitInterval Topology

universe u

namespace TopPair

variable (R : Type u) [Ring R]

/-- The pinned simplicial singular chain functor on embedded pairs, with regular coefficients. -/
abbrev relativeSingularChains :
    TopPair.{u} ⥤ ChainComplex (ModuleCat.{u} R) ℕ :=
  toSSetPair ⋙ (SSetPair.chainComplexFunctor (ModuleCat.{u} R)).obj (ModuleCat.of R R)

private def relativeSingularπ (P : TopPair.{u}) :
    (CubicalComparison.singularChains R).obj P.fst ⟶ (relativeSingularChains R).obj P :=
  (toSSetPair.obj P).chainComplexπ (ModuleCat.of R R)

private theorem relativeSingularπ_condition (P : TopPair.{u}) :
    (CubicalComparison.singularChains R).map P.map ≫ relativeSingularπ R P = 0 :=
  (toSSetPair.obj P).chainComplex_condition (ModuleCat.of R R)

private theorem relativeSingularπ_naturality {P Q : TopPair.{u}} (f : P ⟶ Q) :
    relativeSingularπ R P ≫ (relativeSingularChains R).map f =
      (CubicalComparison.singularChains R).map (Hom.fst f) ≫ relativeSingularπ R Q :=
  (((SSetPair.chainComplexFunctorπ (ModuleCat.{u} R)).app (ModuleCat.of R R)).naturality
    (toSSetPair.map f)).symm

/-- The natural map on absolute chains descends through the inclusion of the actual subspace. -/
def cubicalToSingular (P : TopPair.{u}) :
    P.cubicalChainComplex R ⟶ (relativeSingularChains R).obj P :=
  cokernel.desc _ ((CubicalComparison.cubicalToSingular R).app P.fst ≫ relativeSingularπ R P) (by
    rw [← Category.assoc, (CubicalComparison.cubicalToSingular R).naturality,
      Category.assoc, relativeSingularπ_condition, comp_zero])

@[reassoc (attr := simp)]
theorem cubicalChainComplexπ_cubicalToSingular (P : TopPair.{u}) :
    P.cubicalChainComplexπ R ≫ P.cubicalToSingular R =
      (CubicalComparison.cubicalToSingular R).app P.fst ≫
        (toSSetPair.obj P).chainComplexπ (ModuleCat.of R R) :=
  cokernel.π_desc _ _ _

@[reassoc]
theorem cubicalToSingular_naturality {P Q : TopPair.{u}} (f : P ⟶ Q) :
    cubicalChainComplexMap R f ≫ Q.cubicalToSingular R =
      P.cubicalToSingular R ≫ (relativeSingularChains R).map f := by
  rw [← cancel_epi (P.cubicalChainComplexπ R), cubicalChainComplexπ_naturality_assoc,
    cubicalChainComplexπ_cubicalToSingular, cubicalChainComplexπ_cubicalToSingular_assoc]
  let α := CubicalComparison.cubicalToSingular R
  change (normalizedCubicalChainComplex R).map (Hom.fst f) ≫ α.app Q.fst ≫
    relativeSingularπ R Q =
      (α.app P.fst ≫ relativeSingularπ R P) ≫ (relativeSingularChains R).map f
  rw [α.naturality_assoc, Category.assoc, relativeSingularπ_naturality]

/-- The cubical-to-singular comparison, natural in strict maps of embedded pairs. -/
def cubicalToSingularNatTrans : cubicalChainComplexFunctor R ⟶ relativeSingularChains R where
  app P := P.cubicalToSingular R
  naturality _ _ f := cubicalToSingular_naturality R f

private def comparisonOfShortComplexes (P : TopPair.{u}) :
    P.cubicalChainComplexShortComplex R ⟶
      (toSSetPair.obj P).chainComplexShortComplex (ModuleCat.of R R) where
  τ₁ := (CubicalComparison.cubicalToSingular R).app P.snd
  τ₂ := (CubicalComparison.cubicalToSingular R).app P.fst
  τ₃ := P.cubicalToSingular R
  comm₁₂ := ((CubicalComparison.cubicalToSingular R).naturality P.map).symm
  comm₂₃ := (P.cubicalChainComplexπ_cubicalToSingular R).symm

/-- The comparison of relative cubical and simplicial singular chains is a quasi-isomorphism. -/
instance (P : TopPair.{u}) : QuasiIso (P.cubicalToSingular R) :=
  HomologySequence.quasiIso_τ₃ (comparisonOfShortComplexes R P)
    (P.shortExact_cubicalChainComplexShortComplex R)
    ((toSSetPair.obj P).shortExact_chainComplexShortComplex (ModuleCat.of R R))
    (inferInstanceAs (QuasiIso ((CubicalComparison.cubicalToSingular R).app P.snd)))
    (inferInstanceAs (QuasiIso ((CubicalComparison.cubicalToSingular R).app P.fst)))

/-- The isomorphism from relative cubical homology to relative singular homology. -/
def cubicalToSingularHomologyIso (P : TopPair.{u}) (n : ℕ) :
    (P.cubicalChainComplex R).homology n ≅ (toSSetPair.obj P).homology (ModuleCat.of R R) n :=
  asIso (homologyMap (P.cubicalToSingular R) n)

@[reassoc]
theorem cubicalToSingularHomology_naturality {P Q : TopPair.{u}} (f : P ⟶ Q) (n : ℕ) :
    homologyMap (cubicalChainComplexMap R f) n ≫ (Q.cubicalToSingularHomologyIso R n).hom =
      (P.cubicalToSingularHomologyIso R n).hom ≫
        SSetPair.homologyMap (toSSetPair.map f) (ModuleCat.of R R) n := by
  change homologyMap (cubicalChainComplexMap R f) n ≫ homologyMap (Q.cubicalToSingular R) n =
    homologyMap (P.cubicalToSingular R) n ≫ homologyMap ((relativeSingularChains R).map f) n
  rw [← homologyMap_comp, ← homologyMap_comp, cubicalToSingular_naturality]

end TopPair

namespace Cube

variable (R : Type u) [Ring R]

/-- Each face of the lifted identity cube has image in the full boundary. -/
theorem upCube_face_range (n : ℕ) (i : Fin (n + 1)) (t : I) (ht : t = 0 ∨ t = 1) :
    Set.range ((CubicalComparison.upCube.{u} (n + 1)).face i t) ⊆
      Set.range (boundaryPair.{u} (n + 1)).map := by
  rintro _ ⟨z, rfl⟩
  refine ⟨⟨_, i, ?_⟩, rfl⟩
  let x : Fin (n + 1) → I := i.insertNth (α := fun _ ↦ I) t z
  change x i = 0 ∨ x i = 1
  simpa only [x, Fin.insertNth_apply_same] using ht

/-- The relative cycle of the identity cube, as a morphism from the regular coefficient module. -/
def cubicalBoundaryCycle (n : ℕ) :
    ModuleCat.of R R ⟶ ((boundaryPair.{u} (n + 1)).cubicalChainComplex R).cycles (n + 1) :=
  TopPair.cubicalCycleOfCube R (P := boundaryPair.{u} (n + 1))
    (CubicalComparison.upCube (n + 1)) (upCube_face_range n)

@[simp]
theorem iCycles_cubicalBoundaryCycle_apply_one (n : ℕ) :
    (((boundaryPair.{u} (n + 1)).cubicalChainComplex R).iCycles (n + 1))
      (cubicalBoundaryCycle R n 1) =
    TopPair.cubicalChainOfCube (P := boundaryPair.{u} (n + 1)) R
      (CubicalComparison.upCube (n + 1)) :=
  TopPair.iCycles_cubicalCycleOfCube_apply_one R _ _

/-- The singular class obtained by comparing the relative identity cube. -/
def comparisonClass (n : ℕ) :
    ModuleCat.of R R ⟶ (TopPair.toSSetPair.obj (boundaryPair.{u} (n + 1))).homology
      (ModuleCat.of R R) (n + 1) :=
  cubicalBoundaryCycle R n ≫ ((boundaryPair.{u} (n + 1)).cubicalChainComplex R).homologyπ (n + 1) ≫
    ((boundaryPair.{u} (n + 1)).cubicalToSingularHomologyIso R (n + 1)).hom

end Cube

namespace TopPair

variable (R : Type u) [Ring R]

/-- The relative cycle of a cube given as a map of the full-boundary pair. -/
def cubicalCycleOfPairCube {P : TopPair.{u}} {n : ℕ}
    (f : Cube.boundaryPair.{u} (n + 1) ⟶ P) :
    ModuleCat.of R R ⟶ (P.cubicalChainComplex R).cycles (n + 1) :=
  Cube.cubicalBoundaryCycle R n ≫ cyclesMap (cubicalChainComplexMap R f) (n + 1)

@[simp]
theorem iCycles_cubicalCycleOfPairCube_apply_one {P : TopPair.{u}} {n : ℕ}
    (f : Cube.boundaryPair.{u} (n + 1) ⟶ P) :
    ((P.cubicalChainComplex R).iCycles (n + 1)) (cubicalCycleOfPairCube R f 1) =
      cubicalChainOfCube R ((Hom.fst f).hom.comp (CubicalComparison.upCube (n + 1))) := by
  rw [← ModuleCat.comp_apply, cubicalCycleOfPairCube, Category.assoc, cyclesMap_i,
    ← Category.assoc, ModuleCat.comp_apply, ModuleCat.comp_apply,
    Cube.iCycles_cubicalBoundaryCycle_apply_one]
  exact cubicalChainComplexMap_ofCube (P := Cube.boundaryPair (n + 1)) R f
    (CubicalComparison.upCube (n + 1))

/-- Comparing the cycle of a relative cube gives the singular image of the universal class under
its actual map of pairs. -/
theorem compare_cubicalCycleOfPairCube {P : TopPair.{u}} {n : ℕ}
    (f : Cube.boundaryPair.{u} (n + 1) ⟶ P) :
    cubicalCycleOfPairCube R f ≫ (P.cubicalChainComplex R).homologyπ (n + 1) ≫
      (P.cubicalToSingularHomologyIso R (n + 1)).hom =
    Cube.comparisonClass R n ≫
      SSetPair.homologyMap (toSSetPair.map f) (ModuleCat.of R R) (n + 1) := by
  simp only [cubicalCycleOfPairCube, Cube.comparisonClass, Category.assoc,
    ← homologyπ_naturality_assoc, cubicalToSingularHomology_naturality]

end TopPair

namespace RelHomotopySet

open TopPair

/-- The existing singular class map on a based representative agrees with comparison of its
relative cubical cycle when the universal identity-cube class is used. -/
theorem homologyClassMap_comparisonClass_mk (R : Type u) [Ring R]
    {X : BasedTopPair.{u}} {n : ℕ} (p : RelGenLoop (Fin n) X) :
    homologyClassMap (ModuleCat.of R R) (Cube.comparisonClass R n) (mk p) =
      cubicalCycleOfPairCube R (RelGenLoop.toCubeBoundaryPairHom p) ≫
        (X.pair.cubicalChainComplex R).homologyπ (n + 1) ≫
        (X.pair.cubicalToSingularHomologyIso R (n + 1)).hom := by
  rw [homologyClassMap_mk, compare_cubicalCycleOfPairCube]

end RelHomotopySet

end
