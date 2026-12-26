module

public import LeanFormalizations.Topology.RelativeCubeHomologyClass
public import Mathlib.Algebra.Module.Submodule.Lattice
import Mathlib.Algebra.Category.Grp.EpiMono
import Mathlib.Tactic.NormNum

/-!
# Generation by integral relative cube classes

The orientation can be supplied as the value of a morphism from the lifted integers at
`ULift.up 1`. If the classes of individual cubes form an additive subgroup, their integer
span consists of those same individual classes. In particular, proving generation on
cycles then suffices to recover a single relative cube in each homology class.
-/

public section

open CategoryTheory
open TopPair (toSSetPair)

universe w

namespace RelHomotopySet

variable {n : ℕ} {X : BasedTopPair.{w}}

/-- Evaluating the orientation at the lifted unit commutes with taking a relative cube class. -/
theorem integralHomologyClass_eq_homologyClassMap_apply_one
    (orientation : AddCommGrpCat.of (ULift.{w} ℤ) ⟶
      (toSSetPair.obj (Cube.boundaryPair.{w} (n + 1))).homology
        (AddCommGrpCat.of (ULift.{w} ℤ)) (n + 1))
    (a : RelHomotopySet (Fin n) X) :
    integralHomologyClass (orientation (ULift.up 1)) a =
      homologyClassMap (AddCommGrpCat.of (ULift.{w} ℤ)) orientation a (ULift.up 1) := by
  obtain ⟨p, rfl⟩ := mk_surjective a
  rw [integralHomologyClass_mk, homologyClassMap_mk]
  rfl

variable (z : (toSSetPair.obj (Cube.boundaryPair.{w} (n + 1))).homology (C := AddCommGrpCat.{w})
      (AddCommGrpCat.of (ULift.{w} ℤ)) (n + 1))

/-- Membership in the span of the classes of single cubes gives a single representative when
those same classes contain zero and are closed under addition and negation. -/
theorem exists_mk_integralHomologyClass_eq_of_mem_span
    (hzero : 0 ∈ Set.range (integralHomologyClass (X := X) z))
    (hadd : ∀ a b : RelHomotopySet (Fin n) X,
      integralHomologyClass z a + integralHomologyClass z b ∈
        Set.range (integralHomologyClass (X := X) z))
    (hneg : ∀ a : RelHomotopySet (Fin n) X,
      -integralHomologyClass z a ∈ Set.range (integralHomologyClass (X := X) z))
    {x : (toSSetPair.obj X.pair).homology (C := AddCommGrpCat.{w})
      (AddCommGrpCat.of (ULift.{w} ℤ)) (n + 1)}
    (hx : x ∈ Submodule.span ℤ
      (Set.range fun p : RelGenLoop (Fin n) X => integralHomologyClass z (mk p))) :
    ∃ p : RelGenLoop (Fin n) X, integralHomologyClass z (mk p) = x := by
  let S : AddSubgroup ((toSSetPair.obj X.pair).homology (C := AddCommGrpCat.{w})
    (AddCommGrpCat.of (ULift.{w} ℤ)) (n + 1)) :=
    { carrier := Set.range (integralHomologyClass (X := X) z)
      zero_mem' := hzero
      add_mem' := by
        rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
        exact hadd a b
      neg_mem' := by
        rintro _ ⟨a, rfl⟩
        exact hneg a }
  have hspan : Submodule.span ℤ
      (Set.range fun p : RelGenLoop (Fin n) X => integralHomologyClass z (mk p)) ≤
      S.toIntSubmodule :=
    Submodule.span_le.mpr (by
      rintro _ ⟨p, rfl⟩
      exact ⟨mk p, rfl⟩)
  obtain ⟨a, ha⟩ : x ∈ Set.range (integralHomologyClass (X := X) z) := hspan hx
  obtain ⟨p, rfl⟩ := mk_surjective a
  exact ⟨p, ha⟩

/-- If the projection of every relative singular cycle lies in the span of the single-cube
classes, closure of their image yields an actual cube for every relative homology class. -/
theorem exists_mk_integralHomologyClass_eq_of_cycles_mem_span
    (hzero : 0 ∈ Set.range (integralHomologyClass (X := X) z))
    (hadd : ∀ a b : RelHomotopySet (Fin n) X,
      integralHomologyClass z a + integralHomologyClass z b ∈
        Set.range (integralHomologyClass (X := X) z))
    (hneg : ∀ a : RelHomotopySet (Fin n) X,
      -integralHomologyClass z a ∈ Set.range (integralHomologyClass (X := X) z))
    (hgenerate : ∀ c : ((toSSetPair.obj X.pair).chainComplex (C := AddCommGrpCat.{w})
      (AddCommGrpCat.of (ULift.{w} ℤ))).cycles (n + 1),
      ((toSSetPair.obj X.pair).chainComplex (C := AddCommGrpCat.{w})
        (AddCommGrpCat.of (ULift.{w} ℤ))).homologyπ (n + 1) c ∈
        Submodule.span ℤ
          (Set.range fun p : RelGenLoop (Fin n) X => integralHomologyClass z (mk p)))
    (x : (toSSetPair.obj X.pair).homology (C := AddCommGrpCat.{w})
      (AddCommGrpCat.of (ULift.{w} ℤ)) (n + 1)) :
    ∃ p : RelGenLoop (Fin n) X, integralHomologyClass z (mk p) = x := by
  let K := (toSSetPair.obj X.pair).chainComplex (AddCommGrpCat.of (ULift.{w} ℤ))
  obtain ⟨c, rfl⟩ := (AddCommGrpCat.epi_iff_surjective (K.homologyπ (n + 1))).mp
    (inferInstance : Epi (K.homologyπ (n + 1))) x
  exact exists_mk_integralHomologyClass_eq_of_mem_span z hzero hadd hneg (hgenerate c)

end RelHomotopySet

end

open CategoryTheory
open TopPair (toSSetPair)
open scoped unitInterval Topology

namespace RelativeCubeIntegralClassTests

private abbrev intervalPair : BasedTopPair.{w} :=
  ⟨Cube.boundaryPair.{w} 1, ⟨⟨fun _ => 1⟩, ⟨0, Or.inr rfl⟩⟩⟩

private noncomputable def intervalCube : RelGenLoop (Fin 0) intervalPair.{w} :=
  RelGenLoop.mk ⟨fun z => ULift.up (fun _ => z.1),
      continuous_uliftUp.comp (continuous_pi fun _ => continuous_fst)⟩
    (fun _ => ⟨⟨ULift.up (fun _ => 0), ⟨0, Or.inl rfl⟩⟩, rfl⟩)
    (fun _ _ h => by
      rcases h with rfl | ⟨i, _⟩
      · rfl
      · exact Fin.elim0 i)

example (orientation : AddCommGrpCat.of (ULift.{w} ℤ) ≅
    (toSSetPair.obj (Cube.boundaryPair.{w} 1)).homology (AddCommGrpCat.of (ULift.{w} ℤ)) 1) :
    intervalCube.{w}.val (0, Fin.elim0) ≠ intervalCube.{w}.val (1, Fin.elim0) ∧
      RelHomotopySet.integralHomologyClass (orientation.hom (ULift.up 1))
        (RelHomotopySet.mk intervalCube.{w}) =
      RelHomotopySet.homologyClassMap (AddCommGrpCat.of (ULift.{w} ℤ)) orientation.hom
        (RelHomotopySet.mk intervalCube.{w}) (ULift.up 1) := by
  refine ⟨?_, RelHomotopySet.integralHomologyClass_eq_homologyClassMap_apply_one orientation.hom _⟩
  intro h
  have hz : (0 : I) = 1 := congrArg (fun z : intervalPair.{w}.pair.fst => z.down 0) h
  have hr : (0 : ℝ) = 1 := congrArg Subtype.val hz
  norm_num at hr

end RelativeCubeIntegralClassTests
