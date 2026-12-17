module

import LeanFormalizations.Quasicategories.ExUnitHomotopy

open CategoryTheory Opposite PartialOrder SSet
open LeanFormalizations.Quasicategories
open scoped Simplicial

noncomputable section

private abbrev V := ULift.{1} (Fin 2)
private abbrev P := PartOrd.of V
private abbrev N := PartOrd.nerveFunctor.{1}
private abbrev C := PartOrd.nonemptyFiniteChainsFunctor.{1}
private abbrev X := N.obj P
private abbrev maxMap (Q : PartOrd.{1}) : C.obj Q ⟶ Q :=
  PartOrd.ofHom (finiteChainMaximum (P := Q))

private abbrev once := sdPosetNerveIso.app P
private abbrev twice := SSet.sd.mapIso once ≪≫ sdPosetNerveIso.app (C.obj P)

private theorem leftCoordinates :
    SSet.sd.map (sdLastVertex.app X) ≫ once.hom =
      twice.hom ≫ N.map (C.map (maxMap P)) := by
  rw [sdLastVertex_on_nerve, Functor.map_comp, Category.assoc]
  erw [sdPosetNerveIso.hom.naturality (maxMap P)]
  exact (Category.assoc _ _ _).symm

private theorem rightCoordinates :
    sdLastVertex.app (SSet.sd.obj X) ≫ once.hom =
      twice.hom ≫ N.map (maxMap (C.obj P)) := by
  change _ = (SSet.sd.map once.hom ≫ sdPosetNerveIso.hom.app (C.obj P)) ≫ _
  rw [Category.assoc, ← sdLastVertex_on_nerve (C.obj P)]
  exact (sdLastVertex.naturality once.hom).symm

private def pairChain : NonemptyFiniteChains V where
  finset := {ULift.up 0, ULift.up 1}
  nonempty := by simp
  comparable a b := le_total a.val b.val

private def singletonFlag : NonemptyFiniteChains (NonemptyFiniteChains V) where
  finset := {pairChain}
  nonempty := by simp
  comparable a b := by
    have ha := Finset.mem_singleton.mp a.property
    have hb := Finset.mem_singleton.mp b.property
    exact Or.inl (le_of_eq (Subtype.ext (ha.trans hb.symm)))

-- The singleton flag containing {0,1} gives {1} at zero and {0,1} at one.
example : SSet.sd.map (sdLastVertex.app X) ≠ sdLastVertex.app (SSet.sd.obj X) := by
  intro h
  have hMaps : N.map (C.map (maxMap P)) = N.map (maxMap (C.obj P)) := by
    apply (cancel_epi twice.hom).1
    rw [← leftCoordinates, ← rightCoordinates, h]
  have hVertices := ConcreteCategory.congr_hom
    (NatTrans.congr_app hMaps (op ⦋0⦌)) (ComposableArrows.mk₀ singletonFlag)
  have hMem : (ULift.up 0 ∈ (singletonFlag.map finiteChainMaximum).finset) =
      (ULift.up 0 ∈ (finiteChainMaximum singletonFlag).finset) :=
    congrArg (fun x : (N.obj (C.obj P)) _⦋0⦌ => ULift.up 0 ∈ (x.obj 0).finset) hVertices
  have hPair : finiteChainMaximum pairChain = ULift.up 1 := by
    apply le_antisymm
    · exact Fin.le_last _
    · exact le_finiteChainMaximum pairChain (by simp [pairChain])
  have hFlag : finiteChainMaximum singletonFlag = pairChain :=
    Finset.mem_singleton.mp (finiteChainMaximum_mem singletonFlag)
  have hOne : ULift.up 0 ∈ (finiteChainMaximum singletonFlag).finset := by
    simp [hFlag, pairChain]
  obtain ⟨S, hS, hMax⟩ := (NonemptyFiniteChains.mem_map_iff _ _ _).1 (hMem.mpr hOne)
  rw [Finset.mem_singleton.mp hS, hPair] at hMax
  exact (by decide : (ULift.up 1 : V) ≠ ULift.up 0) hMax

example :
    Nonempty (SSet.Homotopy (exUnit.app (SSet.ex.obj X)) (SSet.ex.map (exUnit.app X))) :=
  exUnitHomotopy X
