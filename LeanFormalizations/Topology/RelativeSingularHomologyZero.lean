module

public import LeanFormalizations.Topology.RelativeSingularHomotopy
public import Mathlib.AlgebraicTopology.SingularHomology.HomologyZero

/-!
# Relative singular homology in degree zero

If the embedded subspace meets every ambient path component, the relative group in
degree zero vanishes. The absolute vertex classes are indexed by path components.
-/

@[expose] public section

open CategoryTheory Limits
open scoped Simplicial

universe u v w

namespace TopPair

/-- Relative singular homology in degree zero vanishes if the subspace meets every
path component of the ambient space. -/
theorem isZero_singularHomology_zero_of_meets_pathComponents
    {C : Type w} [Category.{v} C] [HasCoproducts.{u} C] [Abelian C]
    (P : TopPair.{u}) (R : C)
    (h₀ : ∀ x : P.fst, ∃ a : P.snd, Joined (P.map a) x) :
    IsZero ((toSSetPair.obj P).homology R 0) := by
  let S := toSSetPair.obj P
  let vertexClass (Y : SSet.{u}) (x : Y _⦋0⦌) : R ⟶ Y.homology R 0 :=
    (Y.chainComplex R).liftCycles (k := Y.ιChainComplex x) 0 (by simp) (by simp) ≫
      (Y.chainComplex R).homologyπ 0
  have vertexClass_natural {Y Z : SSet.{u}} (f : Y ⟶ Z) (x : Y _⦋0⦌) :
      vertexClass Y x ≫ SSet.homologyMap f R 0 = vertexClass Z (f.app _ x) := by
    simp only [vertexClass, SSet.homologyMap, Category.assoc,
      HomologicalComplex.homologyπ_naturality, HomologicalComplex.liftCycles_comp_cyclesMap_assoc,
      SSet.ι_chainComplexMap_f]
  have vertexClass_component (Y : SSet.{u}) (x : Y _⦋0⦌) :
      vertexClass Y x ≫ (Y.homology₀Iso R).hom =
        Sigma.ι (fun (_ : Y.π₀) => R) (SSet.π₀.mk x) := by
    simpa only [vertexClass, Category.assoc] using
      SSet.liftCycles_ιChainComplex_homologyπ_homology₀Iso_hom Y R x
  have hkill (x : S.right _⦋0⦌) : vertexClass S.right x ≫ S.homologyπ R 0 = 0 := by
    let x₀ : (TopCat.toSSet.obj P.fst) _⦋0⦌ := x
    let e := TopCat.toSSetObj₀Equiv (X := P.fst)
    obtain ⟨a, ha⟩ := h₀ (e x₀)
    let y : S.left _⦋0⦌ := TopCat.toSSetObj₀Equiv.symm a
    have hcomponent : SSet.π₀.mk (S.hom.app _ y) = SSet.π₀.mk x := by
      change SSet.π₀.mk (e.symm (P.map a)) = SSet.π₀.mk x₀
      have h : ZerothHomotopy.mk (P.map a) = ZerothHomotopy.mk (e x₀) :=
        ZerothHomotopy.sound ha.somePath
      have h' : SSet.π₀.mk (e.symm (P.map a)) = SSet.π₀.mk (e.symm (e x₀)) :=
        congrArg (TopCat.zerothHomotopyEquiv (X := P.fst)) h
      exact h'.trans (congrArg SSet.π₀.mk (e.symm_apply_apply x₀))
    have hv : vertexClass S.right x = vertexClass S.right (S.hom.app _ y) := by
      rw [← cancel_mono (S.right.homology₀Iso R).hom, vertexClass_component,
        vertexClass_component, hcomponent]
    rw [hv, ← vertexClass_natural, Category.assoc, S.homologyMap_hom_homologyπ, comp_zero]
  have hπ : S.homologyπ R 0 = 0 := by
    apply (cancel_epi (S.right.homology₀Iso R).inv).1
    apply Sigma.hom_ext
    intro j
    obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective j
    rw [← vertexClass_component, Category.assoc, Iso.hom_inv_id_assoc, comp_zero, comp_zero]
    exact hkill x
  rw [IsZero.iff_id_eq_zero, ← cancel_epi (S.homologyπ R 0), Category.comp_id, comp_zero]
  exact hπ

end TopPair
