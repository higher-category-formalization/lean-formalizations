module

public import LeanFormalizations.Quasicategories.CartesianFibrations
public import LeanFormalizations.Quasicategories.CategoricalEquivalences
import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
import LeanFormalizations.Quasicategories.IsofibrationEquivalenceCriterion
import LeanFormalizations.Quasicategories.JoyalEquivalenceCriterion

/-!
# Categorical equivalences of Cartesian fibrations

[HTT Corollary 2.4.4.6](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=150),
April 2017 edition, printed p. 132. Essential surjectivity provides a base
equivalence from a prescribed vertex to one in the image. The source of a
Cartesian lift supplies a vertex over the prescribed vertex. Full faithfulness
then gives the boundary lifting condition for the inner fibration.
-/

public section

open CategoryTheory MorphismProperty Opposite SSet
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

/-- HTT Corollary 2.4.4.6. A Cartesian fibration of quasicategories is a
categorical equivalence exactly when it lifts against every monomorphism. -/
theorem categoricalEquivalences_iff_rlp_monomorphisms_of_cartesianFibrations
    {X Y : SSet.{u}} [Y.Quasicategory] (p : X ⟶ Y) (hp : cartesianFibrations p) :
    categoricalEquivalences p ↔ (monomorphisms SSet.{u}).rlp p := by
  refine ⟨fun he ↦ ?_, categoricalEquivalence_of_rlp_monomorphisms⟩
  let : InnerFibration p := (innerFibration_iff p).2 hp.1
  let : X.Quasicategory := quasicategory_of_innerFibration p
  obtain ⟨hEss, hFull⟩ :=
    (categoricalEquivalences_iff_essSurj_and_hasSimplicialHomotopyInverse p).1 he
  apply rlp_monomorphisms_of_innerFibration_of_fullyFaithful_of_surjective p _ hFull
  intro y
  obtain ⟨x, ⟨e⟩⟩ := hEss.mem_essImage (HomotopyCategory.mk y)
  obtain ⟨edge, _⟩ := exists_edge_of_homotopyCategory_hom e.inv
  let g := yonedaEquiv.symm edge.edge
  let v : (Δ[0] : SSet.{u}) ⟶ X := SSet.const (HomotopyCategory.objEquiv x)
  have hTarget : v ≫ p = stdSimplex.δ (0 : Fin 2) ≫ g := by
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, yonedaEquiv_const, stdSimplex.yonedaEquiv_δ_comp,
      Equiv.apply_symm_apply, edge.tgt_eq]
    rfl
  obtain ⟨lift, _, hBase, _⟩ := hp.2 v g hTarget
  refine ⟨yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ lift), ?_⟩
  change p.app (op ⦋0⦌) (yonedaEquiv (stdSimplex.δ (1 : Fin 2) ≫ lift)) = y
  rw [← yonedaEquiv_comp, Category.assoc, hBase, stdSimplex.yonedaEquiv_δ_comp,
    Equiv.apply_symm_apply, edge.src_eq]
  rfl

end LeanFormalizations.Quasicategories
