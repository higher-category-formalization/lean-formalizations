import LeanFormalizations.Quasicategories.ExInfinityFibrations
import LeanFormalizations.Quasicategories.CoherentCylinder
import LeanFormalizations.CompleteSegalSpaces.DiscreteFibrations

open CategoryTheory MorphismProperty HomotopicalAlgebra Opposite SSet
open MonoidalCategory CartesianMonoidalCategory
open scoped Simplicial SSet.modelCategoryQuillen

namespace LeanFormalizations.Quasicategories

noncomputable section

private abbrev I : SSet.{0} := Δ[1]
private def projection : I ⊗ coherentIso.{0} ⟶ I := fst _ _

example :
    letI : ModelCategory SSet.{0} := KanQuillen.model
    Fibration (exInfinity.map projection) ∧
      trivialFibrations SSet.{0} (exInfinity.map projection) := by
  let _ : ModelCategory SSet.{0} := KanQuillen.model
  have hp : trivialFibrations SSet.{0} projection := by
    rw [← cofibrations_rlp, KanQuillen.model_spec.1]
    exact coherentIso.rlp_cylinder_fst I
  exact ⟨exInfinity_preserves_fibration_classes.1 projection ⟨hp.1⟩,
    exInfinity_preserves_fibration_classes.2 projection hp⟩

example : HasLiftingProperty (SSet.boundary.{0} 2).ι (exInfinity.map projection) :=
  rlp_monomorphisms_exInfinity_map projection (coherentIso.rlp_cylinder_fst I) _
    (monomorphisms.infer_property _)

private abbrev Point : SSet.{0} := (SimplicialObject.const (Type 0)).obj Unit
private abbrev TwoPoints : SSet.{0} := (SimplicialObject.const (Type 0)).obj (Fin 2)
private def chooseZero : Point ⟶ TwoPoints := SSet.const (0 : Fin 2)

private theorem chooseZero_not_rlp : ¬ (monomorphisms SSet.{0}).rlp chooseZero := by
  intro h
  let _ : HasLiftingProperty (boundary.{0} 0).ι chooseZero :=
    h _ (monomorphisms.infer_property _)
  let f : (∂Δ[0] : SSet.{0}) ⟶ Point := SSet.const ()
  let g : (Δ[0] : SSet.{0}) ⟶ TwoPoints := SSet.const (1 : Fin 2)
  have sq : CommSq f (boundary.{0} 0).ι chooseZero g := ⟨boundary.hom_ext₀⟩
  have eq := congrArg (fun p : (Δ[0] : SSet.{0}) ⟶ TwoPoints ↦
    p.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)) sq.fac_right
  change (0 : Fin 2) = 1 at eq
  exact (by decide : (0 : Fin 2) ≠ 1) eq

-- A constant one-to-two point inclusion is Kan. The missing second vertex
-- prevents its image under the actual Ex∞ functor from being a trivial fibration.
example :
    letI : ModelCategory SSet.{0} := KanQuillen.model
    Fibration (exInfinity.map chooseZero) ∧
      ¬ trivialFibrations SSet.{0} (exInfinity.map chooseZero) := by
  let _ : ModelCategory SSet.{0} := KanQuillen.model
  let _ : Fibration chooseZero := SSet.fibration_of_const chooseZero
  refine ⟨exInfinity_preserves_fibration_classes.1 chooseZero inferInstance, ?_⟩
  intro h
  have hi : IsIso (toKanHomotopyCategory.map (exInfinity.map chooseZero)) := h.2
  exact chooseZero_not_rlp
    ((rlp_monomorphisms_iff_isIso_toKanHomotopyCategory_map_of_fibration chooseZero).2
      ((isIso_toKanHomotopyCategory_map_exInfinity_map_iff chooseZero).1 hi))

#print axioms fibration_exInfinity_map
#print axioms rlp_monomorphisms_exInfinity_map
#print axioms exInfinity_preserves_fibration_classes

end

end LeanFormalizations.Quasicategories
