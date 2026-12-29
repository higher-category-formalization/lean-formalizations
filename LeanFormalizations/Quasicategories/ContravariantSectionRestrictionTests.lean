module

import LeanFormalizations.Quasicategories.CoherentCylinder
import LeanFormalizations.Quasicategories.ContravariantSectionRestriction

open CategoryTheory Limits MorphismProperty Opposite HomotopicalAlgebra SSet
open CartesianMonoidalCategory (fst lift)
open scoped Simplicial

namespace LeanFormalizations.Quasicategories

open RightFibrationCategory RightFibrationCategory.Contravariant

noncomputable section

private abbrev P := (Δ[0] : SSet.{0})
private abbrev I := (Δ[1] : SSet.{0})
private abbrev J := coherentIso.{0}

private theorem projection_right (B : SSet.{0}) : rightFibrations (fst B J) := by
  rintro _ _ _ @⟨n, i, hi⟩
  exact coherentIso.rlp_cylinder_fst B _ (monomorphisms.infer_property _)

private abbrev collapse : I ⟶ P := stdSimplex.isTerminalObj₀.from _
private def sourceOverPoint : Over.mk (𝟙 P) ⟶ Over.mk collapse :=
  Over.homMk (stdSimplex.δ (1 : Fin 2)) (stdSimplex.isTerminalObj₀.hom_ext _ _)

-- The initial endpoint is weakly equivalent to the whole interval over the
-- point, even though the endpoint map is not right cofinal on total spaces.
example :
    HasSimplicialHomotopyInverse ((sectionSpaceFunctor (fst P J)).map sourceOverPoint.op) ∧
      ¬ IsRightCofinal sourceOverPoint.left := by
  let := sliceModel P
  let target : Over.mk (𝟙 P) ⟶ Over.mk collapse :=
    Over.homMk (stdSimplex.δ (0 : Fin 2)) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  let p : Over.mk collapse ⟶ Over.mk (𝟙 P) := Over.homMk collapse (Category.comp_id _)
  let F := sliceComponents P
  have : IsIso (F.map target) :=
    isIso_sliceComponents_map_of_rightAnodyne target rightAnodyneExtensions_terminalEndpoint
  have comp (k : Over.mk (𝟙 P) ⟶ Over.mk collapse) : F.map k ≫ F.map p = 𝟙 _ := by
    rw [← F.map_comp, show k ≫ p = 𝟙 _ from Over.OverMorphism.ext
      (stdSimplex.isTerminalObj₀.hom_ext _ _), F.map_id]
  have : IsIso (F.map p) := IsIso.of_isIso_fac_left (comp target)
  have hw : WeakEquivalence sourceOverPoint :=
    ((sliceModel_spec P).weakEquivalence_iff_isIso _).2 (IsIso.of_isIso_fac_right (comp _))
  exact ⟨hasSimplicialHomotopyInverse_sectionSpaceFunctor_map_of_weakEquivalence
    sourceOverPoint (projection_right P) hw, not_isRightCofinal_initialEndpoint⟩

private def projectOverArrow : Over.mk (fst I J) ⟶ Over.mk (𝟙 I) :=
  Over.homMk (fst I J) (Category.comp_id _)

-- The projection has two different strict sections over the actual edge.
example :
    HasSimplicialHomotopyInverse ((sectionSpaceFunctor (fst I J)).map projectOverArrow.op) ∧
      ¬ Mono projectOverArrow.left := by
  let := sliceModel I
  have hp : trivialFibrations (Over I) projectOverArrow :=
    ((sliceModel_spec I).trivialFibration_iff _).2 (coherentIso.rlp_cylinder_fst I)
  refine ⟨hasSimplicialHomotopyInverse_sectionSpaceFunctor_map_of_weakEquivalence
    projectOverArrow (projection_right I) ((mem_trivialFibrations_iff _).1 hp).2, ?_⟩
  intro h
  have eq : lift (𝟙 I) (SSet.const coherentIso.x₀) = lift (𝟙 I) (SSet.const coherentIso.x₁) :=
    (cancel_mono projectOverArrow.left).1 (by
      change _ ≫ fst I J = _ ≫ fst I J
      simp)
  have ev := ConcreteCategory.congr_hom (NatTrans.congr_app eq (op ⦋0⦌))
    (stdSimplex.obj₀Equiv.symm (0 : Fin 2))
  have hv : coherentIso.x₀ = coherentIso.x₁ :=
    congrArg (Prod.snd : I _⦋0⦌ × J _⦋0⦌ → J _⦋0⦌) ev
  exact Bool.false_ne_true (congrArg (fun v : J _⦋0⦌ ↦ WalkingIso.equivBool (v.obj 0)) hv)

end
end LeanFormalizations.Quasicategories
