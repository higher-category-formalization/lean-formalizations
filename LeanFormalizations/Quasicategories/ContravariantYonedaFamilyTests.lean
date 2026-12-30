module

import LeanFormalizations.Quasicategories.ContravariantYonedaFamily
import LeanFormalizations.Quasicategories.CoherentCylinder
import all LeanFormalizations.Quasicategories.RightFibrationTransportClassTests

/-!
Identity evaluation has a section over the whole walking arrow, with two
distinct labels in its fibers. Interchanging source and target fails:
the initial point alone is a right fibration, and the reversed evaluation
cannot lift its identity even from the empty subcomplex.
-/

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite SSet
open CartesianMonoidalCategory (fst lift lift_fst)
open scoped Simplicial

namespace LeanFormalizations.Quasicategories.ContravariantYonedaFamilyTests
open ContravariantYonedaFamily
open SimplicialMappingPath (paths constantPath)
open RightFibrationTransportClassTests (initialPoint rightFibrations_initialPoint cofaces_unequal)

noncomputable section

private abbrev Walking := (Δ[1] : SSet.{0})
private abbrev Point := (Δ[0] : SSet.{0})

attribute [local instance] simplicialSlicePullback_isLeftAdjoint

private abbrev fromTarget := Over.pullback (arrowEndpoint Walking 1)
private abbrev fromSource := Over.pullback (arrowEndpoint Walking 0)
private def forwardAdj : fromTarget ⊣ fromTarget.rightAdjoint :=
  Adjunction.ofIsLeftAdjoint _

private abbrev coeff : Over Walking := Over.mk (fst Walking coherentIso)
private abbrev family := (fromSource ⋙ fromTarget.rightAdjoint).obj coeff

private theorem rightCoeff : rightFibrations coeff.hom := by
  rintro _ _ _ @⟨n, i, hi⟩
  exact coherentIso.rlp_cylinder_fst Walking _ inferInstance

private abbrev moving : Over.mk (𝟙 Walking) ⟶ coeff :=
  Over.homMk (lift (𝟙 Walking) (SSet.const coherentIso.x₀)) (lift_fst _ _)

private theorem moving_section :
    ∃ h : Over.mk (𝟙 Walking) ⟶ family, h ≫ evaluation forwardAdj coeff = moving ∧
      let v := h.left ≫ family.hom
      v.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) ≠
        v.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 1) := by
  obtain ⟨g, _, he, _⟩ := transport_section forwardAdj coeff rightCoeff
  refine ⟨moving ≫ g, by rw [Category.assoc, he, Category.comp_id], ?_⟩
  rw [Over.w]
  exact fun h ↦ (by decide : (0 : Fin 2) ≠ 1) (congrArg stdSimplex.obj₀Equiv h)

private theorem moving_evaluation_formula (h : Over.mk (𝟙 Walking) ⟶ family) :
    h.left ≫ (evaluation forwardAdj coeff).left =
      identities (𝟙 Walking) ≫
        (((sectionAdjunction forwardAdj).homEquiv (Over.mk (𝟙 Walking)) coeff).symm h).left :=
  evaluation_transpose_left forwardAdj coeff _ h

private theorem family_rightFibration : rightFibrations family.hom :=
  rightFibrations_family forwardAdj coeff rightCoeff

private abbrev pointCoeff : Over Walking := Over.mk initialPoint
private abbrev reversed := fromSource ⋙ Over.map (arrowEndpoint Walking 1)
private abbrev reversedProduct := fromTarget ⋙ fromSource.rightAdjoint
private def reversedAdj : reversed ⊣ reversedProduct :=
  (Adjunction.ofIsLeftAdjoint fromSource).comp (Over.mapPullbackAdj (arrowEndpoint Walking 1))
private abbrev badFamily := reversedProduct.obj pointCoeff

private def badEvaluation : badFamily ⟶ pointCoeff :=
  Over.homMk
    (pullback.lift (𝟙 badFamily.left) (badFamily.hom ≫ constantPath Walking) (by simp) ≫
      (reversedAdj.counit.app pointCoeff).left) (by
        rw [Category.assoc]
        have he := (reversedAdj.counit.app pointCoeff).w
        change (reversedAdj.counit.app pointCoeff).left ≫ pointCoeff.hom =
          pullback.snd badFamily.hom (arrowEndpoint Walking 0) ≫ arrowEndpoint Walking 1 at he
        rw [he, pullback.lift_snd_assoc]
        simp)

private theorem impossible : IsEmpty (pointCoeff ⟶ badFamily) := by
  refine ⟨fun h ↦ ?_⟩
  let a := (reversedAdj.homEquiv pointCoeff pointCoeff).symm h
  let edge : Point ⟶ paths Walking := curry (fst Walking Point)
  have h₀ : edge ≫ arrowEndpoint Walking 0 = initialPoint := by
    rw [curry_arrowEndpoint, leftCylinderEndpoint, lift_fst]
  have h₁ : edge ≫ arrowEndpoint Walking 1 = stdSimplex.δ (0 : Fin 2) := by
    rw [curry_arrowEndpoint, leftCylinderEndpoint, lift_fst, stdSimplex.δ_zero_eq_const]
  let i : Point ⟶ (reversed.obj pointCoeff).left :=
    pullback.lift (𝟙 Point) edge (by simp [h₀])
  have e : (i ≫ a.left) ≫ initialPoint = (stdSimplex.δ (0 : Fin 2) : Point ⟶ Walking) := by
    rw [Category.assoc, show a.left ≫ initialPoint =
      pullback.snd initialPoint (arrowEndpoint Walking 0) ≫ arrowEndpoint Walking 1 from a.w]
    change pullback.lift _ edge _ ≫ pullback.snd _ _ ≫ arrowEndpoint Walking 1 = _
    rw [pullback.lift_snd_assoc, h₁]
  have id : i ≫ a.left = 𝟙 Point := stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [id, Category.id_comp] at e
  exact cofaces_unequal e

private theorem swapped_fails :
    rightFibrations pointCoeff.hom ∧
      ¬ (monomorphisms SSet.{0}).rlp badEvaluation.left := by
  refine ⟨rightFibrations_initialPoint, fun hp ↦ ?_⟩
  let A : Point.Subcomplex := ⊥
  let sq : CommSq (Subcomplex.isInitialBot.to badFamily.left) A.ι badEvaluation.left (𝟙 Point) :=
    ⟨Subsingleton.elim _ _⟩
  obtain ⟨l⟩ := ((hp A.ι inferInstance).sq_hasLift sq).exists_lift
  have w : l.l ≫ badFamily.hom = initialPoint := by
    rw [← badEvaluation.w, ← Category.assoc, l.fac_right, Category.id_comp]
    rfl
  exact impossible.false (Over.homMk l.l w)

end
end LeanFormalizations.Quasicategories.ContravariantYonedaFamilyTests
