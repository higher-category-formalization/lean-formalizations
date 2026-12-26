module

public import LeanFormalizations.Quasicategories.JoinInnerAnodyneExtensions
public import Mathlib.AlgebraicTopology.Quasicategory.InnerFibration

import LeanFormalizations.Quasicategories.EdgeSectionEvaluation

/-!
# Extending a join from the terminal endpoint

Compatible maps on the join from the terminal endpoint and on the join from the
whole edge over a subcomplex extend to the full join. With a right standard
simplex and its boundary, this supplies the final filling step in the proof of
HTT Lemma 2.4.6.2.
-/

public section

open CategoryTheory Limits SSet
open scoped CategoryTheory.Prod Simplicial

universe u

namespace LeanFormalizations.Quasicategories

/-- Extend a pair of compatible maps on `Δ[0] ⋆ B` and `Δ[1] ⋆ A` across the
terminal endpoint of the edge and a monomorphism `A ⟶ B`. Both restrictions of
the resulting map on `Δ[1] ⋆ B` are the specified maps. -/
theorem exists_extension_join_terminalEndpoint {A B X : SSet.{u}} [X.Quasicategory]
    (k : A ⟶ B) [Mono k]
    (a : simplicialJoin (Δ[0] : SSet.{u}) B ⟶ X) (b : simplicialJoin (Δ[1] : SSet.{u}) A ⟶ X)
    (h : simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ k) ≫ a =
      simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 A) ≫ b) :
    ∃ f : simplicialJoin (Δ[1] : SSet.{u}) B ⟶ X,
      simplicialJoinBifunctor.map (stdSimplex.δ (0 : Fin 2) ×ₘ 𝟙 B) ≫ f = a ∧
      simplicialJoinBifunctor.map (𝟙 Δ[1] ×ₘ k) ≫ f = b := by
  let j := stdSimplex.δ.{u} (0 : Fin 2)
  let P := Functor.PushoutObjObj.ofHasPushout (Functor.curry.obj simplicialJoinBifunctor.{u}) j k
  let d := P.isPushout.desc b a h.symm
  have hv : innerAnodyneExtensions P.ι :=
    innerAnodyneExtensions_of_isPushout_of_rightAnodyne_join j
      rightAnodyneExtensions_terminalEndpoint k P.isPushout.flip P.inr_ι P.inl_ι
  let p := terminal.from X
  have hp : innerFibrations p :=
    (innerFibration_iff _).1 ((quasicategory_iff_innerFibration X).1 inferInstance)
  let sq : CommSq d P.ι p (terminal.from _) := ⟨terminal.hom_ext _ _⟩
  obtain ⟨f⟩ := ((hv p hp).sq_hasLift sq).exists_lift
  refine ⟨f.l, ?_, ?_⟩
  · change ((Functor.curry.obj simplicialJoinBifunctor).map j).app B ≫ f.l = a
    rw [← P.inr_ι, Category.assoc, f.fac_left]
    exact P.isPushout.inr_desc _ _ _
  · change ((Functor.curry.obj simplicialJoinBifunctor).obj Δ[1]).map k ≫ f.l = b
    rw [← P.inl_ι, Category.assoc, f.fac_left]
    exact P.isPushout.inl_desc _ _ _

end LeanFormalizations.Quasicategories
