module

public import LeanFormalizations.Quasicategories.CocartesianInverseEdges
public import LeanFormalizations.Quasicategories.HomotopyPullbackConservativity
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.PullbackObjObj

/-!
# Lifting joins and first outer horns on a marked equivalence

Cisinski Theorems 3.4.19 and 3.4.18 use invertibility in the homotopy
category of the edge prescribed by the upper map. These statements
recover inverse triangles on that edge and give the two lifts over the
specified lower map.
-/

public section

open CategoryTheory SSet
open scoped CategoryTheory.Prod Simplicial

universe u

namespace LeanFormalizations.Quasicategories

private theorem edgeInvStruct_of_isIso_homMk {X : SSet.{u}} [X.Quasicategory]
    {x y : X _⦋0⦌} {e : X.Edge x y} (h : IsIso (HomotopyCategory.homMk e)) :
    Nonempty e.InvStruct := by
  obtain ⟨inv⟩ := edge_mem_equivalenceCore_iff.mp
    ((edge_mem_equivalenceCore_iff_isIso_homMk e).mpr h)
  exact ⟨inv.ofEq rfl⟩

/-- The image of the Leibniz join is the union of the two joined images. -/
theorem simplicialJoin_pushoutObjObj_range {A B S T : SSet.{u}} (k : A ⟶ B) (j : S ⟶ T)
    (P : (CategoryTheory.Functor.curry.obj simplicialJoinBifunctor).PushoutObjObj k j) :
    Subcomplex.range P.ι =
      Subcomplex.range (simplicialJoinBifunctor.map (k ×ₘ 𝟙 T)) ⊔
        Subcomplex.range (simplicialJoinBifunctor.map (𝟙 B ×ₘ j)) := by
  let f := simplicialJoinBifunctor.map (k ×ₘ 𝟙 T)
  let g := simplicialJoinBifunctor.map (𝟙 B ×ₘ j)
  let U := Subcomplex.range f ⊔ Subcomplex.range g
  change Subcomplex.range P.ι = U
  have hf : P.inr ≫ P.ι = f := P.inr_ι
  have hg : P.inl ≫ P.ι = g := P.inl_ι
  apply le_antisymm
  · let fromLeft := U.lift g le_sup_right
    let fromRight := U.lift f le_sup_left
    have w : simplicialJoinBifunctor.map (k ×ₘ 𝟙 S) ≫ fromLeft =
        simplicialJoinBifunctor.map (𝟙 A ×ₘ j) ≫ fromRight := by
      apply (cancel_mono U.ι).1
      simp only [Category.assoc, fromLeft, fromRight, Subcomplex.lift_ι, ← hg, ← hf]
      have w₀ : simplicialJoinBifunctor.map (k ×ₘ 𝟙 S) ≫ P.inl =
          simplicialJoinBifunctor.map (𝟙 A ×ₘ j) ≫ P.inr := P.isPushout.w
      simpa only [Category.assoc] using congrArg (fun t ↦ t ≫ P.ι) w₀
    let m := P.isPushout.desc fromLeft fromRight w
    have hm : m ≫ U.ι = P.ι := by
      apply P.isPushout.hom_ext
      · rw [← Category.assoc, P.isPushout.inl_desc]
        exact (Subcomplex.lift_ι _ _).trans hg.symm
      · rw [← Category.assoc, P.isPushout.inr_desc]
        exact (Subcomplex.lift_ι _ _).trans hf.symm
    calc
      Subcomplex.range P.ι = Subcomplex.range (m ≫ U.ι) := congrArg Subcomplex.range hm.symm
      _ ≤ Subcomplex.range U.ι := Subfunctor.range_comp_le _ _
      _ = U := Subfunctor.range_ι _
  · change Subcomplex.range f ⊔ Subcomplex.range g ≤ Subcomplex.range P.ι
    rw [← hf, ← hg]
    exact sup_le (Subfunctor.range_comp_le _ _) (Subfunctor.range_comp_le _ _)

/-- Joyal lifting over the join of the initial vertex inclusion and a
monomorphism. The marked edge enters through the arm `Δ[1] ⋆ S`. -/
theorem hasLift_joinInitialEndpoint_of_isIso_homMk {S T X Y : SSet.{u}} [Y.Quasicategory]
    (j : S ⟶ T) [Mono j] (p : X ⟶ Y) [InnerFibration p]
    (P : (CategoryTheory.Functor.curry.obj simplicialJoinBifunctor).PushoutObjObj
      (stdSimplex.δ (1 : Fin 2)) j)
    {a : P.pt ⟶ X} {b : simplicialJoin Δ[1] T ⟶ Y}
    (sq : CommSq a P.ι p b)
    (h : IsIso (HomotopyCategory.homMk
      (Edge.mk' (SSet.yonedaEquiv (simplicialJoinInl Δ[1] S ≫ P.inl ≫ a))))) :
    sq.HasLift := by
  let : X.Quasicategory := quasicategory_of_innerFibration p
  exact hasLift_of_joinExtensionsRelativeComparison j _ p P.isPushout P.inl_ι P.inr_ι sq
    (isCocartesianEdge_of_invStruct p _ (edgeInvStruct_of_isIso_homMk h) j (inferInstanceAs (Mono j)))

/-- A first outer horn of dimension at least two lifts when its actual
edge from vertex zero to vertex one is invertible in the homotopy category. -/
theorem hasLift_firstOuterHorn_of_isIso_homMk {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory]
    (p : X ⟶ Y) [InnerFibration p] (n : ℕ)
    {a : (Λ[0 + n + 2, 0] : SSet.{u}) ⟶ X} {b : Δ[0 + n + 2] ⟶ Y}
    (sq : CommSq a (horn (0 + n + 2) 0).ι p b)
    (h : IsIso (HomotopyCategory.homMk
      (Edge.mk' (SSet.yonedaEquiv (firstOuterHornInitialEdge n ≫ a))))) :
    sq.HasLift :=
  hasLift_firstOuterHorn_of_invStruct p n sq (edgeInvStruct_of_isIso_homMk h)

end LeanFormalizations.Quasicategories
