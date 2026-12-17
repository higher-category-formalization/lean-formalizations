module

public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
import Mathlib.AlgebraicTopology.SimplicialSet.Presentable
import Mathlib.CategoryTheory.Presentable.Finite

/-!
# Lifting after filtered colimits

Both maps in a lifting problem against a horn or boundary inclusion factor
through stages because the two shapes are finitely presentable. The square
commutes at a common later stage, where the stage lift gives a lift in the colimit.

This proves [Kerodon Remark 3.1.1.8](https://kerodon.net/tag/00X6) for Kan fibrations.
The boundary case gives the trivial-fibration part of the gluing used for the
skeletal comparison in HTT Proposition 4.2.1.2.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite
open HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen

universe u v

namespace SSet

private theorem hasLiftingProperty_of_filtered_colimit {J : Type v} [SmallCategory J]
    [IsFiltered J] {F G : J ⥤ SSet.{u}} (p : F ⟶ G)
    {cF : Cocone F} {cG : Cocone G} (hF : IsColimit cF) (hG : IsColimit cG)
    (f : cF.pt ⟶ cG.pt) (hf : ∀ i, cF.ι.app i ≫ f = p.app i ≫ cG.ι.app i)
    {A B : SSet.{u}} [IsFinitelyPresentable.{v} A] [IsFinitelyPresentable.{v} B] (j : A ⟶ B)
    (hp : ∀ i, HasLiftingProperty j (p.app i)) : HasLiftingProperty j f := by
  constructor
  intro a b sq
  obtain ⟨m, x, hx⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hF a
  obtain ⟨n, y, hy⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hG b
  have compare : (x ≫ p.app m) ≫ cG.ι.app m = (j ≫ y) ≫ cG.ι.app n := by
    rw [Category.assoc, ← hf, ← Category.assoc, hx, sq.w, Category.assoc, hy]
  obtain ⟨k, u, v, huv⟩ := IsFinitelyPresentable.exists_eq_of_isColimit
    hG (x ≫ p.app m) (j ≫ y) compare
  let a' := x ≫ F.map u
  let b' := y ≫ G.map v
  have sk : CommSq a' j (p.app k) b' := ⟨by
    change (x ≫ F.map u) ≫ p.app k = j ≫ y ≫ G.map v
    rw [Category.assoc, p.naturality, ← Category.assoc, ← Category.assoc j y]
    exact huv⟩
  let lk := (hp k).sq_hasLift sk
  let l := sk.lift
  refine CommSq.HasLift.mk' ⟨l ≫ cF.ι.app k, ?_, ?_⟩
  · rw [← Category.assoc, show j ≫ l = a' from sk.fac_left]
    change (x ≫ F.map u) ≫ cF.ι.app k = a
    rwa [Category.assoc, cF.w]
  · rw [Category.assoc, hf, ← Category.assoc, show l ≫ p.app k = b' from sk.fac_right]
    change (y ≫ G.map v) ≫ cG.ι.app k = b
    rwa [Category.assoc, cG.w]

/-- A filtered colimit of maps lifting all simplicial monomorphisms lifts
all simplicial monomorphisms, on the actual induced colimit map. -/
theorem rlp_monomorphisms_colimitMap_of_filtered {J : Type u} [SmallCategory J] [IsFiltered J]
    {F G : J ⥤ SSet.{u}} (p : F ⟶ G)
    (hp : ∀ j, (monomorphisms SSet.{u}).rlp (p.app j)) :
    (monomorphisms SSet.{u}).rlp (colimMap p) := by
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  exact hasLiftingProperty_of_filtered_colimit p (colimit.isColimit F) (colimit.isColimit G)
    (colimMap p) (ι_colimMap p) (boundary.{u} n).ι
    (fun i ↦ hp i _ (monomorphisms.infer_property _))

/-- An induced map between chosen filtered colimits of Kan fibrations is a Kan fibration.
The indexing category may be smaller than the universe of the simplicial sets. -/
theorem fibration_of_isColimit_of_filtered {J : Type v} [SmallCategory J] [IsFiltered J]
    {F G : J ⥤ SSet.{max u v}} (p : F ⟶ G)
    {cF : Cocone F} {cG : Cocone G} (hF : IsColimit cF) (hG : IsColimit cG)
    (f : cF.pt ⟶ cG.pt) (hf : ∀ i, cF.ι.app i ≫ f = p.app i ≫ cG.ι.app i)
    (hp : ∀ i, Fibration (p.app i)) : Fibration f := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro A B j hj
  simp only [SSet.modelCategoryQuillen.J, iSup_iff] at hj
  obtain ⟨n, ⟨i⟩⟩ := hj
  have presentable (T : SSet.{max u v}) [T.Finite] : IsFinitelyPresentable.{v} T := by
    apply (isFinitelyPresentable_iff_preservesFilteredColimitsOfSize (X := T)).2
    exact preservesFilteredColimitsOfSize_shrink (coyoneda.obj (op T))
  let : IsFinitelyPresentable.{v} (Λ[n + 1, i] : SSet.{max u v}) := presentable _
  let : IsFinitelyPresentable.{v} (Δ[n + 1] : SSet.{max u v}) := presentable _
  exact hasLiftingProperty_of_filtered_colimit p hF hG f hf (horn (n + 1) i).ι
    (fun k ↦ (SSet.modelCategoryQuillen.fibration_iff _).1 (hp k) _
      (SSet.modelCategoryQuillen.horn_ι_mem_J _ _))

/-- The colimit map of a natural transformation of Kan fibrations is a Kan fibration. -/
theorem fibration_colimMap_of_filtered {J : Type v} [SmallCategory J] [IsFiltered J]
    {F G : J ⥤ SSet.{max u v}} (p : F ⟶ G) (hp : ∀ i, Fibration (p.app i)) :
    Fibration (colimMap p) :=
  fibration_of_isColimit_of_filtered p (colimit.isColimit F) (colimit.isColimit G)
    (colimMap p) (ι_colimMap p) hp

end SSet
