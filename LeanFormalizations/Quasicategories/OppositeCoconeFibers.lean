module

public import LeanFormalizations.Quasicategories.OvercategoryOpposite
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Fixed-vertex fibers of opposite cocone projections

The simplicial involution preserves the actual pullback defining a strict
fiber at a vertex. Its value on the point is identified by the standard
simplex isomorphism. Applying this to the slice projections gives the
fixed-target cocone fiber in terms of the fixed-source cone fiber. See
Lurie, *Higher Topos Theory*, §1.2.2 and Proposition 1.2.9.2.
-/

public section

open CategoryTheory Limits
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

noncomputable section

variable {Q Q' X K : SSet.{u}}

/-- The opposite of a vertex map uses the actual opposite point isomorphism. -/
theorem opFunctor_map_const_vertex (x : X _⦋0⦌) :
    SSet.opFunctor.map (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) =
      (SSet.stdSimplex.opIso ⦋0⦌).hom ≫ SSet.const (SSet.opObjEquiv.symm x) := by
  have h : (SSet.stdSimplex.opIso ⦋0⦌).inv ≫
      SSet.opFunctor.map (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) =
      SSet.const (SSet.opObjEquiv.symm x) := by
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_map_op]
    simp only [← SSet.yonedaEquiv_symm_zero, Equiv.apply_symm_apply]
  rw [← h, Iso.hom_inv_id_assoc]

/-- The transported strict fiber is a pullback with the opposite projections
identified by the supplied domain isomorphism and the standard point isomorphism. -/
theorem isPullback_oppositeVertexFiber (q : Q ⟶ X) (x : X _⦋0⦌)
    (q' : Q' ⟶ X.op) (e : Q.op ≅ Q') (he : e.hom ≫ q' = SSet.opFunctor.map q) :
    IsPullback (SSet.opFunctor.map (pullback.fst q (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)) ≫ e.hom)
      (SSet.opFunctor.map (pullback.snd q (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)) ≫
        (SSet.stdSimplex.opIso ⦋0⦌).hom)
      q' (SSet.const (SSet.opObjEquiv.symm x) : (Δ[0] : SSet.{u}) ⟶ X.op) := by
  let s : (Δ[0] : SSet.{u}) ⟶ X := SSet.const x
  let : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  let i := PreservesPullback.iso SSet.opFunctor q s
  exact (IsPullback.of_hasPullback (SSet.opFunctor.map q) (SSet.opFunctor.map s)).of_iso i.symm e
    (SSet.stdSimplex.opIso ⦋0⦌) (Iso.refl _)
    (by rw [Iso.symm_hom, PreservesPullback.iso_inv_fst_assoc])
    (by rw [Iso.symm_hom, PreservesPullback.iso_inv_snd_assoc])
    (by simpa only [Iso.refl_hom, Category.comp_id] using he.symm)
    (by simpa only [Iso.refl_hom, Category.comp_id] using opFunctor_map_const_vertex x)

/-- The opposite of the strict fiber over a vertex is the strict fiber over the opposite vertex. -/
def oppositeVertexFiberIso (q : Q ⟶ X) (x : X _⦋0⦌) :
    (pullback q (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)).op ≅
      pullback (SSet.opFunctor.map q) (SSet.const (SSet.opObjEquiv.symm x) : (Δ[0] : SSet.{u}) ⟶ X.op) :=
  (isPullback_oppositeVertexFiber q x (SSet.opFunctor.map q) (Iso.refl _) (Category.id_comp _)).isoPullback

/-- The first projection of the opposite strict fiber is the opposite original projection. -/
theorem oppositeVertexFiberIso_hom_fst (q : Q ⟶ X) (x : X _⦋0⦌) :
    (oppositeVertexFiberIso q x).hom ≫ pullback.fst _ _ =
      SSet.opFunctor.map (pullback.fst q (SSet.const x)) := by
  simp only [oppositeVertexFiberIso, IsPullback.isoPullback_hom_fst, Iso.refl_hom, Category.comp_id]

/-- The point projection is the opposite original projection followed by the point isomorphism. -/
theorem oppositeVertexFiberIso_hom_snd (q : Q ⟶ X) (x : X _⦋0⦌) :
    (oppositeVertexFiberIso q x).hom ≫ pullback.snd _ _ =
      SSet.opFunctor.map (pullback.snd q (SSet.const x)) ≫
        (SSet.stdSimplex.opIso ⦋0⦌).hom :=
  IsPullback.isoPullback_hom_snd _

/-- Duality of the actual strict fibers of the undercategory and overcategory projections. -/
def oppositeCoconeFiberIso (p : K ⟶ X) (x : X _⦋0⦌) :
    (pullback (joinExtensionsProjection p) (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)).op ≅
      pullback (leftJoinExtensionsProjection (SSet.opFunctor.map p))
        (SSet.const (SSet.opObjEquiv.symm x) : (Δ[0] : SSet.{u}) ⟶ X.op) :=
  (isPullback_oppositeVertexFiber (joinExtensionsProjection p) x
    (leftJoinExtensionsProjection (SSet.opFunctor.map p)) (joinExtensionsOpIso p)
    (joinExtensionsOpIso_projection p)).isoPullback

/-- The first projection retains the actual slice duality. -/
theorem oppositeCoconeFiberIso_hom_fst (p : K ⟶ X) (x : X _⦋0⦌) :
    (oppositeCoconeFiberIso p x).hom ≫ pullback.fst _ _ =
      SSet.opFunctor.map (pullback.fst (joinExtensionsProjection p) (SSet.const x)) ≫
        (joinExtensionsOpIso p).hom :=
  IsPullback.isoPullback_hom_fst _

/-- The second projection retains the actual opposite point identification. -/
theorem oppositeCoconeFiberIso_hom_snd (p : K ⟶ X) (x : X _⦋0⦌) :
    (oppositeCoconeFiberIso p x).hom ≫ pullback.snd _ _ =
      SSet.opFunctor.map (pullback.snd (joinExtensionsProjection p) (SSet.const x)) ≫
        (SSet.stdSimplex.opIso ⦋0⦌).hom :=
  IsPullback.isoPullback_hom_snd _

end

end LeanFormalizations.Quasicategories
