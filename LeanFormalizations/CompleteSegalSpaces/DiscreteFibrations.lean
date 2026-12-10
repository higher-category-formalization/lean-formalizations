module

public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations

/-!
# Kan fibrations between discrete simplicial sets

Every face of a positive-dimensional horn contains the vertex indexed by its
missing face. Maps to a constant simplicial set are therefore determined by
their value at that vertex. This supplies Kan fillers for maps between
constant simplicial sets, as used for vertically discrete examples of
Riehl–Verity's Reedy fibrancy condition (Elements, Definition E.2.1(i)).
-/

@[expose] public section

open CategoryTheory Opposite HomotopicalAlgebra
open SSet.modelCategoryQuillen
open scoped Simplicial

universe u

namespace SSet

/-- The vertex indexed by the missing face of a positive-dimensional horn. -/
def horn.distinguishedVertex {n : ℕ} (i : Fin (n + 2)) : (Λ[n + 1, i] : SSet.{u}) _⦋0⦌ := by
  refine ⟨stdSimplex.obj₀Equiv.symm i, ?_⟩
  obtain ⟨j, hj⟩ := exists_ne i
  exact face_le_horn j i hj _ (by
    rw [stdSimplex.obj₀Equiv_symm_mem_face_iff]
    simpa using Ne.symm hj)

/-- A map from a standard simplex to a constant simplicial set is constant at
its value on the identity simplex. -/
theorem stdSimplex.hom_to_const_eq {A : Type u} {n : ℕ}
    (f : (Δ[n] : SSet.{u}) ⟶ (SimplicialObject.const (Type u)).obj A) :
    f = SSet.const (yonedaEquiv f : A) :=
  yonedaEquiv.injective rfl

/-- A map from a positive-dimensional horn into a discrete simplicial set is
constant at its value on the distinguished vertex. -/
theorem horn.hom_to_const_eq {A : Type u} {n : ℕ} (i : Fin (n + 2))
    (f : (Λ[n + 1, i] : SSet.{u}) ⟶ (SimplicialObject.const (Type u)).obj A) :
    f = SSet.const (f.app _ (horn.distinguishedVertex i)) := by
  apply horn.hom_ext
  intro j hj
  obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (Ne.symm hj)
  let vertex : (Δ[0] : SSet.{u}) ⟶ Δ[n] := SSet.const (stdSimplex.obj₀Equiv.symm k)
  have hv : vertex ≫ horn.ι i j hj = yonedaEquiv.symm (horn.distinguishedVertex i) := by
    apply (cancel_mono Λ[n + 1, i].ι).mp
    rw [Category.assoc, horn.ι_ι]
    apply yonedaEquiv.injective
    rw [yonedaEquiv_comp, yonedaEquiv_comp, Equiv.apply_symm_apply]
    apply stdSimplex.obj₀Equiv.injective
    change j.succAbove k = i
    exact hk
  have happ : yonedaEquiv (vertex ≫ (horn.ι i j hj ≫ f)) =
      f.app _ (horn.distinguishedVertex i) := by
    rw [← Category.assoc, hv, yonedaEquiv_comp, Equiv.apply_symm_apply]
  rw [stdSimplex.hom_to_const_eq (horn.ι i j hj ≫ f), SSet.comp_const] at happ
  change (yonedaEquiv (horn.ι i j hj ≫ f) : A) = _ at happ
  rw [yonedaEquiv_comp, horn.yonedaEquiv_ι] at happ
  exact happ

/-- Evaluation at the distinguished vertex is a bijection for maps from a horn
into a discrete simplicial set. -/
def horn.constHomEquiv (A : Type u) {n : ℕ} (i : Fin (n + 2)) :
    ((Λ[n + 1, i] : SSet.{u}) ⟶ (SimplicialObject.const (Type u)).obj A) ≃ A where
  toFun f := f.app _ (horn.distinguishedVertex i)
  invFun a := SSet.const (Y := (SimplicialObject.const (Type u)).obj A) a
  left_inv f := (horn.hom_to_const_eq i f).symm
  right_inv _ := rfl

/-- A map of constant simplicial sets has the right lifting property against every
positive-dimensional horn. -/
theorem fibration_of_const {A B : Type u}
    (p : (SimplicialObject.const (Type u)).obj A ⟶ (SimplicialObject.const (Type u)).obj B) :
    Fibration p := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro _ _ _ hi
  simp only [J, MorphismProperty.iSup_iff] at hi
  obtain ⟨n, ⟨i⟩⟩ := hi
  constructor
  intro top bottom sq
  let x := top.app _ (horn.distinguishedVertex i)
  let lift : (Δ[n + 1] : SSet.{u}) ⟶ (SimplicialObject.const (Type u)).obj A := SSet.const x
  have htop : Λ[n + 1, i].ι ≫ lift = top := by
    rw [show lift = SSet.const x from rfl, SSet.comp_const]
    exact (horn.constHomEquiv A i).symm_apply_apply top
  refine CommSq.HasLift.mk' ⟨lift, htop, ?_⟩
  have h := ConcreteCategory.congr_hom
    (congr_app sq.w (op ⦋0⦌)) (horn.distinguishedVertex i)
  conv at h => rhs; rw [stdSimplex.hom_to_const_eq bottom]
  rw [show lift = SSet.const x from rfl, SSet.const_comp, stdSimplex.hom_to_const_eq bottom]
  exact congrArg SSet.const h

/-- A discrete Kan fibration can miss a vertex of the target. -/
example : ∃ p : (SimplicialObject.const (Type 0)).obj Unit ⟶
    (SimplicialObject.const (Type 0)).obj Bool,
    Fibration p ∧ ¬ Function.Surjective (p.app (op ⦋0⦌)) := by
  refine ⟨SSet.const false, fibration_of_const _, ?_⟩
  intro hp
  obtain ⟨_, h⟩ := hp true
  exact Bool.false_ne_true h

end SSet
