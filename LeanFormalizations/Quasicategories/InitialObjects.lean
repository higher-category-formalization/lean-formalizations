module

public import LeanFormalizations.Quasicategories.FinalObjects

/-!
# Initial and zero vertices

Initiality is finality in the simplicial opposite. Reversal gives the dual of the
boundary condition in HTT Definition 1.2.12.3. For quasicategories, HTT Proposition
1.2.12.4 and Remark 1.2.12.6 identify the condition with initiality.
The zero and pointed predicates implement Higher Algebra Definition 1.1.1.1
when the ambient simplicial set is a quasicategory.
-/

@[expose] public section

open CategoryTheory Opposite
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

/-- A vertex is initial when the corresponding vertex in the simplicial opposite is final. -/
def IsInitial (X : SSet.{u}) (x : X _⦋0⦌) : Prop :=
  IsFinal X.op (SSet.opObjEquiv.symm x)

/-- A zero vertex is both initial and final. -/
def IsZero (X : SSet.{u}) (x : X _⦋0⦌) : Prop :=
  IsInitial X x ∧ IsFinal X x

/-- A simplicial set is pointed in the higher-categorical sense when it has a zero vertex. -/
def IsPointed (X : SSet.{u}) : Prop :=
  ∃ x : X _⦋0⦌, IsZero X x

/-- Vertex zero of the boundary of the standard simplex of dimension `n + 1`. -/
def boundaryFirstVertex (n : ℕ) : (∂Δ[n + 1] : SSet.{u}) _⦋0⦌ :=
  ⟨SSet.stdSimplex.obj₀Equiv.symm 0, by
    rw [SSet.boundary_obj_eq_univ 0 (n + 1) (Nat.succ_pos n)]
    trivial⟩

/-- Reversing a standard simplex identifies its opposite boundary with the same boundary. -/
def opBoundaryIso (n : ℕ) :
    (∂Δ[n] : SSet.{u}).op ≅ (∂Δ[n] : SSet.{u}) := by
  let A := (∂Δ[n] : (Δ[n] : SSet.{u}).Subcomplex).op
  let e := SSet.stdSimplex.opIso.{u} ⦋n⦌
  let B := A.preimage e.inv
  let f : (A : SSet.{u}) ⟶ (B : SSet.{u}) :=
    SSet.Subcomplex.lift (A.ι ≫ e.hom) (by
      rw [← SSet.Subcomplex.image_eq_range, ← SSet.Subcomplex.preimage_inv,
        IsIso.inv_eq_of_hom_inv_id e.hom_inv_id])
  have hf : f ≫ B.ι = A.ι ≫ e.hom := SSet.Subcomplex.lift_ι _ _
  have hg : A.fromPreimage e.inv ≫ A.ι = B.ι ≫ e.inv :=
    SSet.Subcomplex.fromPreimage_ι _ _
  let E : (A : SSet.{u}) ≅ (B : SSet.{u}) :=
    { hom := f
      inv := A.fromPreimage e.inv
      hom_inv_id := (cancel_mono A.ι).1 (by
        rw [Category.assoc, hg, ← Category.assoc, hf, Category.assoc]
        simp)
      inv_hom_id := (cancel_mono B.ι).1 (by
        rw [Category.assoc, hf, ← Category.assoc, hg, Category.assoc]
        simp) }
  exact E ≪≫ SSet.Subcomplex.eqToIso (SSet.op_boundary n)

private theorem opBoundaryIso_inv_ι (n : ℕ) :
    (opBoundaryIso n).inv ≫ SSet.opFunctor.{u}.map (∂Δ[n]).ι =
      (∂Δ[n]).ι ≫ (SSet.stdSimplex.opIso.{u} ⦋n⦌).inv := by
  change ((SSet.Subcomplex.eqToIso (SSet.op_boundary n)).inv ≫
      (∂Δ[n]).op.fromPreimage (SSet.stdSimplex.opIso.{u} ⦋n⦌).inv) ≫ (∂Δ[n]).op.ι = _
  rw [Category.assoc, SSet.Subcomplex.fromPreimage_ι, ← Category.assoc,
    SSet.Subcomplex.eqToIso_inv,
    SSet.Subcomplex.homOfLE_ι]

/-- The opposite-boundary comparison commutes with the actual boundary inclusion. -/
theorem opBoundaryIso_hom_ι (n : ℕ) :
    (opBoundaryIso n).hom ≫ (∂Δ[n]).ι =
      SSet.opFunctor.{u}.map (∂Δ[n]).ι ≫ (SSet.stdSimplex.opIso.{u} ⦋n⦌).hom := by
  symm
  apply (opBoundaryIso n).inv_comp_eq.mp
  rw [← Category.assoc, opBoundaryIso_inv_ι, Category.assoc, Iso.inv_hom_id, Category.comp_id]

private theorem opBoundary_last (n : ℕ) :
    SSet.opObjEquiv ((opBoundaryIso.{u} (n + 1)).inv.app (op ⦋0⦌)
      (boundaryLastVertex n)) = boundaryFirstVertex n := by
  apply Subtype.ext
  have h := ConcreteCategory.congr_hom (congr_app (opBoundaryIso_inv_ι.{u} (n + 1))
    (op ⦋0⦌)) (boundaryLastVertex n)
  change SSet.opObjEquiv.symm
    (SSet.opObjEquiv ((opBoundaryIso (n + 1)).inv.app (op ⦋0⦌)
      (boundaryLastVertex n))).val =
    (SSet.stdSimplex.opIso.{u} ⦋n + 1⦌).inv.app (op ⦋0⦌) (boundaryLastVertex n).val at h
  rw [← Equiv.apply_eq_iff_eq SSet.opObjEquiv.symm, h]
  apply SSet.opObjEquiv.injective
  rw [Equiv.apply_symm_apply]
  apply SSet.stdSimplex.ext
  intro i
  rw [SSet.stdSimplex.opIso_inv_app_hom_apply, SSet.stdSimplex.opObjEquiv_opObjEquiv_symm_apply]
  change (Fin.last (n + 1)).rev = 0
  exact Fin.rev_last (n + 1)

private def opFullyFaithful : SSet.opFunctor.{u}.FullyFaithful :=
  SSet.opEquivalence.fullyFaithfulFunctor

/-- Initiality is equivalent to filling every positive-dimensional boundary
whose first vertex maps to the given vertex. -/
theorem isInitial_iff_boundary {X : SSet.{u}} {x : X _⦋0⦌} :
    IsInitial X x ↔
      ∀ (n : ℕ) (f : (∂Δ[n + 1] : SSet.{u}) ⟶ X),
        f.app (op ⦋0⦌) (boundaryFirstVertex n) = x →
          ∃ g : Δ[n + 1] ⟶ X, ∂Δ[n + 1].ι ≫ g = f := by
  constructor
  · intro h n f hf
    let e := SSet.stdSimplex.opIso.{u} ⦋n + 1⦌
    have hx : ((opBoundaryIso (n + 1)).inv ≫ SSet.opFunctor.map f).app (op ⦋0⦌)
        (boundaryLastVertex n) = SSet.opObjEquiv.symm x := by
      simp only [NatTrans.comp_app, comp_apply, SSet.opFunctor_map, opBoundary_last, hf]
    obtain ⟨g, hg⟩ := h n _ hx
    refine ⟨opFullyFaithful.preimage (e.hom ≫ g), opFullyFaithful.map_injective ?_⟩
    rw [Functor.map_comp, opFullyFaithful.map_preimage, ← Category.assoc, ← opBoundaryIso_hom_ι,
      Category.assoc, hg]
    simp
  · intro h n f hf
    let e := SSet.stdSimplex.opIso.{u} ⦋n + 1⦌
    let f' : (∂Δ[n + 1] : SSet.{u}) ⟶ X :=
      opFullyFaithful.preimage ((opBoundaryIso (n + 1)).hom ≫ f)
    have hmap : (opBoundaryIso (n + 1)).inv ≫ SSet.opFunctor.map f' = f := by
      rw [show SSet.opFunctor.map f' = (opBoundaryIso (n + 1)).hom ≫ f from
        opFullyFaithful.map_preimage _]
      simp
    have hx : f'.app (op ⦋0⦌) (boundaryFirstVertex n) = x := by
      have hv := ConcreteCategory.congr_hom (congr_app hmap (op ⦋0⦌)) (boundaryLastVertex n)
      apply SSet.opObjEquiv.symm.injective
      simpa only [NatTrans.comp_app, comp_apply, SSet.opFunctor_map, opBoundary_last, hf] using hv
    obtain ⟨g, hg⟩ := h n f' hx
    refine ⟨e.inv ≫ SSet.opFunctor.map g, ?_⟩
    rw [← Category.assoc, ← opBoundaryIso_inv_ι, Category.assoc, ← Functor.map_comp, hg, hmap]

/-- An initial vertex has an outgoing edge to every vertex. -/
theorem IsInitial.exists_hom {X : SSet.{u}} {x : X _⦋0⦌} (hx : IsInitial X x)
    (y : X _⦋0⦌) : ∃ e : X _⦋1⦌, X.δ 1 e = x ∧ X.δ 0 e = y := by
  obtain ⟨e, h₁, h₀⟩ := IsFinal.exists_hom hx (SSet.opObjEquiv.symm y)
  refine ⟨SSet.opObjEquiv e, ?_, ?_⟩
  · simpa [SSet.op_δ] using congrArg SSet.opObjEquiv h₀
  · simpa [SSet.op_δ] using congrArg SSet.opObjEquiv h₁

example :
    IsInitial (Δ[1] : SSet.{u}) (SSet.stdSimplex.obj₀Equiv.symm 0) := by
  apply isInitial_iff_boundary.mpr
  intro n f hf
  let e := SSet.stdSimplex.opIso.{u} ⦋1⦌
  have hx : ((opBoundaryIso (n + 1)).inv ≫ SSet.opFunctor.map f ≫ e.hom).app (op ⦋0⦌)
      (boundaryLastVertex n) = SSet.stdSimplex.obj₀Equiv.symm 1 := by
    simp only [NatTrans.comp_app, comp_apply, SSet.opFunctor_map, opBoundary_last, hf]
    change SSet.stdSimplex.opObjEquiv
      (SSet.opObjEquiv.symm (SSet.stdSimplex.obj₀Equiv.symm 0)) = _
    apply SSet.stdSimplex.ext
    intro i
    rw [SSet.stdSimplex.opObjEquiv_apply, Equiv.apply_symm_apply]
    rfl
  obtain ⟨g, hg⟩ := isFinal_stdSimplexOne_one n _ hx
  let eₙ := SSet.stdSimplex.opIso.{u} ⦋n + 1⦌
  refine ⟨opFullyFaithful.preimage (eₙ.hom ≫ g ≫ e.inv), opFullyFaithful.map_injective ?_⟩
  rw [Functor.map_comp, opFullyFaithful.map_preimage, ← Category.assoc, ← opBoundaryIso_hom_ι,
    Category.assoc, reassoc_of% hg]
  simp

example : ¬IsInitial (Δ[1] : SSet.{u}) (SSet.stdSimplex.obj₀Equiv.symm 1) := by
  intro h
  obtain ⟨e, he₁, he₀⟩ := h.exists_hom (SSet.stdSimplex.obj₀Equiv.symm 0)
  have hm := SSet.stdSimplex.monotone_apply e (show (0 : Fin 2) ≤ 1 by decide)
  have h0 := congrArg SSet.stdSimplex.obj₀Equiv he₁
  have h1 := congrArg SSet.stdSimplex.obj₀Equiv he₀
  change e 0 = 1 at h0
  change e 1 = 0 at h1
  change e 0 ≤ e 1 at hm
  rw [h0, h1] at hm
  exact (by decide : ¬(1 : Fin 2) ≤ 0) hm

end LeanFormalizations.Quasicategories
