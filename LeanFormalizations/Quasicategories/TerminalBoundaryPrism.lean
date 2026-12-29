module

public import LeanFormalizations.Quasicategories.FirstOuterHornPrism

import LeanFormalizations.Quasicategories.FibrationDuality
import LeanFormalizations.Quasicategories.LastOuterHornFilling

/-!
# Lifting terminal boundary prisms

For the prism in Cisinski, *Higher Categories and Homotopical Algebra*,
Theorem 3.5.9, the last vertical edge is over the final vertex of the parameter
simplex. Ordinal reversal takes it to the corner of the first outer horn prism.
-/

public section

open CategoryTheory MonoidalCategory Opposite SSet
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

/-- The edge from `(0,n+1)` to `(1,n+1)` in the boundary arm of the prism. -/
def terminalBoundaryPrismCorner (n : ℕ) :
    ((horn 1 (1 : Fin 2)).unionProd (boundary (n + 1)) : SSet.{u}) _⦋1⦌ := by
  let t := stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋n + 1⦌ (Fin.last (n + 1)))
  refine ⟨(stdSimplex.objEquiv.symm (𝟙 ⦋1⦌), t), (Subcomplex.mem_unionProd_iff _ _ _).2
    (Or.inl ((mem_boundary_iff_notMem_range t).2 ⟨0, ?_⟩))⟩
  rintro ⟨i, hi⟩
  exact (Fin.last_pos (n := n)).ne' hi

/-- The terminal corner is the interval edge at the constant final parameter vertex. -/
theorem terminalBoundaryPrismCorner_val (n : ℕ) :
    (terminalBoundaryPrismCorner.{u} n).1 =
      (stdSimplex.objEquiv.symm (𝟙 ⦋1⦌),
        stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋n + 1⦌ (Fin.last (n + 1)))) := by
  unfold terminalBoundaryPrismCorner
  rfl

private def reversePrism (n : ℕ) :
    ((Δ[1] : SSet.{u}) ⊗ Δ[n + 1]) ≅ ((Δ[1] : SSet.{u}) ⊗ Δ[n + 1]).op :=
  ((stdSimplex.opIso ⦋1⦌).symm ⊗ᵢ (stdSimplex.opIso ⦋n + 1⦌).symm) ≪≫
    Functor.Monoidal.μIso SSet.opFunctor _ _

private theorem reversePrism_preimage (n : ℕ) :
    ((horn 1 (1 : Fin 2)).unionProd (boundary (n + 1))).op.preimage (reversePrism.{u} n).hom =
      (horn 1 (0 : Fin 2)).unionProd (boundary (n + 1)) := by
  dsimp only [reversePrism, Iso.trans_hom, tensorIso_hom, Iso.symm_hom,
    Functor.Monoidal.μIso_hom]
  rw [Subcomplex.preimage_comp, Subcomplex.preimage_op_unionProd, Subcomplex.preimage_unionProd,
    op_horn, op_boundary]
  rfl

private def reversePrismInclusion (n : ℕ) :
    Arrow.mk (SSet.opFunctor.{u}.map ((horn 1 (1 : Fin 2)).unionProd (boundary (n + 1))).ι) ≅
      Arrow.mk ((horn 1 (0 : Fin 2)).unionProd (boundary (n + 1))).ι := by
  let e := (reversePrism.{u} n).symm
  let A := ((horn.{u} 1 (1 : Fin 2)).unionProd (boundary (n + 1))).op
  let B := A.preimage e.inv
  let j : (A : SSet.{u}) ⟶ (B : SSet.{u}) :=
    Subcomplex.lift (A.ι ≫ e.hom) (by
      rw [← Subcomplex.image_eq_range, ← Subcomplex.preimage_inv,
        IsIso.inv_eq_of_hom_inv_id e.hom_inv_id])
  have hj : j ≫ B.ι = A.ι ≫ e.hom := Subcomplex.lift_ι _ _
  have hk : A.fromPreimage e.inv ≫ A.ι = B.ι ≫ e.inv := Subcomplex.fromPreimage_ι _ _
  let e' : (A : SSet.{u}) ≅ (B : SSet.{u}) :=
    { hom := j
      inv := A.fromPreimage e.inv
      hom_inv_id := (cancel_mono A.ι).1 (by
        rw [Category.assoc, hk, ← Category.assoc, hj, Category.assoc]
        simp)
      inv_hom_id := (cancel_mono B.ι).1 (by
        rw [Category.assoc, hj, ← Category.assoc, hk, Category.assoc]
        simp) }
  let C := (horn.{u} 1 (0 : Fin 2)).unionProd (boundary (n + 1))
  let h : B = C := reversePrism_preimage n
  change Arrow.mk A.ι ≅ Arrow.mk C.ι
  exact Arrow.isoMk' A.ι C.ι (e' ≪≫ Subcomplex.eqToIso h) e (by
    rw [Iso.trans_hom, Category.assoc, Subcomplex.eqToIso_hom, Subcomplex.homOfLE_ι, hj])

private theorem reversePrismInclusion_corner (n : ℕ) :
    (reversePrismInclusion.{u} n).inv.left.app (op ⦋1⦌) (firstOuterHornPrismCorner 0 n) =
      SSet.opObjEquiv.symm (terminalBoundaryPrismCorner n) := by
  apply SSet.opObjEquiv.injective
  apply Subtype.ext
  have h := ConcreteCategory.congr_hom
    (NatTrans.congr_app (Arrow.w (reversePrismInclusion.{u} n).inv) (op ⦋1⦌))
    (firstOuterHornPrismCorner 0 n)
  have h' := congrArg SSet.opObjEquiv h
  change (SSet.opObjEquiv ((reversePrismInclusion.{u} n).inv.left.app (op ⦋1⦌)
      (firstOuterHornPrismCorner 0 n))).1 =
    SSet.opObjEquiv ((reversePrism n).hom.app (op ⦋1⦌) (firstOuterHornPrismCorner 0 n).1) at h'
  rw [h', Equiv.apply_symm_apply]
  rw [firstOuterHornPrismCorner_val]
  apply Prod.ext
  · apply stdSimplex.ext
    intro i
    change SSet.opObjEquiv ((stdSimplex.opIso.{u} ⦋1⦌).inv.app (op ⦋1⦌)
      (stdSimplex.objEquiv.symm (SimplexCategory.mkOfLe (0 : Fin 2) 1 (Fin.zero_le _)))) i = i
    rw [stdSimplex.opIso_inv_app_hom_apply, stdSimplex.opObjEquiv_opObjEquiv_symm_apply]
    fin_cases i <;> rfl
  · apply stdSimplex.ext
    intro i
    change SSet.opObjEquiv ((stdSimplex.opIso.{u} ⦋n + 1⦌).inv.app (op ⦋1⦌)
      (stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋n + 1⦌ 0))) i = Fin.last _
    rw [stdSimplex.opIso_inv_app_hom_apply, stdSimplex.opObjEquiv_opObjEquiv_symm_apply]
    rfl

/-- A terminal sheet together with a positive-dimensional boundary prism lifts
over an inner fibration if its last vertical edge is an equivalence. -/
theorem hasLift_terminalBoundaryPrism_of_invStruct {X Y : SSet.{u}} [Y.Quasicategory]
    (p : X ⟶ Y) [InnerFibration p] (n : ℕ)
    {a : ((horn 1 (1 : Fin 2)).unionProd (boundary (n + 1)) : SSet.{u}) ⟶ X}
    {b : (Δ[1] : SSet.{u}) ⊗ Δ[n + 1] ⟶ Y}
    (sq : CommSq a ((horn 1 (1 : Fin 2)).unionProd (boundary (n + 1))).ι p b)
    (h : Nonempty (Edge.mk' (a.app (op ⦋1⦌) (terminalBoundaryPrismCorner n))).InvStruct) :
    sq.HasLift := by
  let F := SSet.opFunctor.{u}
  let e := reversePrismInclusion.{u} n
  let j := ((horn.{u} 1 (1 : Fin 2)).unionProd (boundary (n + 1))).ι
  let k := ((horn.{u} 1 (0 : Fin 2)).unionProd (boundary (n + 1))).ι
  let a' := e.inv.left ≫ F.map a
  let b' := e.inv.right ≫ F.map b
  have sq' : CommSq a' k (F.map p) b' := ⟨by
    dsimp only [a', b']
    rw [Category.assoc, ← Functor.map_comp, sq.w, Functor.map_comp, ← Category.assoc,
      show e.inv.left ≫ F.map j = k ≫ e.inv.right from Arrow.w e.inv, Category.assoc]⟩
  let : Y.op.Quasicategory := quasicategory_op
  let : InnerFibration (F.map p) := (innerFibration_iff _).2
    ((innerFibrations_iff_op_innerFibrations p).1 (mem_innerFibrations p))
  have h' : Nonempty (Edge.mk' (a'.app (op ⦋1⦌) (firstOuterHornPrismCorner 0 n))).InvStruct := by
    change Nonempty (Edge.mk' ((F.map a).app _ (e.inv.left.app _ _))).InvStruct
    rw [reversePrismInclusion_corner, SSet.opFunctor_map, Equiv.apply_symm_apply]
    exact nonempty_invStruct_op _ h
  obtain ⟨lift⟩ := (hasLift_firstOuterHornPrism_of_invStruct (F.map p) 0 n sq' h').exists_lift
  let ff : F.FullyFaithful := SSet.opEquivalence.fullyFaithfulFunctor
  refine CommSq.HasLift.mk' ⟨ff.preimage (e.hom.right ≫ lift.l),
    ff.map_injective ?_, ff.map_injective ?_⟩
  · change F.map (j ≫ _) = F.map a
    rw [Functor.map_comp, Functor.FullyFaithful.map_preimage, ← Category.assoc,
      show F.map j ≫ e.hom.right = e.hom.left ≫ k from (Arrow.w e.hom).symm,
      Category.assoc, lift.fac_left]
    exact Arrow.hom_inv_id_left_assoc e _
  · rw [Functor.map_comp, Functor.FullyFaithful.map_preimage, Category.assoc, lift.fac_right]
    exact Arrow.hom_inv_id_right_assoc e _

end LeanFormalizations.Quasicategories
