module

public import LeanFormalizations.Quasicategories.FirstOuterHornPrism
public import LeanFormalizations.Quasicategories.InitialPrismFiberLift
public import LeanFormalizations.Quasicategories.HomotopyGroupoidCriterion

import LeanFormalizations.Quasicategories.OppositeCoconeFibers
import LeanFormalizations.Quasicategories.EquivalenceCoreUniversalProperty
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Terminal

/-!
# The trivial vertex-fiber criterion for one-sided fibrations

In positive dimension, the initial prism is the union of the boundary cylinder
and the lower face. Swapping the cylinder factors lets us use the relative first
outer horn prism. Its distinguished edge factors through the initial vertex
fiber, which is Kan. Restricting the prism filler to the upper endpoint gives
the original boundary lift. Simplicial opposition gives the left-sided form.

[HTT Lemma 2.1.3.4](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec1-leftfib.tex#L459-L484)
-/

public section

open CategoryTheory Limits MonoidalCategory BraidedCategory MorphismProperty Opposite
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

open SSet

private theorem firstOneHorn_eq_lowerFace :
    horn.{u} 1 (0 : Fin 2) = stdSimplex.face {0} := by
  have hface : ({(1 : Fin 2)} : Finset (Fin 2))ᶜ = {0} := by decide
  rw [← hface]
  apply le_antisymm _ (face_le_horn 1 0 (by decide))
  rw [horn_eq_iSup]
  apply iSup_le
  rintro ⟨k, hk⟩
  fin_cases k
  · exact (hk rfl).elim
  · exact le_rfl

private abbrev swappedPrism (n : ℕ) := (horn.{u} 1 0).unionProd (boundary (n + 1))

private def prismSwap (n : ℕ) :
    (swappedPrism.{u} n : SSet) ⟶ (standardCylinderInitialPrism (n + 1) : SSet) :=
  Subcomplex.lift ((swappedPrism n).ι ≫ (β_ (Δ[1] : SSet.{u}) Δ[n + 1]).hom) (by
    intro m x hx
    obtain ⟨⟨⟨a, b⟩, hab⟩, rfl⟩ := hx
    have h := (Subcomplex.mem_unionProd_iff (horn.{u} 1 0) (boundary (n + 1))
      (show (Δ[1] ⊗ Δ[n + 1] : SSet.{u}).obj m from ⟨a, b⟩)).1 hab
    rw [firstOneHorn_eq_lowerFace] at h
    exact (Subcomplex.mem_unionProd_iff (boundary (n + 1)) (stdSimplex.face {0})
      (show (Δ[n + 1] ⊗ Δ[1] : SSet.{u}).obj m from ⟨b, a⟩)).2 h.symm)

private theorem prismSwap_ι (n : ℕ) :
    prismSwap.{u} n ≫ (standardCylinderInitialPrism (n + 1)).ι =
      (swappedPrism n).ι ≫ (β_ (Δ[1] : SSet.{u}) Δ[n + 1]).hom := rfl

private def cornerMap (n : ℕ) : (Δ[1] : SSet.{u}) ⟶ (swappedPrism n : SSet) :=
  yonedaEquiv.symm (firstOuterHornPrismCorner 0 n)

private theorem cornerMap_swap_ι (n : ℕ) :
    cornerMap.{u} n ≫ (swappedPrism n).ι ≫ (β_ (Δ[1] : SSet.{u}) Δ[n + 1]).hom =
      CartesianMonoidalCategory.lift
        (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin (n + 2)))) (𝟙 (Δ[1] : SSet.{u})) := by
  apply yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, cornerMap, Equiv.apply_symm_apply]
  change (((β_ (Δ[1] : SSet.{u}) Δ[n + 1]).hom.app _)
      (firstOuterHornPrismCorner.{u} 0 n).1) = _
  rw [firstOuterHornPrismCorner_val]
  apply Prod.ext
  · rfl
  · apply stdSimplex.ext
    intro i
    fin_cases i <;> rfl

private theorem stdQuasicategory (n : ℕ) : Quasicategory (Δ[n] : SSet.{u}) := by
  let e := stdSimplex.isoNerve.{u} n
  constructor
  intro d j f h0 hd
  obtain ⟨g, hg⟩ := Quasicategory.hornFilling h0 hd (f ≫ e.hom)
  exact ⟨g ≫ e.inv, by rw [← Category.assoc, ← hg]; simp⟩

/-- A positive-dimensional boundary square over a right fibration lifts when
the fiber over the first vertex of its base simplex has trivial Kan terminal map. -/
theorem hasLift_positiveBoundary_of_trivial_initialFiber
    {X Y : SSet.{u}} (p : X ⟶ Y) (hp : rightFibrations p) (n : ℕ)
    {a : (∂Δ[n + 1] : SSet.{u}) ⟶ X} {g : Δ[n + 1] ⟶ Y}
    (sq : CommSq a (boundary (n + 1)).ι p g)
    (hv : (monomorphisms SSet.{u}).rlp (terminal.from (pullback p
      ((SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin (n + 2))) : Δ[0] ⟶ Δ[n + 1]) ≫ g)))) :
    sq.HasLift := by
  let v : (Δ[0] : SSet.{u}) ⟶ Δ[n + 1] := SSet.const (stdSimplex.obj₀Equiv.symm 0)
  let collapse := standardSimplexCylinderCollapse.{u} (n + 1)
  let A := swappedPrism.{u} n
  let swap := (β_ (Δ[1] : SSet.{u}) Δ[n + 1]).hom
  let q := pullback.snd p g
  let k := cornerMap.{u} n
  obtain ⟨l, hUpper, hl⟩ := exists_initialPrismLift_of_rightFibrations p hp (n + 1) g a sq.w hv
  let f : (A : SSet) ⟶ pullback p g :=
    pullback.lift (prismSwap n ≫ l) (A.ι ≫ swap ≫ collapse) (by
      rw [Category.assoc, hl, ← Category.assoc (prismSwap n), prismSwap_ι]
      simp only [Category.assoc, A, swap, collapse])
  have hCorner : k ≫ A.ι ≫ swap ≫ collapse = (SSet.const (stdSimplex.obj₀Equiv.symm 0) :
      (Δ[1] : SSet.{u}) ⟶ Δ[0]) ≫ v := by
    calc
      k ≫ A.ι ≫ swap ≫ collapse = (k ≫ A.ι ≫ swap) ≫ collapse := by
        simp only [Category.assoc]
      _ = _ := by
        dsimp only [k, A, swap, collapse]
        rw [cornerMap_swap_ι, standardSimplexCylinderCollapse_initialEdge, SSet.comp_const]
  let c : (Δ[1] : SSet.{u}) ⟶ Δ[0] := SSet.const (stdSimplex.obj₀Equiv.symm 0)
  let toFiber : (Δ[1] : SSet.{u}) ⟶ pullback p (v ≫ g) :=
    pullback.lift (k ≫ f ≫ pullback.fst p g) c (by
      simp only [Category.assoc, pullback.condition, f, pullback.lift_snd_assoc]
      simpa only [Category.assoc] using congrArg (· ≫ g) hCorner)
  let fiberToBaseChange : pullback p (v ≫ g) ⟶ pullback p g :=
    pullback.lift (pullback.fst p (v ≫ g)) (pullback.snd p _ ≫ v) (by
      rw [Category.assoc, pullback.condition])
  have hFactor : toFiber ≫ fiberToBaseChange = k ≫ f := by
    apply pullback.hom_ext
    · simp [fiberToBaseChange, toFiber]
    · simpa only [Category.assoc, fiberToBaseChange, pullback.lift_snd,
        toFiber, pullback.lift_snd_assoc, f] using hCorner.symm
  let : KanComplex (pullback p (v ≫ g)) := (rightFibrations_terminal_iff_kanComplex _).1 (by
    intro V W i hi
    cases hi
    exact hv _ inferInstance)
  have hfiber : Nonempty (Edge.mk' (yonedaEquiv toFiber)).InvStruct :=
    edge_mem_equivalenceCore_iff.mp
      (range_le_equivalenceCore_of_kanComplex (𝟙 _) (op ⦋1⦌) ⟨_, rfl⟩)
  have hEdge : Nonempty (Edge.mk' (f.app (op ⦋1⦌) (firstOuterHornPrismCorner 0 n))).InvStruct := by
    obtain ⟨inv⟩ := hfiber
    have he : ((Edge.mk' (SSet.yonedaEquiv toFiber)).map fiberToBaseChange).edge =
        f.app (op ⦋1⦌) (firstOuterHornPrismCorner 0 n) := by
      change fiberToBaseChange.app _ (SSet.yonedaEquiv toFiber) = _
      rw [← SSet.yonedaEquiv_comp, hFactor, SSet.yonedaEquiv_comp]
      simp only [k, cornerMap, Equiv.apply_symm_apply]
    exact ⟨(inv.map fiberToBaseChange).ofEq he⟩
  let : Quasicategory (Δ[n + 1] : SSet.{u}) := stdQuasicategory _
  let : InnerFibration q := (innerFibration_iff q).2
    (rightFibrations_le_innerFibrations q (rightFibrations.pullback_snd p g hp))
  let prismSq : CommSq f A.ι q (swap ≫ collapse) := ⟨by simp [f, q]⟩
  obtain ⟨lift⟩ := (hasLift_firstOuterHornPrism_of_invStruct q 0 n prismSq hEdge).exists_lift
  let top : (Δ[n + 1] : SSet.{u}) ⟶ Δ[1] ⊗ Δ[n + 1] :=
    SSet.ι₁ ≫ (β_ (Δ[1] : SSet.{u}) Δ[n + 1]).inv
  refine CommSq.HasLift.mk' ⟨top ≫ lift.l ≫ pullback.fst p g, ?_, ?_⟩
  · let topBoundary : (∂Δ[n + 1] : SSet.{u}) ⟶ (A : SSet) :=
      Subcomplex.lift ((boundary (n + 1)).ι ≫ top) (by
        intro m z hz
        obtain ⟨b, rfl⟩ := hz
        apply (Subcomplex.mem_unionProd_iff _ _ _).2
        exact Or.inl b.property)
    have hTop : topBoundary ≫ prismSwap n =
        SSet.ι₁ ≫ Subcomplex.unionProd.ι₂ (boundary (n + 1)) (stdSimplex.face {0}) := by
      apply (cancel_mono (standardCylinderInitialPrism (n + 1)).ι).1
      rw [Category.assoc, prismSwap_ι, ← Category.assoc topBoundary,
        show topBoundary ≫ (swappedPrism n).ι = (boundary (n + 1)).ι ≫ top from rfl]
      simp only [top, Category.assoc, Iso.inv_hom_id, Category.comp_id]
      change (boundary (n + 1)).ι ≫ SSet.ι₁ = SSet.ι₁ ≫ (boundary (n + 1)).ι ▷ Δ[1]
      exact (SSet.ι₁_comp (boundary (n + 1)).ι).symm
    calc
      (boundary (n + 1)).ι ≫ top ≫ lift.l ≫ pullback.fst p g =
          topBoundary ≫ (A.ι ≫ lift.l) ≫ pullback.fst p g := by
        have hIncl : topBoundary ≫ A.ι = (boundary (n + 1)).ι ≫ top := rfl
        simpa only [Category.assoc] using congrArg (· ≫ lift.l ≫ pullback.fst p g) hIncl.symm
      _ = a := by
        rw [lift.fac_left]
        dsimp only [f]
        rw [pullback.lift_fst, ← Category.assoc, hTop]
        exact hUpper
  · calc
      (top ≫ lift.l ≫ pullback.fst p g) ≫ p = top ≫ (lift.l ≫ q) ≫ g := by
        simp only [Category.assoc, pullback.condition, q]
      _ = g := by
        rw [lift.fac_right]
        simp only [top, swap, Category.assoc, Iso.inv_hom_id_assoc, ← Category.assoc SSet.ι₁,
          collapse, (standardSimplexCylinderCollapse_endpoints (n + 1)).2, Category.id_comp]

/-- A right fibration with trivial Kan vertex fibers lifts against all monomorphisms. -/
theorem rlp_monomorphisms_of_rightFibrations_of_trivial_vertexFibers
    {X Y : SSet.{u}} (p : X ⟶ Y) (hp : rightFibrations p)
    (hv : ∀ v : (Δ[0] : SSet.{u}) ⟶ Y,
      (monomorphisms SSet.{u}).rlp (terminal.from (pullback p v))) :
    (monomorphisms SSet.{u}).rlp p := by
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  cases n with
  | zero =>
    apply hasLiftingProperty_boundaryZero_of_nonempty_fibers
    intro g
    let K := pullback p g
    have hInitial : Limits.IsInitial (∂Δ[0] : SSet.{u}) := by
      rw [boundary_zero]
      exact Subcomplex.isInitialBot
    let sq : CommSq (hInitial.to K) (boundary 0).ι (terminal.from K) (terminal.from _) :=
      ⟨terminalIsTerminal.hom_ext _ _⟩
    obtain ⟨fill⟩ := ((hv g _ inferInstance).sq_hasLift sq).exists_lift
    exact ⟨SSet.yonedaEquiv fill.l⟩
  | succ n =>
    refine ⟨fun {a g} sq ↦ hasLift_positiveBoundary_of_trivial_initialFiber p hp n sq ?_⟩
    exact hv _

private theorem rlp_monomorphisms_op_iff {X Y : SSet.{u}} (p : X ⟶ Y) :
    (monomorphisms SSet.{u}).rlp (opFunctor.map p) ↔ (monomorphisms SSet.{u}).rlp p := by
  let : opFunctor.{u}.IsEquivalence := opEquivalence.isEquivalence_functor
  constructor
  · intro h A B i hi
    let : Mono i := hi
    exact (opFunctor.hasLiftingProperty_iff_of_isEquivalence i p).1
      (h (opFunctor.map i) inferInstance)
  · intro h A B i hi
    let : Mono i := hi
    have hh : HasLiftingProperty (opFunctor.map (opFunctor.map i)) (opFunctor.map p) :=
      (opFunctor.hasLiftingProperty_iff_of_isEquivalence (opFunctor.map i) p).2
        (h (opFunctor.map i) inferInstance)
    exact (HasLiftingProperty.iff_of_arrow_iso_left
      (Arrow.isoOfNatIso opFunctorCompOpFunctorIso (Arrow.mk i)) _).1 hh

/-- HTT Lemma 2.1.3.4: a left fibration with trivial Kan vertex fibers is a trivial Kan fibration. -/
theorem rlp_monomorphisms_of_leftFibrations_of_trivial_vertexFibers
    {X Y : SSet.{u}} (p : X ⟶ Y) (hp : leftFibrations p)
    (hv : ∀ v : (Δ[0] : SSet.{u}) ⟶ Y,
      (monomorphisms SSet.{u}).rlp (terminal.from (pullback p v))) :
    (monomorphisms SSet.{u}).rlp p := by
  apply (rlp_monomorphisms_op_iff p).1
  apply rlp_monomorphisms_of_rightFibrations_of_trivial_vertexFibers _
    ((leftFibrations_iff_op_rightFibrations p).1 hp)
  intro g
  let x := opObjEquiv (SSet.yonedaEquiv g)
  have hg : (SSet.const (opObjEquiv.symm x) : (Δ[0] : SSet.{u}) ⟶ Y.op) = g := by
    simp only [x, Equiv.symm_apply_apply, ← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  rw [← hg]
  let v : (Δ[0] : SSet.{u}) ⟶ Y := SSet.const x
  let : opFunctor.{u}.IsEquivalence := opEquivalence.isEquivalence_functor
  let e := oppositeVertexFiberIso p x
  let eTerminal := PreservesTerminal.iso opFunctor.{u}
  have hmap := (rlp_monomorphisms_op_iff (terminal.from (pullback p v))).2 (hv v)
  have hcomp := ((monomorphisms SSet.{u}).rlp).comp_mem _ eTerminal.hom hmap
    (rlp_of_isIso _ _)
  apply (((monomorphisms SSet.{u}).rlp).cancel_left_of_respectsIso e.hom _).1
  convert hcomp using 1
  exact terminalIsTerminal.hom_ext _ _

end LeanFormalizations.Quasicategories
