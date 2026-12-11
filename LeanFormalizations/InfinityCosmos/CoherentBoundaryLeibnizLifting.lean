module

public import LeanFormalizations.InfinityCosmos.LeibnizIsofibrations

import LeanFormalizations.CompleteSegalSpaces.OrdinalGroupoidCore
import LeanFormalizations.Quasicategories.CoherentIsomorphismExtensions
import LeanFormalizations.Quasicategories.CoherentSourceLeftAnodyne
import LeanFormalizations.Quasicategories.EquivalenceCoreInnerFibration
import LeanFormalizations.Quasicategories.FirstOuterHornPrism
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct
import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction

/-!
# Coherent isomorphism lifting for quasicategory Leibniz cotensors

After fixing a coherent interval in the base of a positive boundary cotensor,
its pullback is a left fibration. Inner horns follow from the Leibniz inner
fibration theorem, and first outer horns transpose to the relative prism.
The fixed interval supplies an inverse for the corner edge of the prism.
Left lifting of the coherent source and the boundary reduction give the
isofibration result of Riehl–Verity D.5.2(i)–(ii).

The relative transposition adapts Brendan Murphy's Apache-2.0 Atoms
`FunctionSpace.lean` at `e37fd87c8cbf74b8447e5bdc11080afe75447019`.
[Boundary cotensor lifting](https://github.com/Shamrock-Frost/atoms-formal/blob/e37fd87c8cbf74b8447e5bdc11080afe75447019/Atoms/ForMathlib/AlgebraicTopology/Quasicategory/FunctionSpace.lean#L278-L352)
-/

public section

open CategoryTheory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

open SSet LeanFormalizations.CompleteSegalSpaces

private theorem nonempty_invStruct_coherentIso_app {X : SSet.{u}} (f : coherentIso.{u} ⟶ X)
    (e : coherentIso.{u} _⦋1⦌) : Nonempty (Edge.mk' (f.app (op ⦋1⦌) e)).InvStruct := by
  apply edge_mem_equivalenceCore_iff.mp
  apply ordinalGroupoidNerve_range_le_equivalenceCore (ordinalGroupoidOneIso.hom ≫ f)
  refine ⟨ordinalGroupoidOneIso.inv.app _ e, ?_⟩
  have he := ConcreteCategory.congr_hom (NatTrans.congr_app ordinalGroupoidOneIso.inv_hom_id (op ⦋1⦌)) e
  exact congrArg (fun x ↦ f.app (op ⦋1⦌) x) he

private theorem boundaryConstEdge_app {K : SSet.{u}} {n : ℕ} (s : (∂Δ[n + 1] : SSet.{u}) _⦋1⦌)
    (hs : s.1 0 = s.1 1) (x : K _⦋1⦌) :
    (stdSimplex.isTerminalObj₀.from K ≫
      SSet.yonedaEquiv.symm ((∂Δ[n + 1] : SSet.{u}).δ 1 s)).app _ x = s := by
  apply Subtype.ext
  apply stdSimplex.ext
  intro i
  fin_cases i
  · rfl
  · exact hs

private theorem leftFibrations_coherentBoundaryPullback {X Y : SSet.{u}} [Y.Quasicategory]
    (p : X ⟶ Y) [InnerFibration p] (n : ℕ)
    (sq : internalHom.PullbackObjObj (boundary.{u} (n + 1)).ι p) (b : coherentIso.{u} ⟶ sq.pt) :
    leftFibrations (pullback.snd sq.π b) := by
  have hsq : InnerFibration sq.π := innerFibration_pullbackObjObjπ sq
  let q := pullback.snd sq.π b
  let : InnerFibration q := (innerFibration_iff q).2
    (MorphismProperty.pullback_snd (P := innerFibrations) _ _ ((innerFibration_iff _).1 hsq))
  have hFirst (m : ℕ) : HasLiftingProperty (horn (m + 1) 0).ι q := by
    refine ⟨fun {a c} hSq ↦ ?_⟩
    let adj := MonoidalClosed.internalHomAdjunction₂ (C := SSet.{u})
    have h : (a ≫ pullback.fst _ _) ≫ sq.π = (horn (m + 1) 0).ι ≫ c ≫ b := by
      rw [Category.assoc, pullback.condition, ← Category.assoc, hSq.w, Category.assoc]
    let beta : Arrow.mk (horn (m + 1) 0).ι ⟶ Arrow.mk sq.π := Arrow.homMk _ _ h
    let prod := (Subcomplex.unionProd.pushoutObjObj Λ[m + 1, 0] ∂Δ[n + 1]).flipTensor
    let alpha := (adj.arrowHomEquiv prod sq).symm beta
    have hBoundary : prod.inr ≫ alpha.left =
        ((∂Δ[n + 1] : SSet.{u}) ◁ c) ≫ adj.homEquiv.symm (b ≫ sq.fst) :=
      (adj.inr_arrowHomEquiv_symm_apply_left prod sq beta).trans
        ((congrArg _ (Category.assoc _ _ _)).trans (adj.homEquiv_symm_naturality_two _ _))
    have prismSq : CommSq alpha.left ((horn (m + 1) 0).unionProd (boundary (n + 1))).ι p
        ((β_ _ _).hom ≫ alpha.right) := ⟨(Arrow.w alpha).trans (Category.assoc _ _ _)⟩
    let corner := firstOuterHornPrismCorner.{u} m n
    let v : (∂Δ[n + 1] : SSet.{u}) _⦋1⦌ :=
      ⟨stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋n + 1⦌ 0), by
        intro hs
        obtain ⟨j, hj⟩ := hs (Fin.last (n + 1))
        change (0 : Fin (n + 2)) = Fin.last (n + 1) at hj
        exact Fin.last_pos.ne hj⟩
    let t : ((∂Δ[n + 1] : SSet.{u}) ⊗ Δ[m + 1]) _⦋1⦌ := (v, corner.1.1)
    have hCorner : prod.inr.app (op ⦋1⦌) t = corner := by
      apply Subtype.ext
      change (corner.1.1, v.1) = corner.1
      exact Prod.ext rfl (congrArg Prod.snd (firstOuterHornPrismCorner_val m n)).symm
    let e := c.app (op ⦋1⦌) corner.1.1
    let f : (∂Δ[n + 1] : SSet.{u}) ⊗ coherentIso.{u} ⟶ X := adj.homEquiv.symm (b ≫ sq.fst)
    let sectionAtZero : coherentIso.{u} ⟶ (∂Δ[n + 1] : SSet.{u}) ⊗ coherentIso.{u} :=
      CartesianMonoidalCategory.lift (stdSimplex.isTerminalObj₀.from _ ≫
        SSet.yonedaEquiv.symm ((∂Δ[n + 1] : SSet.{u}).δ 1 v)) (𝟙 _)
    have hSection : sectionAtZero.app (op ⦋1⦌) e = (v, e) :=
      Prod.ext (boundaryConstEdge_app v rfl e) rfl
    have hEval : alpha.left.app (op ⦋1⦌) (prod.inr.app (op ⦋1⦌) t) = f.app (op ⦋1⦌) (v, e) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hBoundary (op ⦋1⦌)) t
    have hEdge : alpha.left.app (op ⦋1⦌) corner = (sectionAtZero ≫ f).app (op ⦋1⦌) e :=
      (congrArg (fun z ↦ alpha.left.app (op ⦋1⦌) z) hCorner).symm.trans
        (hEval.trans (congrArg (fun z ↦ f.app (op ⦋1⦌) z) hSection).symm)
    obtain ⟨l⟩ := (hasLift_firstOuterHornPrism_of_invStruct p m n prismSq
      (hEdge ▸ nonempty_invStruct_coherentIso_app (sectionAtZero ≫ f) e)).exists_lift
    let L : Arrow.LiftStruct alpha :=
      ⟨(β_ _ _).inv ≫ l.l, (Category.assoc _ _ _).trans
        ((congrArg (_ ≫ ·) (Iso.hom_inv_id_assoc _ _)).trans l.fac_left),
        (Category.assoc _ _ _).trans ((congrArg _ l.fac_right).trans (Iso.inv_hom_id_assoc _ _))⟩
    let L' := adj.liftStructEquiv prod sq alpha L
    have hBeta : adj.arrowHomEquiv prod sq alpha = beta := Equiv.apply_symm_apply _ _
    have hl : (horn (m + 1) 0).ι ≫ L'.l = a ≫ pullback.fst _ _ :=
      L'.fac_left.trans (congrArg (fun φ ↦ φ.left) hBeta)
    have hr : L'.l ≫ sq.π = c ≫ b := L'.fac_right.trans (congrArg (fun φ ↦ φ.right) hBeta)
    exact ⟨⟨⟨pullback.lift L'.l c hr, pullback.hom_ext
      (by rw [Category.assoc, pullback.lift_fst, hl])
      (by rw [Category.assoc, pullback.lift_snd, hSq.w]), pullback.lift_snd _ _ _⟩⟩⟩
  rintro _ _ _ @⟨m, i, hi⟩
  by_cases hZero : i = 0
  · subst i
    exact hFirst m
  · exact mem_innerFibrations q _ (horn_ι_mem_innerHornInclusions (Fin.pos_iff_ne_zero.2 hZero) hi)

/-- The Leibniz cotensor of an inner fibration along a positive simplex boundary lifts
against the source of the walking coherent isomorphism. -/
theorem hasLiftingProperty_coherentSource_leibnizCotensor_positive_boundary
    {X Y : SSet.{u}} [Y.Quasicategory] (p : X ⟶ Y) [InnerFibration p] (n : ℕ)
    (sq : internalHom.PullbackObjObj (boundary.{u} (n + 1)).ι p) :
    HasLiftingProperty coherentIso.sourceInclusion.{u} sq.π := by
  refine ⟨fun {a b} hSq ↦ ?_⟩
  let q := pullback.snd sq.π b
  have hq : leftFibrations q := leftFibrations_coherentBoundaryPullback p n sq b
  let h : CommSq (pullback.lift a coherentIso.sourceInclusion hSq.w)
      coherentIso.sourceInclusion q (𝟙 _) := ⟨by simp [q]⟩
  obtain ⟨l⟩ := ((leftAnodyneExtensions_coherentSource q hq).sq_hasLift h).exists_lift
  refine ⟨⟨⟨l.l ≫ pullback.fst _ _, ?_, ?_⟩⟩⟩
  · rw [← Category.assoc, l.fac_left, pullback.lift_fst]
  · rw [Category.assoc, pullback.condition, ← Category.assoc, l.fac_right, Category.id_comp]

/-- The Leibniz cotensor of an isofibration with quasicategory base along a simplicial
monomorphism is an isofibration (Riehl–Verity D.5.2(ii)). -/
theorem quasicategoryIsofibrations_leibnizCotensor {X Y K L : SSet.{u}} [Y.Quasicategory]
    {p : X ⟶ Y} (hp : quasicategoryIsofibrations p) {i : K ⟶ L} [Mono i]
    (sq : internalHom.PullbackObjObj i p) : quasicategoryIsofibrations sq.π := by
  let : InnerFibration p := ((quasicategoryIsofibrations_iff p).1 hp).1
  exact quasicategoryIsofibrations_leibnizCotensor_of_positive_boundary hp
    (fun n ↦ hasLiftingProperty_coherentSource_leibnizCotensor_positive_boundary p n _) sq

-- In degree one the two projected coherent families come from different tensor factors.
example :
    let Y := coherentIso.{u}
    let X := Y ⨯ Y
    let p : X ⟶ Y := prod.fst
    let sq := Functor.PullbackObjObj.ofHasPullback internalHom (boundary.{u} 1).ι p
    let family : Y ⟶ (ihom (Δ[1] : SSet.{u})).obj X := curry
      (prod.lift (CartesianMonoidalCategory.fst _ _ ≫ SSet.yonedaEquiv.symm coherentIso.hom.edge)
        (CartesianMonoidalCategory.snd _ _))
    ∃ l : Y ⟶ (ihom (Δ[1] : SSet.{u})).obj X,
      coherentIso.sourceInclusion ≫ l = coherentIso.sourceInclusion ≫ family ∧
      l ≫ sq.π ≫ sq.fst = family ≫ sq.π ≫ sq.fst ∧
      l ≫ sq.π ≫ sq.snd = family ≫ sq.π ≫ sq.snd := by
  dsimp only
  let Y := coherentIso.{u}
  let X := Y ⨯ Y
  let p : X ⟶ Y := prod.fst
  let sq := Functor.PullbackObjObj.ofHasPullback internalHom (boundary.{u} 1).ι p
  let family : Y ⟶ (ihom (Δ[1] : SSet.{u})).obj X := curry
    (prod.lift (CartesianMonoidalCategory.fst _ _ ≫ SSet.yonedaEquiv.symm coherentIso.hom.edge)
      (CartesianMonoidalCategory.snd _ _))
  change ∃ l : Y ⟶ (ihom (Δ[1] : SSet.{u})).obj X,
    coherentIso.sourceInclusion ≫ l = coherentIso.sourceInclusion ≫ family ∧
    l ≫ sq.π ≫ sq.fst = family ≫ sq.π ≫ sq.fst ∧
    l ≫ sq.π ≫ sq.snd = family ≫ sq.π ≫ sq.snd
  let : InnerFibration p := (innerFibration_iff p).2
    (innerFibrations.of_isPullback (IsPullback.of_hasBinaryProduct' Y Y).flip
      ((innerFibration_iff (terminal.from Y)).1 inferInstance))
  let hSq : CommSq (coherentIso.sourceInclusion ≫ family) coherentIso.sourceInclusion
      sq.π (family ≫ sq.π) := ⟨Category.assoc _ _ _⟩
  obtain ⟨l⟩ := ((hasLiftingProperty_coherentSource_leibnizCotensor_positive_boundary p 0 sq).sq_hasLift
    hSq).exists_lift
  have hProjection {T : SSet.{u}} (π : sq.pt ⟶ T) : l.l ≫ sq.π ≫ π = family ≫ sq.π ≫ π :=
    (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ π) l.fac_right).trans (Category.assoc _ _ _))
  exact ⟨l.l, l.fac_left, hProjection sq.fst, hProjection sq.snd⟩

end LeanFormalizations.Quasicategories
