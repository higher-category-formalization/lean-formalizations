import LeanFormalizations.Quasicategories.FinalObjects
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct
import Mathlib.AlgebraicTopology.SimplicialSet.Homotopy

/-!
# Issue 2: point-target restriction check

Run this standalone file with `lake env lean test/CofinalityRestriction.lean`
at the Mathlib v4.35.0 baseline. This verifies the actual internal-hom restriction
for the middle horn and its collapse to a point. It leaves general cofinality
and the comma criterion to the main formalization.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite
open HomotopicalAlgebra MonoidalClosed CartesianMonoidalCategory
open scoped Simplicial

universe u

namespace HCF.CofinalityRestriction

theorem restrictionLiftsMonos {A B : SSet.{u}} (i : A ⟶ B)
    (hi : SSet.anodyneExtensions i) (K : SSet.{u}) [SSet.KanComplex K] :
    (MorphismProperty.monomorphisms SSet.{u}).rlp ((MonoidalClosed.pre i).app K) := by
  intro X Y j hj
  let _ : Mono j := hj
  let sq := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) i j
  let pb := Functor.PullbackObjObj.ofIsTerminal MonoidalClosed.internalHom i
    (terminal.from K) terminalIsTerminal
  change HasLiftingProperty j pb.π
  rw [← internalHomAdjunction₂.hasLiftingProperty_iff sq]
  exact SSet.anodyneExtensions_pushoutObjObjι' sq hi _ (by
    rw [← HomotopicalAlgebra.fibration_iff]
    infer_instance)

theorem middleHornRestrictionLiftsMonos (K : SSet.{u}) [SSet.KanComplex K] :
    (MorphismProperty.monomorphisms SSet.{u}).rlp
      ((MonoidalClosed.pre Λ[2, (1 : Fin 3)].ι).app K) := by
  exact restrictionLiftsMonos _ (SSet.anodyneExtensions.horn_ι (1 : Fin 3)) K


private theorem endpointAnodyne (j : Fin 2) :
    SSet.anodyneExtensions (SSet.stdSimplex.{u}.δ j) := by
  let i : Fin 2 := j.rev
  have different : j ≠ i := by
    fin_cases j <;> decide
  let v : Δ[0] ⟶ (Λ[1, i] : SSet.{u}) := SSet.horn.ι i j different
  let r : (Λ[1, i] : SSet.{u}) ⟶ Δ[0] := SSet.stdSimplex.isTerminalObj₀.from _
  have vr : v ≫ r = 𝟙 _ := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  have rv : r ≫ v = 𝟙 _ := by
    apply SSet.horn.hom_ext'
    intro k hk
    have equal : k = j := by
      dsimp [i] at hk
      fin_cases j <;> fin_cases k <;> simp_all
    subst k
    change v ≫ (r ≫ v) = v ≫ 𝟙 _
    simp only [← Category.assoc, vr, Category.id_comp, Category.comp_id]
  let _ : IsIso v := ⟨⟨r, vr, rv⟩⟩
  have hv : v ≫ Λ[1, i].ι = SSet.stdSimplex.{u}.δ j :=
    SSet.horn.ι_ι i j different
  rw [← hv]
  exact SSet.anodyneExtensions.comp_mem _ _
    (SSet.anodyneExtensions.of_isIso _) (SSet.anodyneExtensions.horn_ι i)

abbrev middleVertex : Δ[0] ⟶ (Λ[2, (1 : Fin 3)] : SSet.{u}) :=
  SSet.stdSimplex.δ (0 : Fin 2) ≫ SSet.horn₂₁.ι₀₁

theorem middleVertexAnodyne : SSet.anodyneExtensions middleVertex.{u} := by
  exact SSet.anodyneExtensions.comp_mem _ _ (endpointAnodyne 0)
    (SSet.anodyneExtensions.of_isPushout SSet.horn₂₁.isPushout (endpointAnodyne 1))

theorem middleVertexRestrictionLiftsMonos (K : SSet.{u}) [SSet.KanComplex K] :
    (MorphismProperty.monomorphisms SSet.{u}).rlp ((MonoidalClosed.pre middleVertex).app K) :=
  restrictionLiftsMonos _ middleVertexAnodyne K


abbrev hornCollapse : (Λ[2, (1 : Fin 3)] : SSet.{u}) ⟶ Δ[0] :=
  SSet.stdSimplex.isTerminalObj₀.from _

theorem hornCollapseRestrictionSection (K : SSet.{u}) :
    (MonoidalClosed.pre hornCollapse).app K ≫ (MonoidalClosed.pre middleVertex).app K = 𝟙 _ := by
  have h : middleVertex.{u} ≫ hornCollapse = 𝟙 _ :=
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  simpa only [MonoidalClosed.pre_map, NatTrans.comp_app, MonoidalClosed.pre_id, NatTrans.id_app]
    using congrArg (fun f => (MonoidalClosed.pre f).app K) h

theorem hornCollapseRestrictionSplit (K : SSet.{u}) [SSet.KanComplex K] :
    ∃ r : (ihom (Λ[2, (1 : Fin 3)] : SSet.{u})).obj K ⟶ (ihom Δ[0]).obj K,
      (MonoidalClosed.pre hornCollapse).app K ≫ r = 𝟙 _ ∧
        (MorphismProperty.monomorphisms SSet.{u}).rlp r :=
  ⟨(MonoidalClosed.pre middleVertex).app K,
    hornCollapseRestrictionSection K, middleVertexRestrictionLiftsMonos K⟩


private lemma boundaryEdgeConstant {d : ℕ} (b : (∂Δ[1] : SSet.{u}) _⦋d⦌) (j : Fin (d + 1)) :
    b.1 j = b.1 0 := by
  have h := b.2
  rw [SSet.mem_boundary_iff_notMem_range] at h
  obtain ⟨k, hk⟩ := h
  have h0 : (b.1 0).val ≠ k.val := fun e => hk ⟨0, Fin.ext e⟩
  have hj : (b.1 j).val ≠ k.val := fun e => hk ⟨j, Fin.ext e⟩
  apply Fin.ext
  omega

private theorem retractionCylinder {X Y : SSet.{u}} (p : X ⟶ Y) (s : Y ⟶ X)
    (hs : s ≫ p = 𝟙 Y) (hp : (MorphismProperty.monomorphisms SSet.{u}).rlp p) :
    ∃ H : X ⊗ Δ[1] ⟶ X, SSet.ι₀ ≫ H = p ≫ s ∧ SSet.ι₁ ≫ H = 𝟙 X := by
  let i : X ⊗ (∂Δ[1] : SSet.{u}) ⟶ X ⊗ Δ[1] := X ◁ ∂Δ[1].ι
  have hi : Mono i := by
    change Mono (X ◁ ∂Δ[1].ι)
    rw [NatTrans.mono_iff_mono_app]
    intro d
    rw [mono_iff_injective]
    rintro ⟨a,b⟩ ⟨c,e⟩ h
    change (a, b.1) = (c, e.1) at h
    refine Prod.ext (congrArg (fun z : (X ⊗ Δ[1]).obj d => z.1) h) ?_
    exact Subtype.ext (congrArg (fun z : (X ⊗ Δ[1]).obj d => z.2) h)
  let top : X ⊗ (∂Δ[1] : SSet.{u}) ⟶ X :=
    { app := fun ⟨⟨d⟩⟩ => ↾fun z =>
        if z.2.1 0 = 0 then (p ≫ s).app (op ⦋d⦌) z.1 else z.1
      naturality := fun ⟨⟨d⟩⟩ ⟨⟨e⟩⟩ α => by
        ext ⟨x,b⟩
        have hc : ((∂Δ[1] : SSet.{u}).map α b).1 0 = b.1 0 :=
          boundaryEdgeConstant b (α.unop.toOrderHom 0)
        change (if ((∂Δ[1] : SSet.{u}).map α b).1 0 = 0 then _
          else X.map α x) = X.map α (if b.1 0 = 0 then (p ≫ s).app _ x else x)
        rw [hc]
        split_ifs
        · exact ConcreteCategory.congr_hom ((p ≫ s).naturality α) x
        · rfl }
  let bottom : X ⊗ Δ[1] ⟶ Y := fst X _ ≫ p
  have square : CommSq top i p bottom := by
    constructor
    ext ⟨⟨d⟩⟩ ⟨x,b⟩
    change p.app _ (if b.1 0 = 0 then (p ≫ s).app _ x else x) = p.app _ x
    split_ifs
    · have heq : (p ≫ s) ≫ p = p := by simp [Category.assoc, hs]
      exact ConcreteCategory.congr_hom (congr_app heq (op ⦋d⦌)) x
    · rfl
  let _ : HasLiftingProperty i p := hp i hi
  have left : i ≫ square.lift = top := square.fac_left
  refine ⟨square.lift, ?_, ?_⟩
  · ext ⟨⟨d⟩⟩ x
    let b : (∂Δ[1] : SSet.{u}) _⦋d⦌ :=
      ⟨(SSet.ι₀.app (op ⦋d⦌) x).2, by
        rw [SSet.mem_boundary_iff_notMem_range]
        refine ⟨1, ?_⟩
        rintro ⟨k, hk⟩
        change (0 : Fin 2) = 1 at hk
        exact (by decide : (0 : Fin 2) ≠ 1) hk⟩
    let z : (X ⊗ (∂Δ[1] : SSet.{u})) _⦋d⦌ := ⟨x, b⟩
    have hf := ConcreteCategory.congr_hom (congr_app left (op ⦋d⦌)) z
    change square.lift.app _ (x, b.1) =
      (if b.1 0 = 0 then (p ≫ s).app _ x else x) at hf
    rw [ite_eq_left (show b.1 0 = 0 from rfl)] at hf
    exact hf
  · ext ⟨⟨d⟩⟩ x
    let b : (∂Δ[1] : SSet.{u}) _⦋d⦌ :=
      ⟨(SSet.ι₁.app (op ⦋d⦌) x).2, by
        rw [SSet.mem_boundary_iff_notMem_range]
        refine ⟨0, ?_⟩
        rintro ⟨k, hk⟩
        change (1 : Fin 2) = 0 at hk
        exact (by decide : (1 : Fin 2) ≠ 0) hk⟩
    let z : (X ⊗ (∂Δ[1] : SSet.{u})) _⦋d⦌ := ⟨x, b⟩
    have hf := ConcreteCategory.congr_hom (congr_app left (op ⦋d⦌)) z
    change square.lift.app _ (x, b.1) =
      (if b.1 0 = 0 then (p ≫ s).app _ x else x) at hf
    rw [ite_eq_right (show b.1 0 ≠ 0 from by change (1 : Fin 2) ≠ 0; decide)] at hf
    exact hf

theorem hornCollapseRestrictionCylinder (K : SSet.{u}) [SSet.KanComplex K] :
    ∃ r : (ihom (Λ[2, (1 : Fin 3)] : SSet.{u})).obj K ⟶ (ihom Δ[0]).obj K,
      (MonoidalClosed.pre hornCollapse).app K ≫ r = 𝟙 _ ∧
        ∃ H, SSet.ι₀ ≫ H = r ≫ (MonoidalClosed.pre hornCollapse).app K ∧ SSet.ι₁ ≫ H = 𝟙 _ := by
  obtain ⟨r, hr, hrlp⟩ := hornCollapseRestrictionSplit K
  exact ⟨r, hr, retractionCylinder r _ hr hrlp⟩


theorem hornCollapseRestrictionHomotopyInverse (K : SSet.{u}) [SSet.KanComplex K] :
    ∃ r : (ihom (Λ[2, (1 : Fin 3)] : SSet.{u})).obj K ⟶ (ihom Δ[0]).obj K,
      (MonoidalClosed.pre hornCollapse).app K ≫ r = 𝟙 _ ∧
        Nonempty (SSet.Homotopy (r ≫ (MonoidalClosed.pre hornCollapse).app K) (𝟙 _)) := by
  obtain ⟨r, hr, H, h0, h1⟩ := hornCollapseRestrictionCylinder K
  refine ⟨r, hr, ⟨{ h := H, h₀ := h0, h₁ := h1, rel := ?_ }⟩⟩
  ext d ⟨⟨x, hx⟩, t⟩
  exact hx.elim

#print axioms hornCollapseRestrictionHomotopyInverse
#print axioms hornCollapseRestrictionCylinder

#print axioms hornCollapseRestrictionSplit

#print axioms middleVertexRestrictionLiftsMonos

#print axioms middleHornRestrictionLiftsMonos
end HCF.CofinalityRestriction
