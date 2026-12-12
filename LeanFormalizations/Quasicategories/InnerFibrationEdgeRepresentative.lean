/-
The horn calculation follows Mathlib's `fill21` by Joël Riou and the relative
outer-horn argument of Brendan Murphy in atoms-formal.
Copyright (c) 2026 Joël Riou. All rights reserved.
The adapted portions are released under Apache 2.0. See
LICENSES/Mathlib-Apache-2.0.txt and LICENSES/Atoms-Apache-2.0.txt.
-/
module

public import Mathlib.AlgebraicTopology.Quasicategory.InnerFibration
public import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat

import LeanFormalizations.Quasicategories.HomotopyGroupoidCriterion
import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

/-!
# Exact edge representatives along inner fibrations

The fullness argument of Riehl–Verity, *Elements of ∞-Category Theory*,
Lemma 3.1.5, used again in Proposition 3.6.2, changes a representative by
lifting a left homotopy along the fibration.

The quotient is Mathlib's `Truncated.HomotopyCategory₂`
([TwoTruncated](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/Quasicategory/TwoTruncated.lean#L190-L255)
by Julian Komaromy and Joël Riou). The horn calculation follows
[`fill21`](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/Quasicategory/TwoTruncatedQuasicategory.lean#L27-L49)
by Joël Riou and the relative [outer-horn argument](https://github.com/Shamrock-Frost/atoms-formal/blob/e37fd87c8cbf74b8447e5bdc11080afe75447019/Atoms/ForMathlib/AlgebraicTopology/SimplicialSet/AnodyneExtensions/Right.lean#L96-L119)
by Brendan Murphy, as used in `RightFibrationEdgeInverses`. The upstream
sources are licensed under Apache 2.0.
-/

public section

open CategoryTheory Opposite SSet
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

/-- An inner fibration over a quasicategory admits every prescribed representative
of the image homotopy class, at the original endpoints and in the original source class. -/
theorem exists_edge_representative_of_innerFibration {X Y : SSet.{u}} [Y.Quasicategory]
    (p : X ⟶ Y) [InnerFibration p] {x y : X _⦋0⦌} (e : Edge x y)
    (d : Edge (p.app (op ⦋0⦌) x) (p.app (op ⦋0⦌) y))
    (h : HomotopyCategory.homMk (e.map p) = HomotopyCategory.homMk d) :
    ∃ e' : Edge x y, e'.map p = d ∧ HomotopyCategory.homMk e' = HomotopyCategory.homMk e := by
  have map_homMk {a b : Y _⦋0⦌} (f : Edge a b) :
      (toEdgeHomotopyCategory Y).map (HomotopyCategory.homMk f) =
        Truncated.HomotopyCategory₂.homMk f.toTruncated :=
    Truncated.HomotopyCategory.lift_map_homMk _ _
      (fun a ↦ Truncated.HomotopyCategory₂.homMk_id (.mk a))
      (fun t ↦ t.homotopyCategory₂_fac) f.toTruncated
  have hClass := (map_homMk (e.map p)).symm.trans
    ((congrArg (toEdgeHomotopyCategory Y).map h).trans (map_homMk d))
  obtain ⟨homotopy⟩ : Truncated.HomotopicL (e.map p).toTruncated d.toTruncated :=
    Quotient.exact hClass
  let t : Edge.CompStruct (e.map p) (Edge.id (p.app (op ⦋0⦌) y)) d :=
    Edge.CompStruct.ofTruncated homotopy
  let b := yonedaEquiv.symm t.simplex
  obtain ⟨a, ha₂, ha₀⟩ :=
    horn₂₁.isPushout.exists_desc (yonedaEquiv.symm e.edge)
      (yonedaEquiv.symm (Edge.id y).edge) (by
        rw [stdSimplex.δ_comp_yonedaEquiv_symm, Edge.tgt_eq,
          stdSimplex.δ_comp_yonedaEquiv_symm, Edge.src_eq])
  have sq : CommSq a (horn 2 1).ι p b := ⟨by
    apply horn₂₁.isPushout.hom_ext
    · rw [← Category.assoc, ha₂, ← Category.assoc, horn.ι_ι,
        yonedaEquiv_symm_comp, stdSimplex.δ_comp_yonedaEquiv_symm, t.d₂]
      rfl
    · rw [← Category.assoc, ha₀, ← Category.assoc, horn.ι_ι,
        yonedaEquiv_symm_comp, stdSimplex.δ_comp_yonedaEquiv_symm, t.d₀]
      simp only [← Edge.map_id y p, Edge.map_edge]⟩
  have hp : HasLiftingProperty (horn 2 1).ι p :=
    mem_innerFibrations p _ (.intro 1 (by decide) (by decide))
  obtain ⟨lift⟩ := (hp.sq_hasLift sq).exists_lift
  let s := yonedaEquiv lift.l
  have hs₂ : X.δ 2 s = e.edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp,
      ← horn.ι_ι_assoc (1 : Fin 3) 2 (by decide) lift.l, lift.fac_left, ha₂,
      Equiv.apply_symm_apply]
  have hs₀ : X.δ 0 s = (Edge.id y).edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp,
      ← horn.ι_ι_assoc (1 : Fin 3) 0 (by decide) lift.l, lift.fac_left, ha₀,
      Equiv.apply_symm_apply]
  have hps : p.app _ s = t.simplex := by
    rw [← yonedaEquiv_comp, lift.fac_right]
    exact Equiv.apply_symm_apply _ _
  let e' : Edge x y := Edge.mk (X.δ 1 s)
    ((δ_comp_δ_self_apply (i := 1) s).trans ((congrArg _ hs₂).trans e.src_eq))
    ((δ_comp_δ_apply (i := 0) (j := 0) (by decide) s).trans
      ((congrArg _ hs₀).trans (Edge.id y).tgt_eq))
  let c : Edge.CompStruct e (Edge.id y) e' := Edge.CompStruct.mk s hs₂ hs₀ rfl
  refine ⟨e', Edge.ext ?_, ?_⟩
  · exact (δ_naturality_apply p 1 s).trans ((congrArg (Y.δ 1) hps).trans t.d₁)
  · simpa using (HomotopyCategory.homMk_comp_homMk c).symm

end LeanFormalizations.Quasicategories
