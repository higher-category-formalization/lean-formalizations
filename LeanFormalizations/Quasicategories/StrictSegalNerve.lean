module

public import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
public import Mathlib.AlgebraicTopology.Quasicategory.StrictSegal
public import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
import LeanFormalizations.Quasicategories.ArrowHomotopyFull

/-!
# Identifying a strict Segal set with a nerve

Use the edge presentation of the homotopy category. A strict Segal set
has no two different edges in the same homotopy class. The comparison
in degrees zero and one therefore induces an isomorphism on spines.
The equation on the 2-truncation identifies this isomorphism with
any existing comparison satisfying the equation, as in the downstream
[HTT 1.1.2.2 library](https://github.com/higher-category-formalization/higher-topos-theory/blob/4d9f02a3e067a81d4ee297dd304b4a8c05ef37fe/HigherToposTheory/Chapter1/NerveReconstruction.lean#L38-L52).
Here the input is the strict Segal structure itself.

Mathlib [nerve lift](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/NerveAdjunction.lean#L227-L279)
by Mario Carneiro, Emily Riehl and Joël Riou (copyright (c) 2024 Mario
Carneiro and Emily Riehl), [paths](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/Path.lean#L199-L303)
by the same authors (copyright (c) 2024 Emily Riehl),
[right Kan extensions](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Functor/KanExtension/Basic.lean#L88-L99)
and [nerve](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/Nerve.lean#L165-L187)
by Joël Riou (copyright (c) 2024 and 2022, respectively).
All rights reserved. Mathlib is licensed under Apache-2.0 (see
`LICENSES/Mathlib-Apache-2.0.txt`). Original contributions are licensed under MIT OR Apache-2.0.
-/

public section

open CategoryTheory SSet SimplexCategory Opposite
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories.StrictSegalNerve

variable {X Y : SSet.{u}}

private theorem faithful (sx : X.StrictSegal) {a b : X _⦋0⦌} {e f : X.Edge a b}
    (he : HomotopyCategory.homMk e = HomotopyCategory.homMk f) : e = f := by
  let := sx.quasicategory
  obtain ⟨t⟩ : Nonempty (Edge.CompStruct (.id a) e f) :=
    ArrowHomotopyComparison.compStruct_of_homMk_comp_eq (by simpa using he)
  let r := Edge.CompStruct.idComp e
  have h : r.simplex = t.simplex := by
    apply sx.spineInjective
    apply Path.ext'
    intro i
    change X.map (mkOfSucc i).op r.simplex = X.map (mkOfSucc i).op t.simplex
    match i with
    | 0 => rw [mkOfSucc_zero_eq_δ]; exact r.d₂.trans t.d₂.symm
    | 1 => rw [mkOfSucc_one_eq_δ]; exact r.d₀.trans t.d₀.symm
  exact Edge.ext (r.d₁.symm.trans ((congrArg (X.δ 1) h).trans t.d₁))

open SSet.Truncated.HomotopyCategory in
private theorem comparison (X : SSet.{u}) :
    ∃ F : X ⟶ nerve X.HomotopyCategory,
      (truncation 2).map F = homToNerveMk (𝟭 X.HomotopyCategory) ∧
      (∀ a : X _⦋0⦌, F.app _ a = nerveEquiv.symm (HomotopyCategory.mk a)) ∧
      ∀ {a b : X _⦋0⦌} (e : X.Edge a b),
        F.app _ e.edge = ComposableArrows.mk₁ (HomotopyCategory.homMk e) := by
  let Y := nerve X.HomotopyCategory
  let L := (SimplexCategory.Truncated.inclusion 2).op
  let f : L ⋙ X ⟶ L ⋙ Y := homToNerveMk (X := (truncation 2).obj X) (𝟭 _)
  let F := Y.liftOfIsRightKanExtension (𝟙 (L ⋙ Y)) X f
  have h (i) : F.app (L.obj i) = f.app i := by
    exact (Category.comp_id (F.app (L.obj i))).symm.trans <|
      Y.liftOfIsRightKanExtension_fac_app (𝟙 (L ⋙ Y)) X f i
  refine ⟨F, ?_, ?_, ?_⟩
  · exact NatTrans.ext (funext h)
  · intro a
    exact ConcreteCategory.congr_hom (h (op ⟨⦋0⦌, by decide⟩)) a
  · intro a b e
    exact (ConcreteCategory.congr_hom (h (op ⟨⦋1⦌, by decide⟩)) e.edge).trans
      (homToNerveMk_app_edge (𝟭 _) e.toTruncated)

private theorem mk₁_injective {C : Type u} [SmallCategory C] {a b : C} :
    Function.Injective (fun f : a ⟶ b ↦ ComposableArrows.mk₁ f) := by
  intro f g he
  apply (nerve.homEquiv (x := ComposableArrows.mk₀ a) (y := ComposableArrows.mk₀ b)).symm.injective
  apply Truncated.Edge.ext
  exact he

private theorem edge_bijective (sx : X.StrictSegal) (F : X ⟶ nerve X.HomotopyCategory)
    (h₀ : Function.Injective (F.app (op ⦋0⦌)))
    (h₁ : ∀ {a b : X _⦋0⦌} (e : X.Edge a b),
      F.app _ e.edge = ComposableArrows.mk₁ (HomotopyCategory.homMk e)) :
    Function.Bijective (F.app (op ⦋1⦌)) := by
  constructor
  · intro a b hab
    have h (i : Fin 2) : X.δ i a = X.δ i b := by
      apply h₀
      rw [SimplicialObject.δ_def, ← types_comp_apply, F.naturality, types_comp_apply,
        ← types_comp_apply (X.map _) (F.app _), F.naturality, types_comp_apply, hab]
    let e := Edge.mk' a
    let f := Edge.mk b (h 1).symm (h 0).symm
    have eq : ComposableArrows.mk₁ (HomotopyCategory.homMk e) =
        ComposableArrows.mk₁ (HomotopyCategory.homMk f) :=
      (h₁ e).symm.trans (hab.trans (h₁ f))
    have he : HomotopyCategory.homMk e = HomotopyCategory.homMk f :=
      mk₁_injective eq
    exact congrArg Edge.edge (faithful sx he)
  · intro a
    obtain ⟨x, y, f, rfl⟩ := ComposableArrows.mk₁_surjective a
    let := sx.quasicategory
    obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom (X := X) f
    exact ⟨e.edge, h₁ e⟩

private theorem all_degrees (sx : X.StrictSegal) (sy : Y.StrictSegal) (F : X ⟶ Y)
    (h₀ : Function.Bijective (F.app (op ⦋0⦌)))
    (h₁ : Function.Bijective (F.app (op ⦋1⦌))) (n : ℕ) :
    Function.Bijective (F.app (op ⦋n⦌)) := by
  cases n with
  | zero => exact h₀
  | succ n =>
    constructor
    · intro a b he
      apply sx.spineInjective
      apply Path.ext'
      intro i
      apply h₁.injective
      change F.app _ (X.map (mkOfSucc i).op a) = F.app _ (X.map (mkOfSucc i).op b)
      rw [← types_comp_apply, F.naturality, types_comp_apply,
        ← types_comp_apply (X.map _) (F.app _), F.naturality, types_comp_apply, he]
    · intro y
      let q := Y.spine (n + 1) y
      choose v hv using fun i ↦ h₀.surjective (q.vertex i)
      choose e he using fun i ↦ h₁.surjective (q.arrow i)
      have faces (i : Fin (n + 1)) (j : Fin 2) :
          F.app _ (X.δ j (e i)) = Y.δ j (q.arrow i) := by
        rw [SimplicialObject.δ_def, ← types_comp_apply, F.naturality, types_comp_apply, he]
        rfl
      let p : X.Path (n + 1) := ⟨v, e,
        fun i ↦ h₀.injective ((faces i 1).trans ((q.arrow_src i).trans (hv _).symm)),
        fun i ↦ h₀.injective ((faces i 0).trans ((q.arrow_tgt i).trans (hv _).symm))⟩
      have pe : p.map F = q := Path.ext' fun i ↦ he i
      exact ⟨sx.spineToSimplex p, by
        rw [← sx.spineToSimplex_map sy, pe]
        exact sy.spineToSimplex_spine_apply y⟩

/-- The nerve comparison is an isomorphism with the indicated effect on
vertices and on *each* edge, including the degenerate ones. -/
theorem exists_iso (sx : X.StrictSegal) :
    ∃ I : X ≅ nerve X.HomotopyCategory,
      (truncation 2).map I.hom = Truncated.HomotopyCategory.homToNerveMk (𝟭 X.HomotopyCategory) ∧
      (∀ a : X _⦋0⦌, I.hom.app _ a = nerveEquiv.symm (HomotopyCategory.mk a)) ∧
      ∀ {a b : X _⦋0⦌} (e : X.Edge a b),
        I.hom.app _ e.edge = ComposableArrows.mk₁ (HomotopyCategory.homMk e) := by
  obtain ⟨F, ht, h₀, h₁⟩ := comparison X
  have hv : Function.Bijective (F.app (op ⦋0⦌)) := by
    have he : (F.app (op ⦋0⦌) : _ → _) =
        (HomotopyCategory.objEquiv (X := X)).symm.trans nerveEquiv.symm := funext h₀
    rw [he]
    exact Equiv.bijective _
  have he := edge_bijective sx F hv.injective h₁
  have ha (d) : IsIso (F.app d) := (isIso_iff_bijective _).mpr
    (all_degrees sx (CategoryTheory.Nerve.strictSegal _) F hv he d.unop.len)
  let : IsIso F := NatIso.isIso_of_isIso_app F
  exact ⟨asIso F, ht, h₀, h₁⟩

/-- Recognize any supplied comparison by its actual 2-truncation. -/
theorem isIso_of_truncation (sx : X.StrictSegal) (F : X ⟶ nerve X.HomotopyCategory)
    (h : (truncation 2).map F = Truncated.HomotopyCategory.homToNerveMk (𝟭 X.HomotopyCategory)) :
    IsIso F := by
  obtain ⟨I, ht, _⟩ := exists_iso sx
  have eq : F = I.hom := by
    apply (nerve X.HomotopyCategory).hom_ext_of_isRightKanExtension
      (𝟙 ((SimplexCategory.Truncated.inclusion 2).op ⋙ nerve X.HomotopyCategory))
    rw [Category.comp_id, Category.comp_id]
    exact h.trans ht.symm
  rw [eq]
  infer_instance

end LeanFormalizations.Quasicategories.StrictSegalNerve
