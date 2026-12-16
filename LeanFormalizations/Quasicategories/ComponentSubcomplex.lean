module

public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
public import Mathlib.AlgebraicTopology.SimplicialSet.PiZero

/-!
# Unions of components of a simplicial set

A predicate on connected components determines a full simplicial subcomplex.
Its inclusion is a Kan fibration and induces an equivalence onto the selected
components.

The construction uses [Mathlib's simplicial connected components][components]
by Joël Riou (copyright (c) 2026 Joël Riou). The restriction-map proof in
`componentSubcomplex` follows `finalVertices`, which adapts
[`fullSubcomplexOnVertices`][fullSubcomplex] by unaoya in SerrePositivity.
All rights reserved. The third-party fragments are licensed under Apache-2.0
(see `LICENSES/Mathlib-Apache-2.0.txt` and
`LICENSES/SerrePositivity-Apache-2.0.txt`). Original contributions are licensed
under MIT OR Apache-2.0.

[components]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/PiZero.lean#L40-L108
[fullSubcomplex]: https://github.com/unaoya/SerrePositivity/blob/d5ba1dd6c7b8fe902324105c69cf61dc4124e6ac/SerrePositivity/InfinityCategories/Kerodon/TheHomotopyTheoryOfInfinityCategories/TruncatedObjectsAndHigherHomotopyCategories/TerminalVertices.lean#L24-L33
-/

@[expose] public section

open CategoryTheory HomotopicalAlgebra Opposite SSet
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.Quasicategories

variable {X T : SSet.{u}} (P : π₀ X → Prop)

/-- The full subcomplex on the vertices belonging to the components selected by `P`. -/
def componentSubcomplex : X.Subcomplex where
  obj d := { x | ∀ v : ⦋0⦌ ⟶ d.unop, P (π₀.mk (X.map v.op x)) }
  map {d e} f := by
    intro x hx v
    simpa only [op_comp, Quiver.Hom.op_unop, Functor.map_comp_apply] using hx (v ≫ f.unop)

/-- A vertex belongs to the subcomplex exactly when its component satisfies `P`. -/
@[simp]
theorem mem_componentSubcomplex_obj_zero (v : X _⦋0⦌) :
    v ∈ (componentSubcomplex P).obj (op ⦋0⦌) ↔ P (π₀.mk v) := by
  constructor
  · intro h
    simpa only [op_id, Functor.map_id_apply] using h (𝟙 ⦋0⦌)
  · intro h w
    change ⦋0⦌ ⟶ ⦋0⦌ at w
    have hw : w = 𝟙 ⦋0⦌ := SimplexCategory.Hom.ext_zero_left _ _ (Subsingleton.elim (α := Fin 1) _ _)
    simpa only [hw, op_id, Functor.map_id_apply] using h

/-- A map factors through the component subcomplex exactly when the component of each
of its image vertices satisfies `P`. -/
theorem factors_componentSubcomplex_iff (m : T ⟶ X) :
    (∃ l : T ⟶ (componentSubcomplex P : SSet.{u}), l ≫ (componentSubcomplex P).ι = m) ↔
      ∀ v : T _⦋0⦌, P (π₀.mk (m.app _ v)) := by
  constructor
  · rintro ⟨l, rfl⟩ v
    exact (mem_componentSubcomplex_obj_zero P _).1 (l.app (op ⦋0⦌) v).property
  · intro h
    refine ⟨Subcomplex.lift m ?_, Subcomplex.lift_ι _ _⟩
    rintro d _ ⟨x, rfl⟩ v
    have hv := ConcreteCategory.congr_hom (m.naturality v.op) x
    change m.app (op ⦋0⦌) (T.map v.op x) = X.map v.op (m.app d x) at hv
    exact hv ▸ h (T.map v.op x)

private theorem stdSimplex_vertex_component_eq {n : ℕ} (v w : (Δ[n] : SSet.{u}) _⦋0⦌) :
    π₀.mk v = π₀.mk w := by
  suffices h : ∀ i : Fin (n + 1),
      π₀.mk (stdSimplex.obj₀Equiv.{u}.symm 0) = π₀.mk (stdSimplex.obj₀Equiv.symm i) by
    simpa only [Equiv.symm_apply_apply] using
      (h (stdSimplex.obj₀Equiv v)).symm.trans (h (stdSimplex.obj₀Equiv w))
  intro i
  refine π₀.sound (Edge.mk (stdSimplex.edge n 0 i (Fin.zero_le i)) ?_ ?_) <;>
    apply stdSimplex.obj₀Equiv.injective <;> rfl

/-- A simplex belongs to the union of components exactly when any one of its
vertices lies in a selected component. -/
theorem mem_componentSubcomplex_iff {n : SimplexCategory} (x : X.obj (op n))
    (v : ⦋0⦌ ⟶ n) :
    x ∈ (componentSubcomplex P).obj (op n) ↔ P (π₀.mk (X.map v.op x)) := by
  refine ⟨fun h ↦ h v, fun h w ↦ ?_⟩
  cases n with | mk n => ?_
  let g := SSet.yonedaEquiv.symm x
  have hv := stdSimplex.map_objEquiv_op_apply x (stdSimplex.objEquiv.symm v)
  have hw := stdSimplex.map_objEquiv_op_apply x (stdSimplex.objEquiv.symm w)
  rw [Equiv.apply_symm_apply] at hv hw
  change X.map v.op x = g.app _ (stdSimplex.objEquiv.symm v) at hv
  change X.map w.op x = g.app _ (stdSimplex.objEquiv.symm w) at hw
  have e := congrArg (mapπ₀ g)
    (stdSimplex_vertex_component_eq (stdSimplex.objEquiv.symm v) (stdSimplex.objEquiv.symm w))
  rw [mapπ₀_mk, mapπ₀_mk, ← hv, ← hw] at e
  exact e ▸ h

/-- The inclusion of any union of components is a Kan fibration. -/
theorem componentSubcomplex_fibration : Fibration (componentSubcomplex P).ι := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro A B j hj
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hj
  obtain ⟨n, ⟨i⟩⟩ := hj
  refine ⟨fun {a b} sq ↦ ?_⟩
  let v : (Λ[n + 1, i] : SSet.{u}) _⦋0⦌ :=
    ⟨stdSimplex.obj₀Equiv.symm i, (mem_horn_iff_notMem_range _ i).2 (by
      obtain ⟨j, hj⟩ : ∃ j : Fin (n + 2), j ≠ i := exists_ne i
      exact ⟨j, hj, fun ⟨_, e⟩ ↦ hj e.symm⟩)⟩
  have hv : P (π₀.mk (b.app (op ⦋0⦌) v.val)) := by
    have h := ConcreteCategory.congr_hom (congr_app sq.w (op ⦋0⦌)) v
    change (a.app (op ⦋0⦌) v).val = b.app (op ⦋0⦌) v.val at h
    rw [← h]
    exact (mem_componentSubcomplex_obj_zero P _).1 (a.app (op ⦋0⦌) v).property
  obtain ⟨l, hl⟩ := (factors_componentSubcomplex_iff P b).2 (fun w ↦ by
    have h := congrArg (mapπ₀ b) (stdSimplex_vertex_component_eq v.val w)
    rw [mapπ₀_mk, mapπ₀_mk] at h
    exact h ▸ hv)
  refine ⟨⟨l, ?_, hl⟩⟩
  exact (cancel_mono (componentSubcomplex P).ι).1 (by rw [Category.assoc, hl, sq.w])

/-- A union of components of a Kan complex is Kan. -/
theorem componentSubcomplex_kanComplex [X.KanComplex] :
    KanComplex (componentSubcomplex P : SSet.{u}) := by
  let : Fibration (componentSubcomplex P).ι := componentSubcomplex_fibration P
  exact isFibrant_of_fibration (componentSubcomplex P).ι

private theorem lift_vertex_components_eq {v w : X _⦋0⦌} (h : Relation.EqvGen π₀Rel v w) :
    ∀ (hv : P (π₀.mk v)) (hw : P (π₀.mk w)),
      π₀.mk (X := (componentSubcomplex P : SSet.{u})) ⟨v, (mem_componentSubcomplex_obj_zero P v).2 hv⟩ =
      π₀.mk (X := (componentSubcomplex P : SSet.{u})) ⟨w, (mem_componentSubcomplex_obj_zero P w).2 hw⟩ := by
  induction h with
  | rel v w h =>
    rcases h with ⟨e⟩
    intro hv hw
    have he : e.edge ∈ (componentSubcomplex P).obj (op ⦋1⦌) :=
      (mem_componentSubcomplex_iff P e.edge (SimplexCategory.δ 1)).2 (e.src_eq.symm ▸ hv)
    exact π₀.sound (Edge.mk ⟨e.edge, he⟩ (Subtype.ext e.src_eq) (Subtype.ext e.tgt_eq))
  | refl => intros; rfl
  | symm _ _ _ ih => exact fun hv hw ↦ (ih hw hv).symm
  | trans v z w hvz _ ih₁ ih₂ =>
    intro hv hw
    have hz : P (π₀.mk z) := (π₀.mk_eq_mk_iff v z).2 hvz ▸ hv
    exact (ih₁ hv hz).trans (ih₂ hz hw)

/-- Inclusion of a component subcomplex is injective on components. -/
theorem componentSubcomplex_mapπ₀_injective :
    Function.Injective (mapπ₀ (componentSubcomplex P).ι) := by
  intro c d h
  induction c using π₀.rec with | mk v => ?_
  induction d using π₀.rec with | mk w => ?_
  exact lift_vertex_components_eq P ((π₀.mk_eq_mk_iff v.val w.val).1 h)
    ((mem_componentSubcomplex_obj_zero P _).1 v.property)
    ((mem_componentSubcomplex_obj_zero P _).1 w.property)

/-- The image of the inclusion on components is exactly the selected components. -/
theorem componentSubcomplex_mem_range_mapπ₀_iff (c : π₀ X) :
    c ∈ Set.range (mapπ₀ (componentSubcomplex P).ι) ↔ P c := by
  constructor
  · rintro ⟨c, rfl⟩
    induction c using π₀.rec with | mk v => ?_
    exact (mem_componentSubcomplex_obj_zero P _).1 v.property
  · intro h
    induction c using π₀.rec with | mk v => ?_
    exact ⟨π₀.mk ⟨v, (mem_componentSubcomplex_obj_zero P v).2 h⟩, rfl⟩

/-- The inclusion induces an equivalence onto the subtype of selected components. -/
noncomputable def componentSubcomplexComponentsEquiv :
    π₀ (componentSubcomplex P : SSet.{u}) ≃ { c : π₀ X // P c } :=
  Equiv.ofBijective
    (fun c ↦ ⟨mapπ₀ (componentSubcomplex P).ι c,
      (componentSubcomplex_mem_range_mapπ₀_iff P _).1 ⟨c, rfl⟩⟩)
    ⟨fun _ _ h ↦ componentSubcomplex_mapπ₀_injective P (congrArg Subtype.val h),
      fun c ↦ by
        obtain ⟨d, hd⟩ := (componentSubcomplex_mem_range_mapπ₀_iff P c.val).2 c.property
        exact ⟨d, Subtype.ext hd⟩⟩

/-- The component equivalence uses the actual map induced by the inclusion. -/
@[simp]
theorem componentSubcomplexComponentsEquiv_val (c : π₀ (componentSubcomplex P : SSet.{u})) :
    (componentSubcomplexComponentsEquiv P c).val = mapπ₀ (componentSubcomplex P).ι c :=
  rfl

end LeanFormalizations.Quasicategories
