/-
Copyright (c) 2026 The lean-formalizations contributors.
SPDX-License-Identifier: Apache-2.0
-/
module

public import LeanFormalizations.Quasicategories.JoinEndpointAdjunction
public import LeanFormalizations.Quasicategories.SimplicialDependentProduct
import LeanFormalizations.CategoryTheory.PresheafCylinderUnions

/-!
# The ordered join as a dependent product

[Riehl–Verity, Elements, Exercise 4.2.iii, p. 108](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=122).

Extensivity makes the coproduct of a pair over two points fully faithful.
Taking that coproduct after computing the endpoint fibers is naturally
isomorphic to pulling back along the two endpoints. This identifies the
join adjunction with dependent-product transposition on these objects.

Mathlib (Apache-2.0, see LICENSES/Mathlib-Apache-2.0.txt):
* Andrew Yang, [extensivity](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Extensive.lean#L93)
  and [binary van Kampen colimits](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/VanKampen.lean#L448).
* Bhavik Mehta and Andrew Yang, [slice pullback](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Comma/Over/Pullback.lean#L60-L65).
* Reid Barton, Johan Commelin and Bhavik Mehta,
  [adjunction naturality](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Adjunction/Basic.lean#L225-L247).
* Kim Morrison, [Yoneda detection](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Yoneda.lean#L891-L899).
-/

public section

open CategoryTheory Limits SSet
open scoped Simplicial CategoryTheory.Prod

universe u

namespace LeanFormalizations.Quasicategories.JoinEndpoint

noncomputable section

/-- The ordered pair of endpoints. -/
@[expose] def endpoints : (Δ[0] : SSet.{u}) ⨿ Δ[0] ⟶ Δ[1] :=
  coprod.desc (stdSimplex.δ (1 : Fin 2)) (stdSimplex.δ 0)

/-- The map from the coproduct of the factors to the two points. -/
@[expose] def endpointSum : SSet.{u} × SSet.{u} ⥤ Over ((Δ[0] : SSet.{u}) ⨿ Δ[0]) where
  obj D := Over.mk (coprod.map (stdSimplex.isTerminalObj₀.from D.1)
    (stdSimplex.isTerminalObj₀.from D.2))
  map f := Over.homMk (coprod.map f.1 f.2) (by
    simp only [Over.mk_hom, coprod.map_map]
    exact congrArg₂ (fun a b ↦ coprod.map a b)
      (stdSimplex.isTerminalObj₀.hom_ext _ _) (stdSimplex.isTerminalObj₀.hom_ext _ _))
  map_id D := by apply Over.OverMorphism.ext; simp
  map_comp f g := by
    apply Over.OverMorphism.ext
    exact (coprod.map_map ..).symm

private theorem summandPullbacks (X Y : SSet.{u}) :
    IsPullback coprod.inl (stdSimplex.isTerminalObj₀.from X)
      (endpointSum.obj (X, Y)).hom coprod.inl ∧
    IsPullback coprod.inr (stdSimplex.isTerminalObj₀.from Y)
      (endpointSum.obj (X, Y)).hom coprod.inr := by
  let lower : BinaryCofan (Δ[0] : SSet.{u}) Δ[0] := BinaryCofan.mk coprod.inl coprod.inr
  have vk := (BinaryCofan.isVanKampen_iff lower).mp
    (FinitaryExtensive.van_kampen' lower (coprodIsCoprod _ _))
      (BinaryCofan.mk (coprod.inl : X ⟶ X ⨿ Y) coprod.inr)
      (stdSimplex.isTerminalObj₀.from X) (stdSimplex.isTerminalObj₀.from Y)
      (endpointSum.obj (X, Y)).hom (coprod.inl_map ..).symm (coprod.inr_map ..).symm
  exact vk.mp ⟨coprodIsCoprod X Y⟩


private theorem sum_bijective (D E : SSet.{u} × SSet.{u}) :
    Function.Bijective (endpointSum.map (X := D) (Y := E)) := by
  constructor
  · intro f g h
    have eq : coprod.map f.1 f.2 = coprod.map g.1 g.2 := congrArg (·.left) h
    apply CategoryTheory.Prod.hom_ext
    · apply (cancel_mono (coprod.inl : E.1 ⟶ E.1 ⨿ E.2)).mp
      rw [← coprod.inl_map f.1 f.2, ← coprod.inl_map g.1 g.2, eq]
    · apply (cancel_mono (coprod.inr : E.2 ⟶ E.1 ⨿ E.2)).mp
      rw [← coprod.inr_map f.1 f.2, ← coprod.inr_map g.1 g.2, eq]
  · intro k
    obtain ⟨hl, hr⟩ := summandPullbacks E.1 E.2
    have l : (coprod.inl ≫ k.left) ≫ (endpointSum.obj E).hom =
        stdSimplex.isTerminalObj₀.from D.1 ≫ coprod.inl := by
      erw [Category.assoc, k.w]
      exact coprod.inl_map ..
    have r : (coprod.inr ≫ k.left) ≫ (endpointSum.obj E).hom =
        stdSimplex.isTerminalObj₀.from D.2 ≫ coprod.inr := by
      erw [Category.assoc, k.w]
      exact coprod.inr_map ..
    refine ⟨hl.lift _ _ l ×ₘ hr.lift _ _ r, ?_⟩
    apply Over.OverMorphism.ext
    change coprod.map (hl.lift _ _ l) (hr.lift _ _ r) = k.left
    apply coprod.hom_ext
    · exact (coprod.inl_map ..).trans (hl.lift_fst ..)
    · exact (coprod.inr_map ..).trans (hr.lift_fst ..)

private def fiberIso (A : Over (Δ[1] : SSet.{u})) :
    endpointSum.obj (fibers.obj A) ≅ (Over.pullback endpoints.{u}).obj A := by
  have h := PresheafCylinder.isPullback_coprod_desc
    (IsPullback.of_hasPullback A.hom (stdSimplex.δ (1 : Fin 2)))
    (IsPullback.of_hasPullback A.hom (stdSimplex.δ (0 : Fin 2)))
  refine Over.isoMk h.isoPullback ?_
  refine h.isoPullback_hom_snd.trans ?_
  exact congrArg₂ (fun a b ↦ coprod.map a b)
    (stdSimplex.isTerminalObj₀.hom_ext _ _) (stdSimplex.isTerminalObj₀.hom_ext _ _)

private theorem fiberIso_fst (A : Over (Δ[1] : SSet.{u})) :
    (fiberIso A).hom.left ≫ pullback.fst A.hom endpoints.{u} =
      coprod.desc (pullback.fst A.hom (stdSimplex.δ (1 : Fin 2)))
        (pullback.fst A.hom (stdSimplex.δ (0 : Fin 2))) :=
  (PresheafCylinder.isPullback_coprod_desc
    (IsPullback.of_hasPullback A.hom (stdSimplex.δ (1 : Fin 2)))
    (IsPullback.of_hasPullback A.hom (stdSimplex.δ (0 : Fin 2)))).isoPullback_hom_fst

private theorem pb_fst {A B : Over (Δ[1] : SSet.{u})} (k : A ⟶ B)
    {Z : SSet.{u}} (e : Z ⟶ Δ[1]) :
    ((Over.pullback e).map k).left ≫ pullback.fst B.hom e = pullback.fst A.hom e ≫ k.left :=
  pullback.lift_fst ..

/-- Pulling an interval object back to the two points gives the coproduct
of its two ordinary endpoint fibers. -/
def fibersSumIso : fibers.{u} ⋙ endpointSum ≅ Over.pullback endpoints.{u} :=
  NatIso.ofComponents fiberIso (by
    intro A B k
    apply Over.OverMorphism.ext
    apply pullback.hom_ext
    · change (coprod.map (((Over.pullback (stdSimplex.δ.{u} (1 : Fin 2))).map k).left)
          (((Over.pullback (stdSimplex.δ.{u} (0 : Fin 2))).map k).left) ≫
          (fiberIso B).hom.left) ≫ pullback.fst B.hom endpoints.{u} =
        ((fiberIso A).hom.left ≫ ((Over.pullback endpoints.{u}).map k).left) ≫
          pullback.fst B.hom endpoints.{u}
      erw [Category.assoc, fiberIso_fst, Category.assoc, pb_fst, ← Category.assoc, fiberIso_fst]
      apply coprod.hom_ext
      · erw [coprod.inl_map_assoc, coprod.inl_desc, pb_fst, coprod.inl_desc_assoc]
      · erw [coprod.inr_map_assoc, coprod.inr_desc, pb_fst, coprod.inr_desc_assoc]
    · exact (Over.w _).trans (Over.w _).symm)

/-- The pullback comparison uses the two original endpoint projections. -/
theorem fibersSumIso_fst (A : Over (Δ[1] : SSet.{u})) :
    (fibersSumIso.hom.app A).left ≫ pullback.fst A.hom endpoints.{u} =
      coprod.desc (pullback.fst A.hom (stdSimplex.δ (1 : Fin 2)))
        (pullback.fst A.hom (stdSimplex.δ (0 : Fin 2))) :=
  fiberIso_fst A

variable {P : Over ((Δ[0] : SSet.{u}) ⨿ Δ[0]) ⥤ Over (Δ[1] : SSet.{u})}
  (adj : Over.pullback endpoints.{u} ⊣ P)

private def transpose (A : Over (Δ[1] : SSet.{u})) (D : SSet.{u} × SSet.{u}) :
    (A ⟶ joinOver.obj D) ≃ (A ⟶ P.obj (endpointSum.obj D)) :=
  (adjunction.homEquiv A D).symm.trans
    ((Equiv.ofBijective _ (sum_bijective (fibers.obj A) D)).trans
      (((fibersSumIso.app A).homCongr (Iso.refl (endpointSum.obj D))).trans
        (adj.homEquiv A (endpointSum.obj D))))

private theorem transpose_apply {A : Over (Δ[1] : SSet.{u})} {D : SSet.{u} × SSet.{u}}
    (f : A ⟶ joinOver.obj D) :
    transpose adj A D f = adj.homEquiv _ _
      (fibersSumIso.inv.app A ≫ endpointSum.map ((adjunction.homEquiv A D).symm f)) := by
  simp only [transpose, Equiv.trans_apply, Equiv.ofBijective_apply, Iso.homCongr_apply,
    Iso.refl_hom, Category.comp_id, Iso.app_inv]

private theorem transpose_pre {A B : Over (Δ[1] : SSet.{u})} {D : SSet.{u} × SSet.{u}}
    (k : A ⟶ B) (f : B ⟶ joinOver.obj D) :
    transpose adj A D (k ≫ f) = k ≫ transpose adj B D f := by
  rw [transpose_apply, transpose_apply, ← adj.homEquiv_naturality_left,
    adjunction.homEquiv_naturality_left_symm, Functor.map_comp,
    ← Category.assoc, ← Category.assoc, fibersSumIso.inv.naturality]
  rfl

private theorem transpose_post {A : Over (Δ[1] : SSet.{u})} {D E : SSet.{u} × SSet.{u}}
    (f : A ⟶ joinOver.obj D) (k : D ⟶ E) :
    transpose adj A E (f ≫ joinOver.map k) =
      transpose adj A D f ≫ P.map (endpointSum.map k) := by
  rw [transpose_apply, transpose_apply, ← adj.homEquiv_naturality_right,
    adjunction.homEquiv_naturality_right_symm, Functor.map_comp, Category.assoc]

private def comparison (D : SSet.{u} × SSet.{u}) :
    joinOver.obj D ⟶ P.obj (endpointSum.obj D) :=
  transpose adj _ D (𝟙 _)

private theorem comp_comparison {A : Over (Δ[1] : SSet.{u})} {D : SSet.{u} × SSet.{u}}
    (f : A ⟶ joinOver.obj D) :
    f ≫ comparison adj D = transpose adj A D f := by
  rw [comparison, ← transpose_pre, Category.comp_id]

private theorem comparison_isIso (D : SSet.{u} × SSet.{u}) : IsIso (comparison adj D) := by
  apply isIso_of_yoneda_map_bijective
  intro A
  have eq : (fun f : A ⟶ joinOver.obj D ↦ f ≫ comparison adj D) = transpose adj A D :=
    funext (comp_comparison adj)
  rw [eq]
  exact (transpose adj A D).bijective

/-- Elements 4.2.iii. For any choice of dependent product along the two
endpoints, its value on the coproduct over the two points is the ordered
join over the interval, naturally in both factors. -/
def joinDependentProductIso : joinOver.{u} ≅ endpointSum ⋙ P := by
  letI := comparison_isIso adj
  exact NatIso.ofComponents (fun D ↦ asIso (comparison adj D)) (by
    intro D E k
    change joinOver.map k ≫ comparison adj E = comparison adj D ≫ P.map (endpointSum.map k)
    rw [comp_comparison, comparison, ← transpose_post, Category.id_comp])

/-- The particular dependent product supplied by local cartesian closure
of simplicial sets. -/
@[expose] def joinChosenDependentProductIso :
    letI := simplicialSlicePullback_isLeftAdjoint endpoints.{u}
    joinOver.{u} ≅ endpointSum ⋙ (Over.pullback endpoints.{u}).rightAdjoint := by
  letI := simplicialSlicePullback_isLeftAdjoint endpoints.{u}
  exact joinDependentProductIso (Adjunction.ofIsLeftAdjoint _)

/-- The dependent-product transpose of the join extension with endpoint
data `q` is the coproduct of those very maps, in the same order. -/
theorem joinDependentProductIso_transpose (A : Over (Δ[1] : SSet.{u}))
    (D : SSet.{u} × SSet.{u}) (q : fibers.obj A ⟶ D) :
    fibersSumIso.hom.app A ≫ (adj.homEquiv A (endpointSum.obj D)).symm
      (adjunction.homEquiv A D q ≫ (joinDependentProductIso adj).hom.app D) =
      endpointSum.map q := by
  change _ ≫ (adj.homEquiv A (endpointSum.obj D)).symm
    (adjunction.homEquiv A D q ≫ comparison adj D) = _
  rw [comp_comparison, transpose_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply,
    Iso.hom_inv_id_app_assoc]

end

end LeanFormalizations.Quasicategories.JoinEndpoint
