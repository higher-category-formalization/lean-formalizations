module

public import LeanFormalizations.Quasicategories.StandardBoundaryHornJoin
public import LeanFormalizations.Quasicategories.UndercategoryRelativeLifting
public import Mathlib.AlgebraicTopology.Quasicategory.InnerFibration
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.CompStruct

import LeanFormalizations.Quasicategories.OvercategoryBoundaryRestriction
import LeanFormalizations.Quasicategories.OvercategoryRightFibration
import LeanFormalizations.Quasicategories.LeftHornRelativeOvercategoryLifting
import LeanFormalizations.Quasicategories.OvercategoryRelativeRightFibration
import LeanFormalizations.Quasicategories.RightFibrationEdgeInverses
import LeanFormalizations.Quasicategories.SimplicialJoinSubcomplexPushout
import LeanFormalizations.Quasicategories.SuffixPointJoinHorn
import LeanFormalizations.Quasicategories.SimplicialJoinUnit
import Mathlib.AlgebraicTopology.Quasicategory.Nerve
import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso

/-!
# First outer horns with an invertible initial edge

The first outer horn in dimension `n + 2` is the pushout of
`Λ[1, 0] ⋆ Δ[n]` and `Δ[1] ⋆ ∂Δ[n]` over `Λ[1, 0] ⋆ ∂Δ[n]`.
The join adjunction converts an extension problem into a right fibration
between overcategories. The inverse of the marked initial edge gives the
lift at the prescribed source, proving the first half of Riehl–Verity
Proposition D.4.6. The relative right fibration also retains the prescribed
base simplex over an inner fibration.

The inverse-edge slice argument follows Brendan Murphy's
[Apache-2.0 atoms-formal development](https://github.com/Shamrock-Frost/atoms-formal/blob/e37fd87c8cbf74b8447e5bdc11080afe75447019/Atoms/ForMathlib/AlgebraicTopology/SimplicialSet/AnodyneExtensions/Right.lean)
at commit `e37fd87c8cbf74b8447e5bdc11080afe75447019`.
-/

public section

open CategoryTheory Limits MorphismProperty
open scoped CategoryTheory.Prod Simplicial

universe u

namespace LeanFormalizations.Quasicategories

open SSet AugmentedSimplexCategory

private noncomputable def firstOuterJoinIso (n : ℕ) :
    simplicialJoin (Δ[1] : SSet.{u}) Δ[n] ≅ Δ[0 + n + 2] :=
  simplicialJoinStdIso 1 n ≪≫ SSet.stdSimplex.mapIso (joinLeftCofaceOrdinalIso 0 n)

private def hornOneZeroIso : (Δ[0] : SSet.{u}) ≅ (Λ[1, 0] : SSet.{u}) := by
  have hhorn : horn.{u} 1 (0 : Fin 2) = stdSimplex.face {(1 : Fin 2)}ᶜ := by
    apply le_antisymm _ (face_le_horn 1 0 (by decide))
    rw [horn_eq_iSup]
    apply iSup_le
    rintro ⟨k, hk⟩
    fin_cases k
    · exact (hk rfl).elim
    · exact le_rfl
  exact stdSimplex.faceSingletonComplIso 1 ≪≫ Subcomplex.eqToIso hhorn.symm

private theorem hornOneZeroIso_hom_ι :
    hornOneZeroIso.{u}.hom ≫ Λ[1, 0].ι = stdSimplex.δ (1 : Fin 2) := by
  dsimp only [hornOneZeroIso]
  rw [Iso.trans_hom, Category.assoc, Subcomplex.eqToIso_hom,
    Subcomplex.homOfLE_ι, stdSimplex.faceSingletonComplIso_hom_ι]

private theorem range_isoHom_comp {A B C : SSet.{u}} (e : A ≅ B) (f : B ⟶ C) :
    Subcomplex.range (e.hom ≫ f) = Subcomplex.range f := by
  rw [Subcomplex.range_comp, Subcomplex.range_eq_top, Subcomplex.image_top]

private theorem firstOuterJoinIso_range_left (n : ℕ) :
    Subcomplex.range (simplicialJoinBifunctor.map ((Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex).ι ×ₘ
        𝟙 (Δ[n] : SSet.{u})) ≫ (firstOuterJoinIso n).hom) =
      (stdSimplex.face ({1} : Finset (Fin (0 + n + 3)))ᶜ) := by
  let e := simplicialJoinBifunctor.mapIso (hornOneZeroIso.{u}.prod (Iso.refl (Δ[n] : SSet.{u})))
  let f := simplicialJoinBifunctor.map ((Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex).ι ×ₘ 𝟙 Δ[n])
  have hf : e.hom ≫ f = simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 Δ[n]) := by
    change simplicialJoinBifunctor.map (hornOneZeroIso.hom ×ₘ 𝟙 Δ[n]) ≫ f = _
    dsimp only [f]
    rw [← Functor.map_comp, prod_comp]
    change simplicialJoinBifunctor.map ((hornOneZeroIso.hom ≫ Λ[1, 0].ι) ×ₘ (𝟙 Δ[n] ≫ 𝟙 Δ[n])) = _
    rw [hornOneZeroIso_hom_ι, Category.id_comp]
  change Subcomplex.range (f ≫ (firstOuterJoinIso n).hom) = _
  rw [← range_isoHom_comp e, ← Category.assoc, hf]
  have hn : simplicialJoinBifunctor.map (stdSimplex.δ.{u} (1 : Fin 2) ×ₘ 𝟙 Δ[n]) ≫
      (simplicialJoinStdIso 1 n).hom = (simplicialJoinStdIso 0 n).hom ≫
      stdSimplex.map (tensorHomOf (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋n⦌)) := by
    have hid : stdSimplex.{u}.map (𝟙 ⦋n⦌) = 𝟙 Δ[n] := stdSimplex.map_id _
    rw [← hid]
    exact simplicialJoinStdIso_naturality (SimplexCategory.δ (1 : Fin 2)) (𝟙 ⦋n⦌)
  simp only [firstOuterJoinIso, Iso.trans_hom, Functor.mapIso_hom, ← Category.assoc, hn]
  rw [Category.assoc, ← Functor.map_comp, tensorHomOf_delta_id, range_isoHom_comp]
  exact stdSimplex.range_δ 1

private theorem isIso_simplicialJoinInl_boundaryZero (X : SSet.{u}) :
    IsIso (simplicialJoinInl X (∂Δ[0] : SSet.{u})) := by
  have h : Limits.IsInitial (∂Δ[0] : SSet.{u}) := by
    rw [boundary_zero]
    exact Subcomplex.isInitialBot
  let e := h.uniqueUpToIso (initialIsInitial (C := SSet.{u}))
  let j := simplicialJoinBifunctor.mapIso ((Iso.refl X).prod e)
  have key : simplicialJoinInl X (∂Δ[0] : SSet.{u}) ≫ j.hom =
      simplicialJoinInl X (⊥_ SSet.{u}) := by
    change simplicialJoinInl X (∂Δ[0] : SSet.{u}) ≫
      simplicialJoinBifunctor.map (𝟙 X ×ₘ e.hom) = _
    rw [simplicialJoinInl_naturality, Category.id_comp]
  have : IsIso (simplicialJoinInl X (⊥_ SSet.{u})) := isIso_simplicialJoinInl_initial X
  have : IsIso (simplicialJoinInl X (∂Δ[0] : SSet.{u}) ≫ j.hom) := key.symm ▸ inferInstance
  exact IsIso.of_isIso_comp_right _ j.hom

private theorem firstOuterJoinIso_range_right_zero :
    Subcomplex.range (simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ (boundary 0).ι) ≫
      (firstOuterJoinIso 0).hom) = stdSimplex.face ({2} : Finset (Fin 3))ᶜ := by
  let e := @asIso _ _ _ _ (simplicialJoinInl (Δ[1] : SSet.{u}) (∂Δ[0] : SSet.{u}))
    (isIso_simplicialJoinInl_boundaryZero Δ[1])
  rw [← range_isoHom_comp e, ← Category.assoc]
  change Subcomplex.range ((simplicialJoinInl (Δ[1] : SSet.{u}) (∂Δ[0] : SSet.{u}) ≫
    simplicialJoinBifunctor.map (𝟙 Δ[1] ×ₘ (boundary 0).ι)) ≫ (firstOuterJoinIso 0).hom) = _
  rw [simplicialJoinInl_naturality, Category.id_comp]
  have hIso : firstOuterJoinIso 0 = simplicialJoinStdIso.{u} 1 0 := by
    apply Iso.ext
    have h : (joinLeftCofaceOrdinalIso 0 0).hom = 𝟙 (tensorObjOf ⦋1⦌ ⦋0⦌) := by
      ext k : 3
      exact Fin.ext (joinLeftCofaceOrdinalIso_val 0 0 k)
    have hId : stdSimplex.{u}.map (𝟙 (tensorObjOf ⦋1⦌ ⦋0⦌)) = 𝟙 _ := stdSimplex.map_id _
    rw [firstOuterJoinIso, Iso.trans_hom, Functor.mapIso_hom, h, hId]
    exact Category.comp_id (simplicialJoinStdIso.{u} 1 0).hom
  rw [hIso, suffixPointJoinStdIso_base, stdSimplex.range_δ]
  rfl

private theorem firstOuterJoinIso_range_right_succ (n : ℕ) :
    Subcomplex.range (simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ (boundary (n + 1)).ι) ≫
      (firstOuterJoinIso (n + 1)).hom) =
      ⨆ j : Fin (n + 2), stdSimplex.face
        {standardBoundaryHornJoinIndex (m := 0) j}ᶜ := by
  have hIso : firstOuterJoinIso.{u} (n + 1) = standardBoundaryHornJoinIso 0 n := by
    simp only [firstOuterJoinIso, standardBoundaryHornJoinIso]
  rw [hIso, Subcomplex.range_comp, boundary_eq_iSup, simplicialJoin_range_iSup_right,
    Subcomplex.image_iSup]
  simp only [← Subcomplex.range_comp]
  exact iSup_congr (fun j ↦ joinRightFaceRange (m := 0) j)

private def firstOuterRightIndex {n : ℕ} (j : Fin (n + 1)) : Fin (0 + n + 3) :=
  ⟨j.val + 2, by have h := j.isLt; omega⟩

private theorem firstOuterJoinIso_range_right (n : ℕ) :
    Subcomplex.range (simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ (boundary n).ι) ≫
      (firstOuterJoinIso n).hom) =
      ⨆ j : Fin (n + 1), stdSimplex.face {firstOuterRightIndex j}ᶜ := by
  cases n with
  | zero =>
    rw [firstOuterJoinIso_range_right_zero]
    apply le_antisymm
    · exact le_iSup (fun j : Fin 1 ↦ stdSimplex.face.{u} {firstOuterRightIndex j}ᶜ) 0
    · apply iSup_le
      intro j
      have hj : j = 0 := by fin_cases j; rfl
      subst j
      exact le_rfl
  | succ n =>
    rw [firstOuterJoinIso_range_right_succ]
    apply iSup_congr
    intro j
    have hj : standardBoundaryHornJoinIndex (m := 0) j = firstOuterRightIndex j := by
      apply Fin.ext
      rw [standardBoundaryHornJoinIndex_val]
      change 0 + 2 + j.val = j.val + 2
      omega
    rw [hj]

private theorem firstOuterJoin_range_sup (n : ℕ) :
    Subcomplex.range (simplicialJoinBifunctor.map ((Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex).ι ×ₘ
      𝟙 (Δ[n] : SSet.{u})) ≫ (firstOuterJoinIso n).hom) ⊔
    Subcomplex.range (simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ (boundary n).ι) ≫
      (firstOuterJoinIso n).hom) =
    horn (0 + n + 2) (0 : Fin (0 + n + 3)) := by
  rw [firstOuterJoinIso_range_left, firstOuterJoinIso_range_right]
  apply le_antisymm
  · apply sup_le (face_le_horn _ _ (by simp))
    apply iSup_le
    intro j
    apply face_le_horn
    intro h
    have hv := congrArg Fin.val h
    change j.val + 2 = 0 at hv
    omega
  · rw [horn_eq_iSup]
    apply iSup_le
    rintro ⟨j, hj⟩
    change j ≠ 0 at hj
    change stdSimplex.face {j}ᶜ ≤ _
    by_cases hj₁ : j = 1
    · subst j
      exact le_sup_left
    · have hjv : 2 ≤ j.val := by
        have hz : j.val ≠ 0 := fun h ↦ hj (Fin.ext h)
        have ho : j.val ≠ 1 := fun h ↦ hj₁ (Fin.ext h)
        omega
      let k : Fin (n + 1) := ⟨j.val - 2, by have hjl := j.isLt; omega⟩
      have hk : firstOuterRightIndex k = j := Fin.ext (by
        change j.val - 2 + 2 = j.val
        omega)
      rw [← hk]
      exact le_sup_of_le_right (le_iSup
        (fun l : Fin (n + 1) ↦ stdSimplex.face.{u} {firstOuterRightIndex l}ᶜ) k)

private noncomputable def joinedOuterOneHornToFirstOuterHorn (n : ℕ) :
    simplicialJoin (Λ[1, 0] : SSet.{u}) Δ[n] ⟶ (Λ[0 + n + 2, 0] : SSet.{u}) :=
  (horn (0 + n + 2) 0).lift
    (simplicialJoinBifunctor.map ((Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex).ι ×ₘ 𝟙 Δ[n]) ≫
      (firstOuterJoinIso n).hom)
    (firstOuterJoin_range_sup n ▸ le_sup_left)

private noncomputable def joinedBoundaryToFirstOuterHorn (n : ℕ) :
    simplicialJoin (Δ[1] : SSet.{u}) (∂Δ[n] : SSet.{u}) ⟶ (Λ[0 + n + 2, 0] : SSet.{u}) :=
  (horn (0 + n + 2) 0).lift
    (simplicialJoinBifunctor.map (𝟙 Δ[1] ×ₘ (boundary n).ι) ≫ (firstOuterJoinIso n).hom)
    (firstOuterJoin_range_sup n ▸ le_sup_right)

private theorem joinedOuterOneHornToFirstOuterHorn_ι (n : ℕ) :
    joinedOuterOneHornToFirstOuterHorn.{u} n ≫ (horn (0 + n + 2) 0).ι =
      simplicialJoinBifunctor.map ((Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex).ι ×ₘ 𝟙 Δ[n]) ≫
        (firstOuterJoinIso n).hom :=
  Subcomplex.lift_ι _ _

private theorem joinedBoundaryToFirstOuterHorn_ι (n : ℕ) :
    joinedBoundaryToFirstOuterHorn.{u} n ≫ (horn (0 + n + 2) 0).ι =
      simplicialJoinBifunctor.map (𝟙 Δ[1] ×ₘ (boundary n).ι) ≫ (firstOuterJoinIso n).hom :=
  Subcomplex.lift_ι _ _

private theorem firstOuterJoin_isPushout (n : ℕ) :
    IsPushout (simplicialJoinBifunctor.map (𝟙 (Λ[1, 0] : SSet.{u}) ×ₘ (boundary n).ι))
      (simplicialJoinBifunctor.map ((Λ[1, 0] : (Δ[1] : SSet.{u}).Subcomplex).ι ×ₘ
        𝟙 (∂Δ[n] : SSet.{u})))
      (joinedOuterOneHornToFirstOuterHorn n) (joinedBoundaryToFirstOuterHorn n) :=
  simplicialJoin_subcomplex_isPushout_comp_iso (horn 1 (0 : Fin 2)) (boundary n)
    (firstOuterJoinIso n) (firstOuterJoin_range_sup n)

private theorem firstOuterJoin_edge_equation (n : ℕ) :
    simplicialJoinInl (Δ[1] : SSet.{u}) (∂Δ[n] : SSet.{u}) ≫
      joinedBoundaryToFirstOuterHorn n ≫ (horn (0 + n + 2) 0).ι =
      stdSimplex.map (inl' ⦋1⦌ ⦋n⦌ ≫ (joinLeftCofaceOrdinalIso 0 n).hom) := by
  rw [joinedBoundaryToFirstOuterHorn_ι, ← Category.assoc, simplicialJoinInl_naturality,
    Category.id_comp]
  simp only [firstOuterJoinIso, Iso.trans_hom, Functor.mapIso_hom, ← Category.assoc,
    simplicialJoinStdIso_inl, Functor.map_comp]

private theorem joined_boundary_diagram {K L X P : SSet.{u}} (j : K ⟶ L)
    {s : simplicialJoin (Λ[1, 0] : SSet.{u}) L ⟶ P} {t : simplicialJoin Δ[1] K ⟶ P}
    (po : IsPushout (simplicialJoinBifunctor.map (𝟙 _ ×ₘ j))
      (simplicialJoinBifunctor.map ((horn 1 (0 : Fin 2)).ι ×ₘ 𝟙 _)) s t)
    (u : P ⟶ X) :
    simplicialJoinInr Δ[1] K ≫ t ≫ u =
      j ≫ simplicialJoinInr (Λ[1, 0] : SSet.{u}) L ≫ s ≫ u := by
  let H : SSet.{u} := Λ[1, 0]
  let a := (horn 1 (0 : Fin 2)).ι
  have hn₁ := simplicialJoinInr_naturality (𝟙 H) j
  have hn₂ : simplicialJoinInr H K ≫ simplicialJoinBifunctor.map (a ×ₘ 𝟙 K) =
      𝟙 K ≫ simplicialJoinInr Δ[1] K := simplicialJoinInr_naturality a (𝟙 K)
  calc
    _ = simplicialJoinInr H K ≫ simplicialJoinBifunctor.map (a ×ₘ 𝟙 K) ≫ t ≫ u := by
      rw [reassoc_of% hn₂]
    _ = simplicialJoinInr H K ≫ simplicialJoinBifunctor.map (𝟙 H ×ₘ j) ≫ s ≫ u :=
      congrArg (simplicialJoinInr H K ≫ ·) (po.w_assoc u).symm
    _ = j ≫ simplicialJoinInr H L ≫ s ≫ u := by rw [← Category.assoc, hn₁]; exact Category.assoc _ _ _

private theorem extend_join_boundary_on_inverse_edge
    {K L X P : SSet.{u}} [X.Quasicategory] (j : K ⟶ L)
    (hR : ∀ p : L ⟶ X, rightFibrations (leftJoinExtensionsRestrict j p))
    {s : simplicialJoin (Λ[1, 0] : SSet.{u}) L ⟶ P}
    {t : simplicialJoin Δ[1] K ⟶ P}
    (po : IsPushout (simplicialJoinBifunctor.map (𝟙 _ ×ₘ j))
      (simplicialJoinBifunctor.map ((SSet.horn 1 (0 : Fin 2)).ι ×ₘ 𝟙 _)) s t)
    {q : P ⟶ simplicialJoin Δ[1] L}
    (hs : s ≫ q = simplicialJoinBifunctor.map ((SSet.horn 1 (0 : Fin 2)).ι ×ₘ 𝟙 L))
    (ht : t ≫ q = simplicialJoinBifunctor.map (𝟙 Δ[1] ×ₘ j))
    (u : P ⟶ X)
    (hu : Nonempty (Edge.mk' (SSet.yonedaEquiv
      (simplicialJoinInl Δ[1] K ≫ t ≫ u))).InvStruct) :
    ∃ l : simplicialJoin Δ[1] L ⟶ X, q ≫ l = u := by
  let H : SSet.{u} := Λ[1, 0]
  let a := (SSet.horn 1 (0 : Fin 2)).ι
  let p : L ⟶ X := simplicialJoinInr H L ≫ s ≫ u
  let adjL := simplicialJoinUnderRightAdjunction L
  let adjK := simplicialJoinUnderRightAdjunction K
  have hbat : simplicialJoinInr Δ[1] K ≫ t ≫ u = j ≫ p :=
    joined_boundary_diagram j po u
  let aJoin : (simplicialJoinUnderRight L).obj H ⟶ Under.mk p :=
    Under.homMk (s ≫ u) rfl
  let bJoin : (simplicialJoinUnderRight K).obj (Δ[1] : SSet.{u}) ⟶ Under.mk (j ≫ p) :=
    Under.homMk (t ≫ u) hbat
  let α : H ⟶ leftJoinExtensions p := adjL.homEquiv H (Under.mk p) aJoin
  let β : (Δ[1] : SSet.{u}) ⟶ leftJoinExtensions (j ≫ p) :=
    adjK.homEquiv Δ[1] (Under.mk (j ≫ p)) bJoin
  let ρ := leftJoinExtensionsRestrict j p
  have comm : CommSq α a ρ β := ⟨by
    have ha : α ≫ ρ =
        adjK.homEquiv H (Under.mk (j ≫ p)) (restrictJoinUnderRight j p aJoin) :=
      leftJoinExtensionsRestrict_homEquiv j p aJoin
    have hb : adjK.homEquiv H (Under.mk (j ≫ p))
        ((simplicialJoinUnderRight K).map a ≫ bJoin) = a ≫ β :=
      adjK.homEquiv_naturality_left a bJoin
    have hc : restrictJoinUnderRight j p aJoin = (simplicialJoinUnderRight K).map a ≫ bJoin :=
      Under.UnderMorphism.ext (po.w_assoc u)
    exact ha.trans ((congrArg (adjK.homEquiv H (Under.mk (j ≫ p))) hc).trans hb)⟩
  let π := leftJoinExtensionsProjection (j ≫ p)
  have hπ : rightFibrations π := rightFibrations_leftJoinExtensionsProjection _
  let : Quasicategory (leftJoinExtensions (j ≫ p)) := quasicategory_leftJoinExtensions _
  let e := Edge.mk' (SSet.yonedaEquiv β)
  have eπ : (e.map π).edge =
      SSet.yonedaEquiv (simplicialJoinInl Δ[1] K ≫ t ≫ u) := by
    change π.app _ (SSet.yonedaEquiv β) = _
    have hproj : β ≫ π = simplicialJoinInl Δ[1] K ≫ t ≫ u :=
      simplicialJoinUnderRight_homEquiv_projection bJoin
    exact (SSet.yonedaEquiv_comp β π).symm.trans (congrArg SSet.yonedaEquiv hproj)
  have hβ : Nonempty e.InvStruct :=
    rightFibrations_reflect_edgeInvStruct hπ e ⟨hu.some.ofEq eπ.symm⟩
  obtain ⟨lift⟩ := (rightFibrations_hasLift_hornOneZero_of_edgeInvStruct
    (hR p) comm hβ).exists_lift
  let small : (simplicialJoinUnderRight L).obj (Δ[1] : SSet.{u}) ⟶ Under.mk p :=
    (adjL.homEquiv Δ[1] (Under.mk p)).symm lift.l
  have heq : adjL.homEquiv Δ[1] (Under.mk p) small = lift.l :=
    (adjL.homEquiv Δ[1] (Under.mk p)).apply_symm_apply lift.l
  let l : simplicialJoin Δ[1] L ⟶ X := small.right
  refine ⟨l, po.hom_ext ?_ ?_⟩
  · have h : adjL.homEquiv H (Under.mk p) ((simplicialJoinUnderRight L).map a ≫ small) = α :=
      (adjL.homEquiv_naturality_left a small).trans ((congrArg (a ≫ ·) heq).trans lift.fac_left)
    have h' := (adjL.homEquiv H (Under.mk p)).injective h
    rw [← Category.assoc, hs]
    exact congrArg Under.Hom.right h'
  · have h : adjK.homEquiv Δ[1] (Under.mk (j ≫ p))
        (restrictJoinUnderRight j p small) = β :=
      (leftJoinExtensionsRestrict_homEquiv j p small).symm.trans
        ((congrArg (· ≫ ρ) heq).trans lift.fac_right)
    have h' := (adjK.homEquiv Δ[1] (Under.mk (j ≫ p))).injective h
    rw [← Category.assoc, ht]
    exact congrArg Under.Hom.right h'

/-- The edge starting at vertex zero and ending at vertex one in the first outer horn. -/
noncomputable def firstOuterHornInitialEdge (n : ℕ) :
    (Δ[1] : SSet.{u}) ⟶ (Λ[0 + n + 2, 0] : SSet.{u}) :=
  simplicialJoinInl Δ[1] (∂Δ[n] : SSet.{u}) ≫ joinedBoundaryToFirstOuterHorn n

/-- Including the horn sends its initial edge to the standard edge from zero to one. -/
theorem firstOuterHornInitialEdge_ι (n : ℕ) :
    firstOuterHornInitialEdge.{u} n ≫ (horn (0 + n + 2) 0).ι =
    stdSimplex.map (SimplexCategory.mkOfLe (0 : Fin (0 + n + 3)) 1 (Fin.zero_le _)) := by
  rw [firstOuterHornInitialEdge, Category.assoc, firstOuterJoin_edge_equation]
  congr 1
  ext k : 3
  apply Fin.ext
  change ((joinLeftCofaceOrdinalIso 0 n).hom.toOrderHom ((inl' ⦋1⦌ ⦋n⦌).toOrderHom k)).val = _
  rw [joinLeftCofaceOrdinalIso_val, inl'_eval]
  fin_cases k <;> rfl

private noncomputable def firstOuterHornToJoin (n : ℕ) :
    (Λ[0 + n + 2, 0] : SSet.{u}) ⟶ simplicialJoin Δ[1] Δ[n] :=
  (horn (0 + n + 2) 0).ι ≫ (firstOuterJoinIso n).inv

private theorem firstOuterHornToJoin_left (n : ℕ) :
    joinedOuterOneHornToFirstOuterHorn.{u} n ≫ firstOuterHornToJoin n =
      simplicialJoinBifunctor.map ((horn 1 (0 : Fin 2)).ι ×ₘ 𝟙 (Δ[n] : SSet.{u})) := by
  rw [firstOuterHornToJoin, ← Category.assoc, joinedOuterOneHornToFirstOuterHorn_ι,
    Category.assoc, Iso.hom_inv_id, Category.comp_id]

private theorem firstOuterHornToJoin_right (n : ℕ) :
    joinedBoundaryToFirstOuterHorn.{u} n ≫ firstOuterHornToJoin n =
      simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ (boundary n).ι) := by
  rw [firstOuterHornToJoin, ← Category.assoc, joinedBoundaryToFirstOuterHorn_ι,
    Category.assoc, Iso.hom_inv_id, Category.comp_id]

private noncomputable def firstOuterEndpointToHorn (n : ℕ) :
    simplicialJoin (Δ[0] : SSet.{u}) Δ[n] ⟶ (Λ[0 + n + 2, 0] : SSet.{u}) :=
  (simplicialJoinBifunctor.mapIso (hornOneZeroIso.{u}.prod (Iso.refl (Δ[n] : SSet.{u})))).hom ≫
    joinedOuterOneHornToFirstOuterHorn n

private theorem firstOuterEndpoint_isPushout (n : ℕ) :
    IsPushout (simplicialJoinBifunctor.map
        (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (∂Δ[n] : SSet.{u})))
      (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ (boundary n).ι))
      (joinedBoundaryToFirstOuterHorn n) (firstOuterEndpointToHorn n) := by
  let j := (boundary n).ι
  let k := stdSimplex.δ.{u} (1 : Fin 2)
  let b := hornOneZeroIso.{u}
  let leftIso := simplicialJoinBifunctor.mapIso (b.prod (Iso.refl (∂Δ[n] : SSet.{u})))
  let rightIso := simplicialJoinBifunctor.mapIso (b.prod (Iso.refl (Δ[n] : SSet.{u})))
  let t := rightIso.hom ≫ joinedOuterOneHornToFirstOuterHorn n
  have po : IsPushout (simplicialJoinBifunctor.map (k ×ₘ 𝟙 (∂Δ[n] : SSet.{u})))
      (simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ j))
      (joinedBoundaryToFirstOuterHorn n) t := by
    refine (firstOuterJoin_isPushout.{u} n).flip.of_iso leftIso.symm (Iso.refl _)
      rightIso.symm (Iso.refl _) ?_ ?_ (by simp) ?_
    · dsimp only [leftIso, Iso.symm_hom, Iso.refl_hom, Functor.mapIso_inv, Iso.prod_inv]
      rw [Category.comp_id, ← Functor.map_comp]
      have hb : (horn 1 (0 : Fin 2)).ι = b.inv ≫ k := by
        change _ = b.inv ≫ stdSimplex.δ (1 : Fin 2)
        rw [← hornOneZeroIso_hom_ι]
        exact (b.inv_hom_id_assoc _).symm
      exact congrArg simplicialJoinBifunctor.map (Prod.ext hb (by simp))
    · dsimp only [leftIso, rightIso, Iso.symm_hom, Functor.mapIso_inv, Iso.prod_inv]
      rw [← Functor.map_comp, ← Functor.map_comp]
      exact congrArg simplicialJoinBifunctor.map (Prod.ext (by simp) (by simp [j]))
    · simp only [t, Iso.refl_hom, Category.comp_id, Iso.symm_hom, Iso.inv_hom_id_assoc]
  exact po

private theorem firstOuterEndpointToHorn_comp_firstOuterHornToJoin (n : ℕ) :
    firstOuterEndpointToHorn.{u} n ≫ firstOuterHornToJoin n =
      simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 (Δ[n] : SSet.{u})) := by
  let k := stdSimplex.δ.{u} (1 : Fin 2)
  let b := hornOneZeroIso.{u}
  let rightIso := simplicialJoinBifunctor.mapIso (b.prod (Iso.refl (Δ[n] : SSet.{u})))
  let t := rightIso.hom ≫ joinedOuterOneHornToFirstOuterHorn n
  have ht : t ≫ firstOuterHornToJoin n = simplicialJoinBifunctor.map (k ×ₘ 𝟙 (Δ[n] : SSet.{u})) := by
    dsimp only [t]
    rw [Category.assoc, firstOuterHornToJoin_left]
    change simplicialJoinBifunctor.map (b.hom ×ₘ 𝟙 (Δ[n] : SSet.{u})) ≫
      simplicialJoinBifunctor.map ((horn 1 (0 : Fin 2)).ι ×ₘ 𝟙 (Δ[n] : SSet.{u})) = _
    rw [← Functor.map_comp, prod_comp]
    exact congrArg simplicialJoinBifunctor.map
      (Prod.ext hornOneZeroIso_hom_ι (Category.id_comp _))
  exact ht

/-- Relative lifting across the initial endpoint of every edge fills each
first outer horn of dimension at least two. -/
theorem hasLiftingProperty_firstOuterHorn_of_relativeComparisons {X Y : SSet.{u}}
    (p : X ⟶ Y) (n : ℕ)
    (h : ∀ e : (Δ[1] : SSet.{u}) ⟶ X, HasLiftingProperty (boundary n).ι
      (joinExtensionsRelativeComparison (stdSimplex.δ (1 : Fin 2)) e p)) :
    HasLiftingProperty (horn (0 + n + 2) 0).ι p := by
  have hLift := hasLiftingProperty_of_joinExtensionsRelativeComparison (boundary n).ι
    (stdSimplex.δ (1 : Fin 2)) p (firstOuterEndpoint_isPushout n)
    (firstOuterHornToJoin_right n) (firstOuterEndpointToHorn_comp_firstOuterHornToJoin n) h
  exact (HasLiftingProperty.iff_of_arrow_iso_left
    (Arrow.isoMk' (firstOuterHornToJoin n) (horn (0 + n + 2) 0).ι (Iso.refl _)
      (firstOuterJoinIso n) (by simp [firstOuterHornToJoin])) p).1 hLift

/-- The relative undercategory comparison is exactly the lifting condition
for first outer horns whose initial edge is the given edge. -/
theorem rlp_monomorphisms_relativeEndpointComparison_iff_hasLift_firstOuterHorn
    {X Y : SSet.{u}} (p : X ⟶ Y) (e : (Δ[1] : SSet.{u}) ⟶ X) :
    (monomorphisms SSet.{u}).rlp
        (joinExtensionsRelativeComparison (stdSimplex.δ (1 : Fin 2)) e p) ↔
      ∀ (n : ℕ) {d : (Λ[0 + n + 2, 0] : SSet.{u}) ⟶ X} {c : Δ[0 + n + 2] ⟶ Y}
        (sq : CommSq d (horn (0 + n + 2) 0).ι p c),
        firstOuterHornInitialEdge n ≫ d = e → sq.HasLift := by
  constructor
  · intro h n d c sq he
    let i := firstOuterJoinIso.{u} n
    let j := (boundary n).ι
    let k := stdSimplex.δ.{u} (1 : Fin 2)
    let qsq : CommSq d (firstOuterHornToJoin n) p (i.hom ≫ c) := ⟨by
      simpa only [firstOuterHornToJoin, i, Category.assoc, Iso.inv_hom_id_assoc] using sq.w⟩
    have hEdge :
        simplicialJoinInl Δ[1] (∂Δ[n] : SSet.{u}) ≫ joinedBoundaryToFirstOuterHorn n ≫ d = e := by
      simpa only [firstOuterHornInitialEdge, Category.assoc] using he
    have hRel : HasLiftingProperty j
        (joinExtensionsRelativeComparison k
          (simplicialJoinInl Δ[1] (∂Δ[n] : SSet.{u}) ≫ joinedBoundaryToFirstOuterHorn n ≫ d) p) := by
      rw [hEdge]
      exact h j (monomorphisms.infer_property j)
    obtain ⟨fill⟩ := (hasLift_of_joinExtensionsRelativeComparison j k p
      (firstOuterEndpoint_isPushout n) (firstOuterHornToJoin_right n)
      (firstOuterEndpointToHorn_comp_firstOuterHornToJoin n) qsq hRel).exists_lift
    refine CommSq.HasLift.mk' ⟨i.inv ≫ fill.l, ?_, ?_⟩
    · rw [← Category.assoc]
      exact fill.fac_left
    · rw [Category.assoc, fill.fac_right, Iso.inv_hom_id_assoc]
  · intro h
    rw [SSet.rlp_monomorphisms]
    rintro _ _ _ ⟨n⟩
    let i := firstOuterJoinIso.{u} n
    let j := (boundary n).ι
    let k := stdSimplex.δ.{u} (1 : Fin 2)
    apply hasLiftingProperty_joinExtensionsRelativeComparison_of_isPushout_of_hasLift j k e p
      (firstOuterEndpoint_isPushout n) (firstOuterHornToJoin_right n)
      (firstOuterEndpointToHorn_comp_firstOuterHornToJoin n)
    intro d c qsq he
    let sq : CommSq d (horn (0 + n + 2) 0).ι p (i.inv ≫ c) := ⟨by
      simpa only [firstOuterHornToJoin, Category.assoc] using qsq.w⟩
    have hEdge : firstOuterHornInitialEdge n ≫ d = e := by
      simpa only [firstOuterHornInitialEdge, Category.assoc] using he
    obtain ⟨fill⟩ := (h n sq hEdge).exists_lift
    refine CommSq.HasLift.mk' ⟨i.hom ≫ fill.l, ?_, ?_⟩
    · rw [firstOuterHornToJoin, Category.assoc, Iso.inv_hom_id_assoc]
      exact fill.fac_left
    · rw [Category.assoc, fill.fac_right, Iso.hom_inv_id_assoc]

/-- Lifting the left one-horn is equivalent to lifting the source inclusion. -/
theorem hasLiftingProperty_leftOneHorn_iff_initialEndpoint {X Y : SSet.{u}} (p : X ⟶ Y) :
    HasLiftingProperty (horn 1 (0 : Fin 2)).ι p ↔
      HasLiftingProperty (stdSimplex.δ (1 : Fin 2)) p :=
  (HasLiftingProperty.iff_of_arrow_iso_left
    (Arrow.isoMk' (stdSimplex.δ (1 : Fin 2)) (horn 1 (0 : Fin 2)).ι hornOneZeroIso
      (Iso.refl _) (by simpa only [Iso.refl_hom, Category.comp_id] using hornOneZeroIso_hom_ι)) p).symm

private theorem firstOuterJoin_inverseEdge {X : SSet.{u}} (n : ℕ)
    (f : (Λ[0 + n + 2, 0] : SSet.{u}) ⟶ X)
    (hf : Nonempty (Edge.mk' (SSet.yonedaEquiv (firstOuterHornInitialEdge n ≫ f))).InvStruct) :
    Nonempty (Edge.mk' (SSet.yonedaEquiv
      (simplicialJoinInl Δ[1] (∂Δ[n] : SSet.{u}) ≫ joinedBoundaryToFirstOuterHorn n ≫ f))).InvStruct := by
  have hcomp : firstOuterHornInitialEdge n ≫ f =
      simplicialJoinInl Δ[1] (∂Δ[n] : SSet.{u}) ≫ joinedBoundaryToFirstOuterHorn n ≫ f :=
    Category.assoc _ _ _
  exact ⟨hf.some.ofEq (congrArg SSet.yonedaEquiv hcomp)⟩

/-- A first outer horn of dimension at least two extends if its initial edge has an inverse
with both inverse triangles (Riehl–Verity, Proposition D.4.6, first outer horn case). -/
theorem exists_firstOuterHornExtension_of_invStruct
    {X : SSet.{u}} [X.Quasicategory] (n : ℕ) (f : (Λ[0 + n + 2, 0] : SSet.{u}) ⟶ X)
    (hf : Nonempty (Edge.mk' (SSet.yonedaEquiv (firstOuterHornInitialEdge n ≫ f))).InvStruct) :
    ∃ g : (Δ[0 + n + 2] : SSet.{u}) ⟶ X, (horn (0 + n + 2) 0).ι ≫ g = f := by
  obtain ⟨g, hg⟩ := extend_join_boundary_on_inverse_edge (boundary n).ι
    (rightFibrations_leftJoinExtensionsRestrict_boundary n) (firstOuterJoin_isPushout n)
    (firstOuterHornToJoin_left n) (firstOuterHornToJoin_right n) f (firstOuterJoin_inverseEdge n f hf)
  exact ⟨(firstOuterJoinIso n).inv ≫ g, (Category.assoc _ _ _).symm.trans hg⟩

private theorem lift_join_boundary_on_inverse_edge
    {K L X Y P : SSet.{u}} [Y.Quasicategory] (j : K ⟶ L) [Mono j]
    (q : X ⟶ Y) [InnerFibration q]
    (hR : ∀ p : L ⟶ Y, rightFibrations (leftJoinExtensionsRestrict j p))
    {s : simplicialJoin (Λ[1, 0] : SSet.{u}) L ⟶ P} {t : simplicialJoin Δ[1] K ⟶ P}
    (po : IsPushout (simplicialJoinBifunctor.map (𝟙 _ ×ₘ j))
      (simplicialJoinBifunctor.map ((horn 1 (0 : Fin 2)).ι ×ₘ 𝟙 _)) s t)
    {w : P ⟶ simplicialJoin Δ[1] L}
    (hs : s ≫ w = simplicialJoinBifunctor.map ((horn 1 (0 : Fin 2)).ι ×ₘ 𝟙 L))
    (ht : t ≫ w = simplicialJoinBifunctor.map (𝟙 Δ[1] ×ₘ j))
    {u : P ⟶ X} {v : simplicialJoin Δ[1] L ⟶ Y} (sq : CommSq u w q v)
    (hu : Nonempty (Edge.mk' (SSet.yonedaEquiv
      (simplicialJoinInl Δ[1] K ≫ t ≫ u))).InvStruct) : sq.HasLift := by
  let : X.Quasicategory := quasicategory_of_innerFibration q
  let H : SSet.{u} := Λ[1, 0]
  let a := (horn 1 (0 : Fin 2)).ι
  let p : L ⟶ X := simplicialJoinInr H L ≫ s ≫ u
  let adjL := simplicialJoinUnderRightAdjunction L
  let adjK := simplicialJoinUnderRightAdjunction K
  have hbat : simplicialJoinInr Δ[1] K ≫ t ≫ u = j ≫ p :=
    joined_boundary_diagram j po u
  have hOver : simplicialJoinInr Δ[1] L ≫ v = p ≫ q := by
    have hMap : (simplicialJoinInr H L ≫ s) ≫ w = simplicialJoinInr Δ[1] L := by
      rw [Category.assoc, hs, simplicialJoinInr_naturality, Category.id_comp]
    calc
      _ = ((simplicialJoinInr H L ≫ s) ≫ w) ≫ v := by rw [hMap]
      _ = p ≫ q := by simp only [p, Category.assoc, sq.w]
  let aJoin : (simplicialJoinUnderRight L).obj H ⟶ Under.mk p :=
    Under.homMk (s ≫ u) rfl
  let bJoin : (simplicialJoinUnderRight K).obj (Δ[1] : SSet.{u}) ⟶ Under.mk (j ≫ p) :=
    Under.homMk (t ≫ u) hbat
  let cJoin : (simplicialJoinUnderRight L).obj (Δ[1] : SSet.{u}) ⟶ Under.mk (p ≫ q) :=
    Under.homMk v hOver
  let α : H ⟶ leftJoinExtensions p := adjL.homEquiv H (Under.mk p) aJoin
  let βK : (Δ[1] : SSet.{u}) ⟶ leftJoinExtensions (j ≫ p) :=
    adjK.homEquiv Δ[1] (Under.mk (j ≫ p)) bJoin
  let βL : (Δ[1] : SSet.{u}) ⟶ leftJoinExtensions (p ≫ q) :=
    adjL.homEquiv Δ[1] (Under.mk (p ≫ q)) cJoin
  let rK := leftJoinExtensionsPostcomp (j ≫ p) q ≫ (leftJoinExtensionsAssocIso j p q).hom
  let rL := leftJoinExtensionsRestrict j (p ≫ q)
  have htY : (t ≫ u) ≫ q = simplicialJoinBifunctor.map (𝟙 Δ[1] ×ₘ j) ≫ v := by
    rw [Category.assoc, sq.w, ← Category.assoc, ht]
  have hCompat : βK ≫ rK = βL ≫ rL := by
    let bPost := bJoin ≫ Under.homMk (V := Under.mk ((j ≫ p) ≫ q)) q rfl
    let bAssoc : (simplicialJoinUnderRight K).obj (Δ[1] : SSet.{u}) ⟶ Under.mk (j ≫ p ≫ q) :=
      Under.homMk bPost.right ((Under.w bPost).trans (Category.assoc j p q))
    let βPost : (Δ[1] : SSet.{u}) ⟶ leftJoinExtensions ((j ≫ p) ≫ q) :=
      adjK.homEquiv Δ[1] (Under.mk ((j ≫ p) ≫ q)) bPost
    let βAssoc : (Δ[1] : SSet.{u}) ⟶ leftJoinExtensions (j ≫ p ≫ q) :=
      adjK.homEquiv Δ[1] (Under.mk (j ≫ p ≫ q)) bAssoc
    have hPost : βK ≫ leftJoinExtensionsPostcomp (j ≫ p) q = βPost :=
      leftJoinExtensionsPostcomp_homEquiv (j ≫ p) q bJoin
    have hAssoc : βPost ≫ (leftJoinExtensionsAssocIso j p q).hom = βAssoc :=
      leftJoinExtensionsAssocIso_homEquiv j p q bPost
    have hRest : βL ≫ rL =
        adjK.homEquiv Δ[1] (Under.mk (j ≫ p ≫ q)) (restrictJoinUnderRight j (p ≫ q) cJoin) :=
      leftJoinExtensionsRestrict_homEquiv j (p ≫ q) cJoin
    have hSame : bAssoc = restrictJoinUnderRight j (p ≫ q) cJoin :=
      Under.UnderMorphism.ext htY
    have hMap : βAssoc = βL ≫ rL :=
      (congrArg (adjK.homEquiv Δ[1] (Under.mk (j ≫ p ≫ q))) hSame).trans hRest.symm
    exact (Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (leftJoinExtensionsAssocIso j p q).hom) hPost).trans (hAssoc.trans hMap))
  let β : (Δ[1] : SSet.{u}) ⟶ pullback rK rL := pullback.lift βK βL hCompat
  let ρ : leftJoinExtensions p ⟶ pullback rK rL := leftJoinExtensionsRelativeComparison j p q
  have hρK : ρ ≫ pullback.fst rK rL = leftJoinExtensionsRestrict j p :=
    leftJoinExtensionsRelativeComparison_fst j p q
  have hρL : ρ ≫ pullback.snd rK rL = leftJoinExtensionsPostcomp p q :=
    leftJoinExtensionsRelativeComparison_snd j p q
  have hβK : β ≫ pullback.fst rK rL = βK := pullback.lift_fst _ _ _
  have hβL : β ≫ pullback.snd rK rL = βL := pullback.lift_snd _ _ _
  have comm : CommSq α a ρ β := ⟨by
    apply pullback.hom_ext
    · change (α ≫ ρ) ≫ pullback.fst rK rL = (a ≫ β) ≫ pullback.fst rK rL
      simp only [Category.assoc, hρK, hβK]
      have h₁ : α ≫ leftJoinExtensionsRestrict j p =
          adjK.homEquiv H (Under.mk (j ≫ p)) (restrictJoinUnderRight j p aJoin) :=
        leftJoinExtensionsRestrict_homEquiv j p aJoin
      have h₂ : adjK.homEquiv H (Under.mk (j ≫ p)) ((simplicialJoinUnderRight K).map a ≫ bJoin) =
          a ≫ βK := adjK.homEquiv_naturality_left a bJoin
      exact h₁.trans ((congrArg (adjK.homEquiv H (Under.mk (j ≫ p)))
        (Under.UnderMorphism.ext (po.w_assoc u))).trans h₂)
    · change (α ≫ ρ) ≫ pullback.snd rK rL = (a ≫ β) ≫ pullback.snd rK rL
      simp only [Category.assoc, hρL, hβL]
      have h₁ : α ≫ leftJoinExtensionsPostcomp p q =
          adjL.homEquiv H (Under.mk (p ≫ q))
            (aJoin ≫ Under.homMk (V := Under.mk (p ≫ q)) q rfl) :=
        leftJoinExtensionsPostcomp_homEquiv p q aJoin
      have h₂ : adjL.homEquiv H (Under.mk (p ≫ q)) ((simplicialJoinUnderRight L).map a ≫ cJoin) =
          a ≫ βL := adjL.homEquiv_naturality_left a cJoin
      have hsY : (s ≫ u) ≫ q = simplicialJoinBifunctor.map (a ×ₘ 𝟙 L) ≫ v := by
        rw [Category.assoc, sq.w, ← Category.assoc, hs]
      exact h₁.trans ((congrArg (adjL.homEquiv H (Under.mk (p ≫ q)))
        (Under.UnderMorphism.ext hsY)).trans h₂)⟩
  let π := pullback.fst rK rL ≫ leftJoinExtensionsProjection (j ≫ p)
  have hπ : rightFibrations π := rightFibrations.comp_mem _ _
    (rightFibrations.pullback_fst rK rL (hR (p ≫ q))) (rightFibrations_leftJoinExtensionsProjection _)
  let : InnerFibration π := (innerFibration_iff π).2 (rightFibrations_le_innerFibrations _ hπ)
  let : Quasicategory (pullback rK rL) := quasicategory_of_innerFibration π
  have hproj : β ≫ π = simplicialJoinInl Δ[1] K ≫ t ≫ u := by
    change β ≫ pullback.fst rK rL ≫ leftJoinExtensionsProjection (j ≫ p) = _
    rw [← Category.assoc, hβK]
    exact simplicialJoinUnderRight_homEquiv_projection bJoin
  let e := Edge.mk' (SSet.yonedaEquiv β)
  have eπ : (e.map π).edge = SSet.yonedaEquiv (simplicialJoinInl Δ[1] K ≫ t ≫ u) :=
    (SSet.yonedaEquiv_comp β π).symm.trans (congrArg SSet.yonedaEquiv hproj)
  have hβ : Nonempty e.InvStruct :=
    rightFibrations_reflect_edgeInvStruct hπ e ⟨hu.some.ofEq eπ.symm⟩
  obtain ⟨lift⟩ := (rightFibrations_hasLift_hornOneZero_of_edgeInvStruct
    (rightFibrations_leftJoinExtensionsRelativeComparison j p q) comm hβ).exists_lift
  let small : (simplicialJoinUnderRight L).obj (Δ[1] : SSet.{u}) ⟶ Under.mk p :=
    (adjL.homEquiv Δ[1] (Under.mk p)).symm lift.l
  have heq : adjL.homEquiv Δ[1] (Under.mk p) small = lift.l :=
    (adjL.homEquiv Δ[1] (Under.mk p)).apply_symm_apply lift.l
  have hFirst : lift.l ≫ leftJoinExtensionsRestrict j p = βK := by
    calc
      _ = (lift.l ≫ ρ) ≫ pullback.fst rK rL :=
        (congrArg (lift.l ≫ ·) hρK.symm).trans (Category.assoc _ _ _).symm
      _ = β ≫ pullback.fst rK rL := congrArg (· ≫ pullback.fst rK rL) lift.fac_right
      _ = _ := hβK
  have hSecond : lift.l ≫ leftJoinExtensionsPostcomp p q = βL := by
    calc
      _ = (lift.l ≫ ρ) ≫ pullback.snd rK rL :=
        (congrArg (lift.l ≫ ·) hρL.symm).trans (Category.assoc _ _ _).symm
      _ = β ≫ pullback.snd rK rL := congrArg (· ≫ pullback.snd rK rL) lift.fac_right
      _ = _ := hβL
  let l : simplicialJoin Δ[1] L ⟶ X := small.right
  refine ⟨⟨⟨l, po.hom_ext ?_ ?_, ?_⟩⟩⟩
  · have h : adjL.homEquiv H (Under.mk p) ((simplicialJoinUnderRight L).map a ≫ small) = α :=
      (adjL.homEquiv_naturality_left a small).trans ((congrArg (a ≫ ·) heq).trans lift.fac_left)
    rw [← Category.assoc, hs]
    exact congrArg Under.Hom.right ((adjL.homEquiv H (Under.mk p)).injective h)
  · have h : adjK.homEquiv Δ[1] (Under.mk (j ≫ p)) (restrictJoinUnderRight j p small) = βK :=
      (leftJoinExtensionsRestrict_homEquiv j p small).symm.trans
        ((congrArg (· ≫ leftJoinExtensionsRestrict j p) heq).trans hFirst)
    rw [← Category.assoc, ht]
    exact congrArg Under.Hom.right ((adjK.homEquiv Δ[1] (Under.mk (j ≫ p))).injective h)
  · have h : adjL.homEquiv Δ[1] (Under.mk (p ≫ q))
        (small ≫ Under.homMk (V := Under.mk (p ≫ q)) q rfl) = βL :=
      (leftJoinExtensionsPostcomp_homEquiv p q small).symm.trans
        ((congrArg (· ≫ leftJoinExtensionsPostcomp p q) heq).trans hSecond)
    exact congrArg Under.Hom.right ((adjL.homEquiv Δ[1] (Under.mk (p ≫ q))).injective h)

/-- A first outer horn with an invertible initial edge lifts over any prescribed simplex
along an inner fibration with quasicategory base. -/
theorem hasLift_firstOuterHorn_of_invStruct
    {X Y : SSet.{u}} [Y.Quasicategory] (q : X ⟶ Y) [InnerFibration q] (n : ℕ)
    {f : (Λ[0 + n + 2, 0] : SSet.{u}) ⟶ X} {g : (Δ[0 + n + 2] : SSet.{u}) ⟶ Y}
    (sq : CommSq f (horn (0 + n + 2) 0).ι q g)
    (hf : Nonempty (Edge.mk' (SSet.yonedaEquiv (firstOuterHornInitialEdge n ≫ f))).InvStruct) :
    sq.HasLift := by
  let e := firstOuterJoinIso n
  let w := firstOuterHornToJoin n
  have hrel : CommSq f w q (e.hom ≫ g) := ⟨by
    change f ≫ q = ((horn (0 + n + 2) 0).ι ≫ e.inv) ≫ e.hom ≫ g
    rw [Category.assoc, Iso.inv_hom_id_assoc, sq.w]⟩
  obtain ⟨lift⟩ := (lift_join_boundary_on_inverse_edge (boundary n).ι q
    (rightFibrations_leftJoinExtensionsRestrict_boundary n) (firstOuterJoin_isPushout n)
    (firstOuterHornToJoin_left n) (firstOuterHornToJoin_right n) hrel
    (firstOuterJoin_inverseEdge n f hf)).exists_lift
  refine ⟨⟨⟨e.inv ≫ lift.l, ?_, ?_⟩⟩⟩
  · rw [← Category.assoc]
    exact lift.fac_left
  · rw [Category.assoc, lift.fac_right, Iso.inv_hom_id_assoc]

-- The initial edge is the nonidentity arrow in the walking isomorphism.
example : ∃ f : (Λ[2, 0] : SSet.{u}) ⟶ coherentIso.{u},
    SSet.yonedaEquiv (firstOuterHornInitialEdge 0 ≫ f) = coherentIso.hom.edge ∧
      ∃ g : (Δ[2] : SSet.{u}) ⟶ coherentIso.{u}, (horn 2 0).ι ≫ g = f := by
  let f := (horn.{u} 2 0).ι ≫ SSet.yonedaEquiv.symm coherentIso.homInvId.simplex
  have hδ : SimplexCategory.mkOfLe (0 : Fin 3) 1 (Fin.zero_le _) =
      SimplexCategory.δ (2 : Fin 3) := by
    ext k : 3
    fin_cases k <;> rfl
  have hedge : SSet.yonedaEquiv (firstOuterHornInitialEdge 0 ≫ f) = coherentIso.hom.edge := by
    dsimp only [f]
    rw [← Category.assoc, firstOuterHornInitialEdge_ι, hδ,
      SSet.yonedaEquiv_symm_naturality_left, Equiv.apply_symm_apply]
    exact coherentIso.homInvId.d₂
  exact ⟨f, hedge, exists_firstOuterHornExtension_of_invStruct 0 f
    ⟨coherentIso.invStructHom.ofEq hedge.symm⟩⟩

-- The first horn of an invertible triangle lifts over the projection of a product.
example :
    let X := coherentIso.{u} ⨯ coherentIso.{u}
    let g : (Δ[2] : SSet.{u}) ⟶ coherentIso.{u} := SSet.yonedaEquiv.symm coherentIso.homInvId.simplex
    let f := (horn 2 0).ι ≫ g ≫ prod.lift (𝟙 coherentIso.{u}) (𝟙 coherentIso.{u})
    ∃ l : (Δ[2] : SSet.{u}) ⟶ X, (horn 2 0).ι ≫ l = f ∧ l ≫ prod.fst = g := by
  let X := coherentIso.{u} ⨯ coherentIso.{u}
  let d : coherentIso.{u} ⟶ X := prod.lift (𝟙 _) (𝟙 _)
  let q : X ⟶ coherentIso.{u} := prod.fst
  let g : (Δ[2] : SSet.{u}) ⟶ coherentIso.{u} := SSet.yonedaEquiv.symm coherentIso.homInvId.simplex
  let f := (horn 2 0).ι ≫ g ≫ d
  change ∃ l : (Δ[2] : SSet.{u}) ⟶ X, (horn 2 0).ι ≫ l = f ∧ l ≫ q = g
  let : InnerFibration q := (innerFibration_iff q).2
    (innerFibrations.of_isPullback (IsPullback.of_hasBinaryProduct' coherentIso.{u} coherentIso.{u}).flip
      ((innerFibration_iff (terminal.from coherentIso.{u})).1 inferInstance))
  let sq : CommSq f (horn 2 0).ι q g := ⟨by simp [f, d, q]⟩
  have hδ : SimplexCategory.mkOfLe (0 : Fin 3) 1 (Fin.zero_le _) =
      SimplexCategory.δ (2 : Fin 3) := by
    ext i : 3
    fin_cases i <;> rfl
  have hBase : SSet.yonedaEquiv ((firstOuterHornInitialEdge 0 ≫ (horn 2 0).ι) ≫ g) =
      coherentIso.hom.edge := by
    dsimp only [g]
    rw [firstOuterHornInitialEdge_ι, hδ, SSet.yonedaEquiv_symm_naturality_left, Equiv.apply_symm_apply]
    exact coherentIso.homInvId.d₂
  have hEdge : (coherentIso.hom.map d).edge = SSet.yonedaEquiv (firstOuterHornInitialEdge 0 ≫ f) := by
    change d.app _ coherentIso.hom.edge = _
    dsimp only [f]
    rw [← Category.assoc, ← Category.assoc, SSet.yonedaEquiv_comp, hBase]
  obtain ⟨l⟩ := (hasLift_firstOuterHorn_of_invStruct q 0 sq
    ⟨(coherentIso.invStructHom.map d).ofEq hEdge⟩).exists_lift
  exact ⟨l.l, l.fac_left, l.fac_right⟩

end LeanFormalizations.Quasicategories
