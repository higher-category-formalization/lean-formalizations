module

public import LeanFormalizations.Quasicategories.SubdivisionRightCone
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Basic

import LeanFormalizations.Quasicategories.RightConeAnodyne
import LeanFormalizations.Quasicategories.SubdivisionHorn
import LeanFormalizations.Quasicategories.SubdivisionHornVertex

/-!
# Subdivision of anodyne morphisms

The subdivision of a standard simplex is the right cone on its subdivided
boundary. The horn inclusion factors through the right cone on the subdivided
horn, using the Kan-anodyne vertex at the horn index. Transposing horn lifting
problems gives preservation of Kan fibrations by extension and preservation of
all Kan-anodyne morphisms by subdivision.

See [Kerodon, Proposition 3.3.5.3](https://kerodon.net/tag/00Z3) and
[Corollary 3.3.5.4](https://kerodon.net/tag/00Z4). The right-cone argument
follows [Jardine, *Simplicial approximation*, Lemmas 6.3–6.4](https://www2.math.ethz.ch/EMIS/journals/TAC/volumes/12/2/12-02.pdf#page=28).
-/

public section

open CategoryTheory Limits MorphismProperty Opposite PartialOrder SSet
open HomotopicalAlgebra
open scoped CategoryTheory.Prod Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.Quasicategories

noncomputable section

private theorem subcomplex_eqToHom_comp_ι {X : SSet.{u}} {A B : X.Subcomplex} (h : A = B) :
    Subcomplex.toSSetFunctor.map (eqToHom h) ≫ B.ι = A.ι := by
  subst B
  change Subcomplex.toSSetFunctor.map (𝟙 A) ≫ A.ι = A.ι
  exact (congrArg (fun f : A.toSSet ⟶ A.toSSet => f ≫ A.ι)
    (Subcomplex.toSSetFunctor.map_id A)).trans (Category.id_comp A.ι)

private theorem hornFlagRange (n : ℕ) (i : Fin (n + 2)) :
    Subcomplex.range (subdivisionHornFlagInclusion.{u} n i) = subdivisionHorn.{u} (n + 1) i := by
  ext d c
  rw [mem_range_subdivisionHornFlagInclusion_iff, mem_subdivisionHorn_iff]

private def hornFlagIso (n : ℕ) (i : Fin (n + 2)) :
    nerve (SubdivisionHornSubsets.{u} n i) ≅ sd.obj (horn.{u} (n + 1) i : SSet.{u}) :=
  asIso (Subcomplex.toRange (subdivisionHornFlagInclusion n i)) ≪≫
    Subcomplex.toSSetFunctor.mapIso (eqToIso (hornFlagRange n i)) ≪≫ (sdHornIso _ i).symm

set_option backward.isDefEq.respectTransparency false in
private theorem hornFlagIso_ι (n : ℕ) (i : Fin (n + 2)) :
    (hornFlagIso.{u} n i).hom ≫ sd.map (horn.{u} (n + 1) i).ι ≫
      (stdSimplex.sdIso.app ⦋n + 1⦌).hom = subdivisionHornFlagInclusion n i := by
  rw [← sdHornIso_hom_ι]
  simp only [hornFlagIso, Iso.trans_hom, Functor.mapIso_hom, asIso_hom, Category.assoc,
    Iso.symm_hom, Iso.inv_hom_id_assoc, eqToIso.hom]
  rw [subcomplex_eqToHom_comp_ι, Subcomplex.toRange_ι]

private def hornIndex (n : ℕ) (i : Fin (n + 2)) : (Λ[n + 1, i] : SSet.{u}) _⦋0⦌ :=
  ⟨stdSimplex.obj₀Equiv.symm i, by
    obtain ⟨j, hj⟩ := exists_ne i
    refine (mem_horn_iff_notMem_range _ _).2 ⟨j, hj, ?_⟩
    rintro ⟨a, ha⟩
    exact hj ha.symm⟩

set_option backward.isDefEq.respectTransparency false in
private theorem hornIndex_ι (n : ℕ) (i : Fin (n + 2)) :
    (SSet.const (hornIndex n i) : (Δ[0] : SSet.{u}) ⟶ Λ[n + 1, i]) ≫ (horn (n + 1) i).ι =
      stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ i) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_map]
  rfl

set_option backward.isDefEq.respectTransparency false in
private theorem anodyneExtensions_sd_hornIndex (n : ℕ) (i : Fin (n + 2))
    (w : (sd.obj (Δ[0] : SSet.{u})) _⦋0⦌) :
    SSet.anodyneExtensions
      (SSet.const ((sd.map (SSet.const (hornIndex n i) :
        (Δ[0] : SSet.{u}) ⟶ Λ[n + 1, i])).app (op ⦋0⦌) w) :
          (Δ[0] : SSet.{u}) ⟶ sd.obj (Λ[n + 1, i] : SSet.{u})) := by
  let b : (Δ[0] : SSet.{u}) ⟶ Λ[n + 1, i] := SSet.const (hornIndex n i)
  let m := sd.map (horn.{u} (n + 1) i).ι ≫ (stdSimplex.sdIso.app ⦋n + 1⦌).hom
  let v := (sd.map b).app (op ⦋0⦌) w
  let f := SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ i
  let w' := (stdSimplex.sdIso.app ⦋0⦌).hom.app (op ⦋0⦌) w
  have hm : sd.map b ≫ m = (stdSimplex.sdIso.app ⦋0⦌).hom ≫ SimplexCategory.sd.map f := by
    dsimp only [m, b]
    rw [← Category.assoc, ← Functor.map_comp, hornIndex_ι]
    exact stdSimplex.sdIso.hom.naturality f
  have hv : m.app (op ⦋0⦌) v = ComposableArrows.mk₀ (subdivisionHornSingleton n i).val :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hm (op ⦋0⦌)) w).trans (sd_map_hornIndex n i w')
  let : Mono m := by
    dsimp only [m]
    rw [← sdHornIso_hom_ι]
    infer_instance
  let pt : (Δ[0] : SSet.{u}) ⟶ nerve (SubdivisionHornSubsets.{u} n i) :=
    SSet.const (ComposableArrows.mk₀ (subdivisionHornSingleton n i))
  have hc : pt ≫ (hornFlagIso n i).hom = SSet.const v := by
    apply (cancel_mono m).1
    rw [Category.assoc, hornFlagIso_ι, subdivisionHornSingleton_comp_flagInclusion, SSet.const_comp, hv]
  change SSet.anodyneExtensions (SSet.const v : (Δ[0] : SSet.{u}) ⟶ _)
  rw [← hc]
  exact SSet.anodyneExtensions.comp_mem _ _ (anodyneExtensions_subdivisionHornSingleton n i)
    (SSet.anodyneExtensions.of_isIso _)

set_option backward.isDefEq.respectTransparency false in
private theorem subdivisionRightConeBase_range (n : ℕ) :
    (Subcomplex.range (subdivisionRightConeBase.{u} n)) =
    (subdivisionBoundary.{u} n).preimage (stdSimplex.sdIso.app ⦋n⦌).hom := by
  ext d x
  rcases d with ⟨⟨d⟩⟩
  let c := (stdSimplex.sdIso.{u}.app ⦋n⦌).hom.app (op ⦋d⦌) x
  change _ ↔ c ∈ (subdivisionBoundary n).obj (op ⦋d⦌)
  rw [mem_range_subdivisionRightConeBase_iff, mem_subdivisionBoundary_iff]
  constructor
  · rintro ⟨i, h⟩
    exact ⟨i, h (Fin.last d)⟩
  · rintro ⟨i, h⟩
    exact ⟨i, fun j hj => h ((leOfHom (c.map (homOfLE (Fin.le_last j)))) hj)⟩

private theorem subdivisionRightConeBase_range_under_stdIso (n : ℕ) :
    Subcomplex.range (subdivisionRightConeBase.{u} n ≫ (stdSimplex.sdIso.app ⦋n⦌).hom) =
      subdivisionBoundary.{u} n := by
  rw [Subcomplex.range_comp, subdivisionRightConeBase_range]
  exact Subcomplex.preimage_image_of_isIso _ _

private def subdivisionBoundaryIso (n : ℕ) :
    nerve (SubdivisionProperSubsets.{u} n) ≅ sd.obj (SSet.boundary.{u} n : SSet.{u}) :=
  asIso (Subcomplex.toRange (subdivisionRightConeBase n ≫ (stdSimplex.sdIso.app ⦋n⦌).hom)) ≪≫
    Subcomplex.toSSetFunctor.mapIso (eqToIso (subdivisionRightConeBase_range_under_stdIso n)) ≪≫
      (sdBoundaryIso n).symm

set_option backward.isDefEq.respectTransparency false in
private theorem subdivisionBoundaryIso_commutes (n : ℕ) :
    (subdivisionBoundaryIso.{u} n).hom ≫ sd.map (SSet.boundary.{u} n).ι =
      subdivisionRightConeBase n := by
  apply (cancel_mono (stdSimplex.sdIso.app ⦋n⦌).hom).1
  rw [Category.assoc, ← sdBoundaryIso_hom_ι]
  simp only [subdivisionBoundaryIso, Iso.trans_hom, Functor.mapIso_hom, asIso_hom, Category.assoc,
    Iso.symm_hom, Iso.inv_hom_id_assoc, eqToIso.hom]
  rw [subcomplex_eqToHom_comp_ι, Subcomplex.toRange_ι]

/-- The actual subdivided simplex is the right cone on its subdivided boundary. -/
def subdivisionBoundaryRightConeIso (d : ℕ) :
    simplicialJoin (sd.obj (boundary.{u} d : SSet.{u})) Δ[0] ≅
      sd.obj (Δ[d] : SSet.{u}) :=
  simplicialJoinBifunctor.mapIso
      ((subdivisionBoundaryIso.{u} d).symm.prod (Iso.refl (Δ[0] : SSet.{u}))) ≪≫
    subdivisionRightConeIso d

set_option backward.isDefEq.respectTransparency false in
/-- The cone inclusion is subdivision of the actual boundary inclusion. -/
theorem subdivisionBoundaryRightConeIso_inl (d : ℕ) :
    simplicialJoinInl (sd.obj (boundary.{u} d : SSet.{u})) Δ[0] ≫
      (subdivisionBoundaryRightConeIso d).hom = sd.map (boundary.{u} d).ι := by
  change _ ≫ (simplicialJoinBifunctor.map ((subdivisionBoundaryIso.{u} d).inv ×ₘ 𝟙 (Δ[0] : SSet.{u})) ≫
    (subdivisionRightConeIso d).hom) = _
  rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc, subdivisionRightConeIso_inl,
    ← subdivisionBoundaryIso_commutes, Iso.inv_hom_id_assoc]

set_option backward.isDefEq.respectTransparency false in
/-- The cone point maps to the full ordinal subset. -/
theorem subdivisionBoundaryRightConeIso_inr (d : ℕ) :
    simplicialJoinInr (sd.obj (boundary.{u} d : SSet.{u})) Δ[0] ≫
      (subdivisionBoundaryRightConeIso d).hom =
      SSet.const (ComposableArrows.mk₀ (subdivisionFullSet d)) ≫
        (stdSimplex.sdIso.app ⦋d⦌).inv := by
  change _ ≫ (simplicialJoinBifunctor.map ((subdivisionBoundaryIso.{u} d).inv ×ₘ
    𝟙 (Δ[0] : SSet.{u})) ≫ (subdivisionRightConeIso d).hom) = _
  rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp,
    subdivisionRightConeIso_inr]

set_option backward.isDefEq.respectTransparency false in
/-- Subdivision takes every horn inclusion to a Kan-anodyne map. -/
theorem anodyneExtensions_sd_map_horn (n : ℕ) (i : Fin (n + 2)) :
    SSet.anodyneExtensions (sd.map (horn.{u} (n + 1) i).ι) := by
  have h : horn.{u} (n + 1) i ≤ boundary.{u} (n + 1) := by
    rw [horn_eq_iSup, boundary_eq_iSup]
    exact iSup_le (fun j ↦ le_iSup (fun k ↦ stdSimplex.face {k}ᶜ) j.val)
  let f := Subcomplex.homOfLE h
  have hf : f ≫ (boundary.{u} (n + 1)).ι = (horn.{u} (n + 1) i).ι := Subcomplex.homOfLE_ι _
  have hfac : sd.map f ≫ sd.map (boundary.{u} (n + 1)).ι ≫
      (stdSimplex.sdIso.app ⦋n + 1⦌).hom =
      (sdHornIso.{u} (n + 1) i).hom ≫ (subdivisionHorn.{u} (n + 1) i).ι := by
    rw [← Category.assoc, ← Functor.map_comp, hf, sdHornIso_hom_ι]
  let : Mono (sd.map f) := mono_of_mono_fac hfac
  let singleton : PartialOrder.NonemptyFiniteChains (ULift.{u} (Fin 1)) :=
    { finset := {ULift.up 0}
      comparable := fun a b ↦ le_total a.val b.val }
  let w' : (SimplexCategory.sd.{u}.obj ⦋0⦌) _⦋0⦌ := ComposableArrows.mk₀ singleton
  let w := (stdSimplex.sdIso.app ⦋0⦌).inv.app (op ⦋0⦌) w'
  have hv := anodyneExtensions_sd_hornIndex n i w
  have hc : SSet.anodyneExtensions
      (sd.map f ≫ simplicialJoinInl (sd.obj (boundary.{u} (n + 1) : SSet.{u})) Δ[0] ≫
        (subdivisionBoundaryRightConeIso (n + 1)).hom) := by
    rw [← Category.assoc, ← simplicialJoinInl_naturality (sd.map f) (𝟙 (Δ[0] : SSet.{u}))]
    exact SSet.anodyneExtensions.comp_mem _ _
      (SSet.anodyneExtensions.comp_mem _ _
        (anodyneExtensions_simplicialJoinInl_point_of_anodyne_vertex _ hv)
        (anodyneExtensions_simplicialJoin_map_point (sd.map f)))
      (SSet.anodyneExtensions.of_isIso _)
  rw [subdivisionBoundaryRightConeIso_inl, ← Functor.map_comp, hf] at hc
  exact hc

/-- The ordinary extension functor preserves Kan fibrations over arbitrary bases. -/
theorem fibration_ex_map {X Y : SSet.{u}} (p : X ⟶ Y) [Fibration p] :
    Fibration (SSet.ex.map p) := by
  rw [SSet.modelCategoryQuillen.fibration_iff]
  intro A B j hj
  simp only [SSet.modelCategoryQuillen.J, iSup_iff] at hj
  obtain ⟨n, ⟨i⟩⟩ := hj
  apply (SSet.sdExAdjunction.hasLiftingProperty_iff _ p).mp
  exact anodyneExtensions_sd_map_horn n i p ((HomotopicalAlgebra.fibration_iff _).1 inferInstance)

/-- Barycentric subdivision preserves every Kan-anodyne morphism. -/
theorem anodyneExtensions_sd_map {X Y : SSet.{u}} {f : X ⟶ Y}
    (hf : SSet.anodyneExtensions f) : SSet.anodyneExtensions (SSet.sd.map f) := by
  intro A B p hp
  let : Fibration p := (HomotopicalAlgebra.fibration_iff p).2 hp
  apply (SSet.sdExAdjunction.hasLiftingProperty_iff f p).mpr
  exact hf (SSet.ex.map p) ((HomotopicalAlgebra.fibration_iff _).1 (fibration_ex_map p))

end

end LeanFormalizations.Quasicategories
