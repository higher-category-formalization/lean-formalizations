module

public import LeanFormalizations.Quasicategories.EquivalenceCoreKanFibration
public import LeanFormalizations.Quasicategories.InnerHornOrdinaryNerve
public import LeanFormalizations.Quasicategories.SimplicialLocalFibration

/-!
# Ordinary isofibrations and the nerve

Cisinski, *Higher Categories and Homotopical Algebra*, Remark 3.3.16.
The ordinary nerve identifies the given isomorphism and its chosen source
with the actual edge and source in the simplicial lifting test.
-/

public section

open CategoryTheory Opposite SSet
open scoped Simplicial

universe u v

namespace LeanFormalizations.Quasicategories

open SimplicialLocalFibration

variable {C D : Type u} [Category.{v} C] [Category.{v} D]

private def nervePoint (x : C) : (Δ[0] : SSet.{max u v}) ⟶ nerve C :=
  (yonedaEquiv (X := nerve C) (n := ⦋0⦌)).symm (nerveEquiv.symm x)

private def nerveEdge {x y : C} (f : x ⟶ y) : (Δ[1] : SSet.{max u v}) ⟶ nerve C :=
  (yonedaEquiv (X := nerve C) (n := ⦋1⦌)).symm (ComposableArrows.mk₁ f)

private theorem nervePoint_injective :
    Function.Injective (nervePoint : C → ((Δ[0] : SSet.{max u v}) ⟶ nerve C)) :=
  yonedaEquiv.symm.injective.comp nerveEquiv.symm.injective

private theorem nervePoint_surjective :
    Function.Surjective (nervePoint : C → ((Δ[0] : SSet.{max u v}) ⟶ nerve C)) :=
  yonedaEquiv.symm.surjective.comp nerveEquiv.symm.surjective

private theorem yonedaEquiv_nervePoint (x : C) :
    yonedaEquiv (nervePoint x) = nerveEquiv.symm x :=
  (yonedaEquiv (X := nerve C) (n := ⦋0⦌)).apply_symm_apply _

private theorem yonedaEquiv_nerveEdge {x y : C} (f : x ⟶ y) :
    yonedaEquiv (nerveEdge f) = ComposableArrows.mk₁ f :=
  (yonedaEquiv (X := nerve C) (n := ⦋1⦌)).apply_symm_apply _

private theorem exists_nerveEdge (e : (Δ[1] : SSet.{max u v}) ⟶ nerve C) :
    ∃ (x y : C) (f : x ⟶ y), e = nerveEdge f := by
  obtain ⟨x, y, f, hf⟩ := ComposableArrows.mk₁_surjective (yonedaEquiv e)
  exact ⟨x, y, f, yonedaEquiv.injective (hf.trans (yonedaEquiv_nerveEdge f).symm)⟩

private theorem nerveEdge_source {x y : C} (f : x ⟶ y) :
    stdSimplex.δ (1 : Fin 2) ≫ nerveEdge f = nervePoint x := by
  exact (stdSimplex.δ_comp_yonedaEquiv_symm (X := nerve C) (ComposableArrows.mk₁ f)
    (1 : Fin 2)).trans (congrArg (yonedaEquiv (X := nerve C) (n := ⦋0⦌)).symm
      (ComposableArrows.ext₀ rfl))

private theorem nervePoint_comp (F : C ⥤ D) (x : C) :
    nervePoint x ≫ nerveMap F = nervePoint (F.obj x) := by
  apply yonedaEquiv.injective
  rw [yonedaEquiv_comp, yonedaEquiv_nervePoint, yonedaEquiv_nervePoint]
  exact nerveMap_app_mk₀ F x

private theorem nerveEdge_comp (F : C ⥤ D) {x y : C} (f : x ⟶ y) :
    nerveEdge f ≫ nerveMap F = nerveEdge (F.map f) := by
  apply yonedaEquiv.injective
  rw [yonedaEquiv_comp, yonedaEquiv_nerveEdge, yonedaEquiv_nerveEdge]
  exact nerveMap_app_mk₁ F f

private theorem isHomLift_iff_nerveEdge_comp (F : C ⥤ D) {x y : C} {a b : D}
    (f : x ⟶ y) (g : a ⟶ b) : F.IsHomLift g f ↔ nerveEdge f ≫ nerveMap F = nerveEdge g := by
  rw [nerveEdge_comp]
  constructor
  · intro h
    obtain ⟨⟩ := h
    rfl
  · intro h
    have hArrow : Arrow.mk (F.map f) = Arrow.mk g :=
      ComposableArrows.arrowEquiv.symm.injective (yonedaEquiv.symm.injective h)
    have hSource := congrArg Arrow.left hArrow
    have hTarget := congrArg Arrow.right hArrow
    change F.obj x = a at hSource
    change F.obj y = b at hTarget
    subst a b
    rw [Arrow.mk_inj] at hArrow
    rw [← hArrow]
    infer_instance

private theorem isIso_iff_edgeMk_invStruct {x y : C} (f : x ⟶ y) :
    IsIso f ↔ Nonempty (nerve.edgeMk f).InvStruct := by
  constructor
  · intro h
    refine ⟨⟨nerve.edgeMk (inv f), ?_, ?_⟩⟩
    · rw [← nerve.edgeMk_id]
      exact ((nerve.nonempty_compStruct_iff _ _ _).mpr (IsIso.hom_inv_id _)).some
    · rw [← nerve.edgeMk_id]
      exact ((nerve.nonempty_compStruct_iff _ _ _).mpr (IsIso.inv_hom_id _)).some
  · rintro ⟨h⟩
    refine ⟨⟨nerve.homEquiv h.inv, ?_, ?_⟩⟩
    · have hh := nerve.homEquiv_comp h.homInvId
      rw [nerve.homEquiv_edgeMk, nerve.homEquiv_id] at hh
      exact hh
    · have hh := nerve.homEquiv_comp h.invHomId
      rw [nerve.homEquiv_edgeMk, nerve.homEquiv_id] at hh
      exact hh

private theorem isIso_iff_nerveEdge_invStruct {x y : C} (f : x ⟶ y) :
    IsIso f ↔ Nonempty (Edge.mk' (yonedaEquiv (nerveEdge f))).InvStruct := by
  rw [yonedaEquiv_nerveEdge, isIso_iff_edgeMk_invStruct]
  exact ⟨fun ⟨h⟩ => ⟨h.ofEq rfl⟩, fun ⟨h⟩ => ⟨h.ofEq rfl⟩⟩

/-- The actual ordinary nerve map is an isofibration precisely when the
functor lifts each given isomorphism with its prescribed source. -/
theorem quasicategoryIsofibrations_nerveMap_iff (F : C ⥤ D) :
    quasicategoryIsofibrations (nerveMap F) ↔ LiftsIsomorphisms F := by
  rw [quasicategoryIsofibrations_iff_innerFibration_and_liftsEquivalenceEdges,
    and_iff_right (ordinaryNerveMap_innerFibration F)]
  constructor
  · intro hlift x y e
    obtain ⟨l, hSource, hLift, hInv⟩ := hlift (nervePoint x) (nerveEdge e.hom)
      ((nervePoint_comp _ _).trans (nerveEdge_source _).symm)
      ((isIso_iff_nerveEdge_invStruct _).mp inferInstance)
    obtain ⟨a, b, f, rfl⟩ := exists_nerveEdge l
    rw [nerveEdge_source] at hSource
    obtain rfl := nervePoint_injective hSource
    have : IsIso f := (isIso_iff_nerveEdge_invStruct _).mpr hInv
    exact ⟨b, asIso f, (isHomLift_iff_nerveEdge_comp _ _ _).mpr hLift⟩
  · intro hlift a e hSource hInv
    obtain ⟨x, rfl⟩ := nervePoint_surjective a
    obtain ⟨b, y, f, rfl⟩ := exists_nerveEdge e
    rw [nervePoint_comp, nerveEdge_source] at hSource
    obtain rfl := (nervePoint_injective hSource).symm
    have : IsIso f := (isIso_iff_nerveEdge_invStruct _).mpr hInv
    obtain ⟨t, g, hg⟩ := hlift x y (asIso f)
    exact ⟨nerveEdge g.hom, nerveEdge_source _,
      (isHomLift_iff_nerveEdge_comp _ _ _).mp hg,
      (isIso_iff_nerveEdge_invStruct _).mp inferInstance⟩

end LeanFormalizations.Quasicategories
