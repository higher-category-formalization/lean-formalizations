module

public import LeanFormalizations.Quasicategories.StraighteningInitialPushout
public import LeanFormalizations.Quasicategories.RightMappingCoherentWeightIso
public import LeanFormalizations.Quasicategories.SimplicialEnrichedCollageProduct

/-!
# Straightening a point gives a realized Hom

In the [proof of HTT 2.2.4.1](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec2-equivalence.tex#L844-L853)
the bottom map h comes from collapsing the interval attached at y.
In each degree the joining endpoint is initial, so the pushout Hom
calculation applies. We identify the two marks and obtain an isomorphism
of simplicial sets with the prescribed forward map. This reduces inversion
of the second comparison factor to inversion of g, the map induced by
the identity of y in the slice.
-/

@[expose] public section

open CategoryTheory Limits EnrichedCategory Opposite AugmentedSimplexCategory
open scoped Simplicial MonoidalCategory

universe u v w

namespace LeanFormalizations.Quasicategories.Straightening
open RightMappingComparison CoherentWeight SimplicialThickening

noncomputable section
attribute [local instance] enrichedFunctorCategory

/-- The source of the thickened interval is initial in every degree. -/
def intervalInitial (d : ℕ) :
    Limits.IsInitial (C := (degree d).obj (ordinals.{u}.obj ⦋1⦌)) ⟨⟨0⟩⟩ := by
  refine Limits.IsInitial.ofUniqueHom
    (fun i ↦ (pathVertex (J := ULift.{u} (Fin 2)) (i := ⟨⟨0⟩⟩) (j := i)
      (show (0 : Fin 2) ≤ i.as.down from Fin.zero_le _)).app (op ⦋d⦌) PUnit.unit) ?_
  intro i f
  let H : SSet.{u} := (⟨⟨0⟩⟩ : SimplicialThickening (ULift.{u} (Fin 2))) ⟶[SSet] i
  exact (SSet.yonedaEquiv (X := H) (n := ⦋d⦌)).symm.injective
    (SimplicialEnrichedCollage.interval_hom_ext _ _)

/-- Under the standard-simplex identification, the left endpoint realizes
to an initial object of the interval in every degree. -/
def pointJoinInitial (R : SSet.{u} ⥤ SCat.{u}) (e : SSet.stdSimplex ⋙ R ≅ ordinals)
    (d : ℕ) (a : (R ⋙ degree d).obj Δ[0]) :
    Limits.IsInitial (((R ⋙ degree d).map (simplicialJoinInl Δ[0] Δ[0])).toFunctor.obj a) := by
  let F := R ⋙ degree d
  let j := simplicialJoinStdIso.{u} 0 0
  let t := F.mapIso j ≪≫ (degree d).mapIso (e.app ⦋1⦌)
  let l : ⦋0⦌ ⟶ ⦋1⦌ := AugmentedSimplexCategory.inl' ⦋0⦌ ⦋0⦌
  have h : F.map (simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0]) ≫ t.hom =
      (degree d).map (e.hom.app ⦋0⦌) ≫ (ordinals ⋙ degree d).map l := by
    change _ ≫ F.map j.hom ≫ (degree d).map (e.hom.app ⦋1⦌) = _
    rw [← Category.assoc, ← Functor.map_comp, simplicialJoinStdIso_inl]
    change (degree d).map (R.map (SSet.stdSimplex.map l)) ≫ _ = _
    simp only [Functor.comp_map, ← Functor.map_comp]
    exact congrArg ((degree d).map) (e.hom.naturality l)
  have hzero : t.hom.toFunctor.obj
      ((F.map (simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0])).toFunctor.obj a) = ⟨⟨0⟩⟩ := by
    have h' := congrArg (fun k ↦ k.toFunctor.obj a) h
    refine h'.trans ?_
    let i := ((degree d).map (e.hom.app ⦋0⦌)).toFunctor.obj a
    have hi : i = ⟨⟨0⟩⟩ := by
      cases i with
      | mk i =>
        congr
        exact Subsingleton.elim (α := ULift.{u} (Fin 1)) _ _
    change ((ordinals ⋙ degree d).map l).toFunctor.obj i = _
    rw [hi]
    rfl
  let E := Cat.equivOfIso t
  apply Limits.IsInitial.isInitialOfObj E.functor
  exact hzero ▸ intervalInitial d

variable (R : SSet.{u} ⥤ SCat.{u}) (e : SSet.stdSimplex ⋙ R ≅ ordinals) (d : ℕ)

include e in
/-- In each degree the realization of a point has at most one object. -/
theorem point_obj_subsingleton : Subsingleton ((R ⋙ degree d).obj Δ[0]) := by
  let J := (degree d).mapIso (e.app ⦋0⦌)
  have h (a b : (degree d).obj (ordinals.{u}.obj ⦋0⦌)) : a = b := by
    cases a
    cases b
    congr 1
    exact Subsingleton.elim (α := ULift.{u} (Fin 1)) _ _
  refine ⟨fun a b ↦ ?_⟩
  have re (a : (R ⋙ degree d).obj Δ[0]) : J.inv.toFunctor.obj (J.hom.toFunctor.obj a) = a :=
    congrArg (fun k ↦ k.toFunctor.obj a) J.hom_inv_id
  exact (re a).symm.trans ((congrArg J.inv.toFunctor.obj (h _ _)).trans (re b))

include e in
/-- Every endomorphism at the realized point is an identity. -/
theorem point_endo_subsingleton (z : (R ⋙ degree d).obj Δ[0]) : Subsingleton (z ⟶ z) := by
  let J := (degree d).mapIso (e.app ⦋0⦌)
  let E := Cat.equivOfIso J
  refine ⟨fun a b ↦ E.functor.map_injective ?_⟩
  let i : SimplicialThickening (ULift.{u} (Fin 1)) := E.functor.obj z
  let H : SSet.{u} := i ⟶[SSet] i
  exact (SSet.yonedaEquiv (X := H) (n := ⦋d⦌)).symm.injective
    (SimplicialThickening.hom_ext_of_subsingleton _ _)

include e in
/-- The point-cone collapse acts bijectively from the base to the attached
interval in any degree preserving this pushout. -/
theorem pointConeCollapse_degree_bijective {S : SSet.{u}} (y : S _⦋0⦌)
    [PreservesColimit (span (simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0])
      (pointMap y)) (R ⋙ degree d)] (p : (R ⋙ degree d).obj Δ[0])
    (x : (R ⋙ degree d).obj S) (t : (R ⋙ degree d).obj (simplicialJoin Δ[0] Δ[0])) :
    Function.Bijective (((R ⋙ degree d).map (pointConeCollapse y)).toFunctor.map
      (X := ((R ⋙ degree d).map (base (pointMap y))).toFunctor.obj x)
      (Y := ((R ⋙ degree d).map (cone (pointMap y))).toFunctor.obj t)) := by
  let := point_obj_subsingleton R e d
  let := point_endo_subsingleton R e d
  exact pointConeCollapse_bijective (R ⋙ degree d) y p (pointJoinInitial R e d p) x t

variable {S : SSet.{u}} (vtx : R ⋙ objects ≅ vertices) (x y : S _⦋0⦌)
  (h : ∀ d : ℕ, PreservesColimit (span (simplicialJoinInl (Δ[0] : SSet.{u}) Δ[0])
    (pointMap y)) (R ⋙ degree d))

include e h in
/-- On the marked Hom from the image of x to the apex, the map h is
bijective on simplices of every degree. -/
theorem pointToRealizedHom_bijective :
    Function.Bijective ((pointToRealizedHom R vtx x y).app (op ⦋d⦌)) := by
  let p := vertex R vtx (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))
  let t := SSet.yonedaEquiv (simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0])
  have hx : ((R ⋙ degree d).map (base (pointMap y))).toFunctor.obj (vertex R vtx x) =
      vertex R vtx (atBase (pointMap y) x) := vertex_map R vtx _ x
  have ht : ((R ⋙ degree d).map (cone (pointMap y))).toFunctor.obj (vertex R vtx t) =
      vertex R vtx (apex (pointMap y)) := by
    rw [apex, SSet.yonedaEquiv_comp]
    exact vertex_map R vtx _ t
  let := h d
  have bij := pointConeCollapse_degree_bijective R e d y p (vertex R vtx x) (vertex R vtx t)
  rw [hx, ht] at bij
  unfold pointToRealizedHom realizedHomMap homMap
  rw [NatTrans.comp_app]
  have transport {A B C : Type u} (f : A ⟶ B) (g : B ⟶ C) [IsIso g]
      (hf : Function.Bijective f) : Function.Bijective (f ≫ g) :=
    (ConcreteCategory.bijective_of_isIso g).comp hf
  exact transport _ _ bij

include e h in
/-- The bottom arrow in the straightening triangle is an isomorphism. -/
theorem isIso_pointToRealizedHom : IsIso (pointToRealizedHom R vtx x y) := by
  let appIso (a : SimplexCategoryᵒᵖ) :
      IsIso ((pointToRealizedHom R vtx x y).app a) :=
    (CategoryTheory.isIso_iff_bijective _).2 (pointToRealizedHom_bijective R e a.unop.len vtx x y h)
  exact NatIso.isIso_of_isIso_app _

/-- Straightening the point at y and evaluating at x gives the realized Hom
from x to y. The forward arrow is induced by the point-cone collapse. -/
def pointToRealizedHomIso :
    realizedHom R vtx (atBase (pointMap y) x) (apex (pointMap y)) ≅ realizedHom R vtx x y :=
  let := isIso_pointToRealizedHom R e vtx x y h
  asIso (pointToRealizedHom R vtx x y)

@[simp]
theorem pointToRealizedHomIso_hom :
    (pointToRealizedHomIso R e vtx x y h).hom = pointToRealizedHom R vtx x y := rfl

variable {D : Type w} [Category.{v} D] (L : SSet.{u} ⥤ D)

include e h in
/-- A functor inverts the second comparison factor precisely when it
inverts the map induced by the identity point of the slice. -/
theorem isIso_map_fromStraightening_iff :
    IsIso (L.map (fromStraightening R vtx x y)) ↔
      IsIso (L.map (pointToSliceStraightening R vtx x y)) := by
  let := isIso_pointToRealizedHom R e vtx x y h
  have comp : IsIso (L.map (pointToSliceStraightening R vtx x y) ≫
      L.map (fromStraightening R vtx x y)) := by
    rw [← L.map_comp, straighteningTriangle]
    infer_instance
  exact ⟨fun _ ↦ (isIso_comp_right_iff _ _).mp comp,
    fun _ ↦ (isIso_comp_left_iff _ _).mp comp⟩

include e h in
/-- Once the first factor is inverted, inversion of the right mapping
comparison reduces to the identity-point inclusion on straightening values. -/
theorem isIso_map_rightMappingComparison_iff
    (hf : IsIso (L.map (fiberToStraightening R vtx (sliceProjection y) x))) :
    IsIso (L.map (rightMappingComparison R vtx x y)) ↔
      IsIso (L.map (pointToSliceStraightening R vtx x y)) := by
  erw [← rightMappingComparison_factor, L.map_comp]
  exact (isIso_comp_left_iff (L.map (fiberToStraightening R vtx (sliceProjection y) x))
    (L.map (fromStraightening R vtx x y))).trans (isIso_map_fromStraightening_iff R e vtx x y h L)

end
end LeanFormalizations.Quasicategories.Straightening
