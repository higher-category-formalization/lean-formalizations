module

public import LeanFormalizations.Quasicategories.CisinskiFreeInverse
public import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso
public import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction

import Mathlib.CategoryTheory.Category.ULift

/-!
# Fundamental category of Cisinski's interval

The free interval maps to the coherent interval by sending its two inverse
triangles to the two coherent inverse triangles. Mapping into an ordinary
nerve forces both reverse edges to be the same ordinary inverse.
-/

public section

open CategoryTheory Opposite SSet
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories.CisinskiFreeInverse

private noncomputable abbrev leftWitness : (Δ[2] : SSet.{u}) ⟶ interval.{u} := leftTriangle (𝟙 _)
private noncomputable abbrev rightWitness : (Δ[2] : SSet.{u}) ⟶ interval.{u} := rightTriangle (𝟙 _)
private abbrev forward : (Δ[1] : SSet.{u}) ⟶ coherentIso.{u} :=
  SSet.yonedaEquiv.symm coherentIso.hom.edge
private abbrev leftCoherent : (Δ[2] : SSet.{u}) ⟶ coherentIso.{u} :=
  SSet.yonedaEquiv.symm coherentIso.homInvId.simplex
private abbrev rightCoherent : (Δ[2] : SSet.{u}) ⟶ coherentIso.{u} :=
  SSet.yonedaEquiv.symm coherentIso.invHomId.simplex

private theorem exists_comparison : ∃ k : interval.{u} ⟶ coherentIso.{u},
    intervalEdge ≫ k = forward ∧ leftWitness ≫ k = leftCoherent ∧
      rightWitness ≫ k = rightCoherent := by
  apply ExistsUnique.exists
  apply existsUnique_extension (𝟙 (Δ[1] : SSet.{u})) forward leftCoherent rightCoherent
  · rw [stdSimplex.δ_comp_yonedaEquiv_symm, coherentIso.homInvId.d₂, Category.id_comp]
  · rw [stdSimplex.δ_comp_yonedaEquiv_symm, coherentIso.homInvId.d₁, Category.id_comp,
      stdSimplex.δ_comp_yonedaEquiv_symm, coherentIso.hom.src_eq,
      stdSimplex.σ_comp_yonedaEquiv_symm]
    rfl
  · rw [stdSimplex.δ_comp_yonedaEquiv_symm, coherentIso.invHomId.d₀, Category.id_comp]
  · rw [stdSimplex.δ_comp_yonedaEquiv_symm, coherentIso.invHomId.d₁, Category.id_comp,
      stdSimplex.δ_comp_yonedaEquiv_symm, coherentIso.hom.tgt_eq,
      stdSimplex.σ_comp_yonedaEquiv_symm]
    rfl

/-- The specified comparison from the freely inverted standard edge to
the walking coherent isomorphism. -/
noncomputable def toCoherent : interval.{u} ⟶ coherentIso.{u} :=
  Classical.choose exists_comparison

/-- The comparison takes the original edge and the two named triangles
to their coherent counterparts. -/
theorem toCoherent_cells :
    intervalEdge ≫ toCoherent.{u} = SSet.yonedaEquiv.symm coherentIso.hom.edge ∧
      leftTriangle (𝟙 _) ≫ toCoherent.{u} = SSet.yonedaEquiv.symm coherentIso.homInvId.simplex ∧
      rightTriangle (𝟙 _) ≫ toCoherent.{u} = SSet.yonedaEquiv.symm coherentIso.invHomId.simplex :=
  Classical.choose_spec exists_comparison

variable {C : Type u} [Category.{u} C]

private abbrev edgeMap {x y : C} (f : x ⟶ y) : (Δ[1] : SSet.{u}) ⟶ nerve C :=
  (SSet.yonedaEquiv (X := nerve C) (n := ⦋1⦌)).symm (ComposableArrows.mk₁ f)

private abbrev triangleMap {x y z : C} (f : x ⟶ y) (g : y ⟶ z) :
    (Δ[2] : SSet.{u}) ⟶ nerve C :=
  (SSet.yonedaEquiv (X := nerve C) (n := ⦋2⦌)).symm (ComposableArrows.mk₂ f g)

private theorem arrow_eq {x y x' y' : C} {f : x ⟶ y} {g : x' ⟶ y'}
    (h : edgeMap f = edgeMap g) : Arrow.mk f = Arrow.mk g :=
  ComposableArrows.arrowEquiv.symm.injective (SSet.yonedaEquiv.symm.injective h)

private theorem triangle_face₂ {x y z : C} (f : x ⟶ y) (g : y ⟶ z) :
    stdSimplex.δ (2 : Fin 3) ≫ triangleMap f g = edgeMap f :=
  (stdSimplex.δ_comp_yonedaEquiv_symm (X := nerve C) _ _).trans
    (congrArg SSet.yonedaEquiv.symm (nerve.δ₂_mk₂_eq f g))

private theorem triangle_face₁ {x y z : C} (f : x ⟶ y) (g : y ⟶ z) :
    stdSimplex.δ (1 : Fin 3) ≫ triangleMap f g = edgeMap (f ≫ g) :=
  (stdSimplex.δ_comp_yonedaEquiv_symm (X := nerve C) _ _).trans
    (congrArg SSet.yonedaEquiv.symm (nerve.δ₁_mk₂_eq f g))

private theorem triangle_face₀ {x y z : C} (f : x ⟶ y) (g : y ⟶ z) :
    stdSimplex.δ (0 : Fin 3) ≫ triangleMap f g = edgeMap g :=
  (stdSimplex.δ_comp_yonedaEquiv_symm (X := nerve C) _ _).trans
    (congrArg SSet.yonedaEquiv.symm (nerve.δ₀_mk₂_eq f g))

private theorem edge_source_identity {x y : C} (f : x ⟶ y) :
    stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (1 : Fin 2) ≫ edgeMap f = edgeMap (𝟙 x) := by
  have h := (nerve.edgeMk f).src_eq
  have hd := stdSimplex.δ_comp_yonedaEquiv_symm (X := nerve C)
    (ComposableArrows.mk₁ f) (1 : Fin 2)
  change (nerve C).δ 1 (ComposableArrows.mk₁ f) = nerveEquiv.symm x at h
  rw [h] at hd
  rw [hd]
  exact (stdSimplex.σ_comp_yonedaEquiv_symm (X := nerve C) _ _).trans
    (congrArg SSet.yonedaEquiv.symm (nerve.σ_zero_nerveEquiv_symm x))

private theorem edge_target_identity {x y : C} (f : x ⟶ y) :
    stdSimplex.σ (0 : Fin 1) ≫ stdSimplex.δ (0 : Fin 2) ≫ edgeMap f = edgeMap (𝟙 y) := by
  have h := (nerve.edgeMk f).tgt_eq
  have hd := stdSimplex.δ_comp_yonedaEquiv_symm (X := nerve C)
    (ComposableArrows.mk₁ f) (0 : Fin 2)
  change (nerve C).δ 0 (ComposableArrows.mk₁ f) = nerveEquiv.symm y at h
  rw [h] at hd
  rw [hd]
  exact (stdSimplex.σ_comp_yonedaEquiv_symm (X := nerve C) _ _).trans
    (congrArg SSet.yonedaEquiv.symm (nerve.σ_zero_nerveEquiv_symm y))

private theorem exists_triangleMap (t : (Δ[2] : SSet.{u}) ⟶ nerve C) :
    ∃ (a b c : C) (f : a ⟶ b) (g : b ⟶ c), t = triangleMap f g := by
  obtain ⟨a, b, c, f, g, h⟩ := ComposableArrows.mk₂_surjective (SSet.yonedaEquiv t)
  exact ⟨a, b, c, f, g, SSet.yonedaEquiv.eq_symm_apply.mpr h⟩

private theorem left_triangle {x y : C} (f : x ⟶ y) (t : (Δ[2] : SSet.{u}) ⟶ nerve C)
    (h₂ : stdSimplex.δ (2 : Fin 3) ≫ t = edgeMap f)
    (h₁ : stdSimplex.δ (1 : Fin 3) ≫ t = edgeMap (𝟙 x)) :
    ∃ g : y ⟶ x, f ≫ g = 𝟙 x ∧ t = triangleMap f g := by
  obtain ⟨a, b, c, e, g, rfl⟩ := exists_triangleMap t
  have he := arrow_eq ((triangle_face₂ e g).symm.trans h₂)
  have ha : a = x := congrArg Arrow.left he
  have hb : b = y := congrArg Arrow.right he
  subst a b
  have hef : e = f := Arrow.mk_injective _ _ he
  subst e
  have hh := arrow_eq ((triangle_face₁ f g).symm.trans h₁)
  have hc : c = x := congrArg Arrow.right hh
  subst c
  exact ⟨g, Arrow.mk_injective _ _ hh, rfl⟩

private theorem right_triangle {x y : C} (f : x ⟶ y) (t : (Δ[2] : SSet.{u}) ⟶ nerve C)
    (h₀ : stdSimplex.δ (0 : Fin 3) ≫ t = edgeMap f)
    (h₁ : stdSimplex.δ (1 : Fin 3) ≫ t = edgeMap (𝟙 y)) :
    ∃ g : y ⟶ x, g ≫ f = 𝟙 y ∧ t = triangleMap g f := by
  obtain ⟨a, b, c, g, e, rfl⟩ := exists_triangleMap t
  have he := arrow_eq ((triangle_face₀ g e).symm.trans h₀)
  have hb : b = x := congrArg Arrow.left he
  have hc : c = y := congrArg Arrow.right he
  subst b c
  have hef : e = f := Arrow.mk_injective _ _ he
  subst e
  have hh := arrow_eq ((triangle_face₁ g f).symm.trans h₁)
  have ha : a = y := congrArg Arrow.left hh
  subst a
  exact ⟨g, Arrow.mk_injective _ _ hh, rfl⟩

private theorem yonedaEquiv_edgeMap {x y : C} (f : x ⟶ y) :
    SSet.yonedaEquiv (edgeMap f) = ComposableArrows.mk₁ f :=
  (SSet.yonedaEquiv (X := nerve C) (n := ⦋1⦌)).apply_symm_apply _

private theorem yonedaEquiv_triangleMap {x y z : C} (f : x ⟶ y) (g : y ⟶ z) :
    SSet.yonedaEquiv (triangleMap f g) = ComposableArrows.mk₂ f g :=
  (SSet.yonedaEquiv (X := nerve C) (n := ⦋2⦌)).apply_symm_apply _

private theorem nerveMap_edgeMap {D : Type u} [Category.{u} D] (F : C ⥤ D)
    {x y : C} (f : x ⟶ y) : edgeMap f ≫ nerveMap F = edgeMap (F.map f) := by
  apply SSet.yonedaEquiv.injective
  rw [yonedaEquiv_comp, yonedaEquiv_edgeMap, yonedaEquiv_edgeMap]
  exact nerveMap_app_mk₁ F f

private theorem nerveMap_triangleMap {D : Type u} [Category.{u} D] (F : C ⥤ D)
    {x y z : C} (f : x ⟶ y) (g : y ⟶ z) :
    triangleMap f g ≫ nerveMap F = triangleMap (F.map f) (F.map g) := by
  apply SSet.yonedaEquiv.injective
  rw [yonedaEquiv_comp, yonedaEquiv_triangleMap, yonedaEquiv_triangleMap]
  change (F.mapComposableArrows 2).obj (ComposableArrows.mk₂ f g) =
    ComposableArrows.mk₂ (F.map f) (F.map g)
  refine ComposableArrows.ext₂ ?_ ?_ ?_ ?_ ?_
  all_goals first | rfl | simp

private abbrev LiftedWalkingIso := ULiftHom.{u} WalkingIso.{u}

private def liftNerve : coherentIso.{u} ⟶ nerve LiftedWalkingIso.{u} where
  app _ := ↾fun σ => σ ⋙ ULiftHom.up

private def downNerve : nerve LiftedWalkingIso.{u} ⟶ coherentIso.{u} where
  app _ := ↾fun σ => σ ⋙ ULiftHom.down

private theorem lift_down : liftNerve.{u} ≫ downNerve.{u} = 𝟙 _ := by
  ext1 n
  apply ConcreteCategory.hom_ext
  intro σ
  change (σ ⋙ ULiftHom.up.{0, u, u}) ⋙ ULiftHom.down.{0, u, u} = σ
  refine CategoryTheory.Functor.ext (fun _ => rfl) ?_
  intro x y f
  change σ.map f = 𝟙 (σ.obj x) ≫ σ.map f ≫ 𝟙 (σ.obj y)
  simp

private theorem liftNerve_edge {x y : WalkingIso.{u}} (f : x ⟶ y) :
    (SSet.yonedaEquiv (X := coherentIso.{u}) (n := ⦋1⦌)).symm (ComposableArrows.mk₁ f) ≫ liftNerve =
      edgeMap (ULiftHom.up.map f : ULiftHom.objUp x ⟶ ULiftHom.objUp y) := by
  apply SSet.yonedaEquiv.injective
  rw [yonedaEquiv_comp, yonedaEquiv_edgeMap]
  have he := (SSet.yonedaEquiv (X := coherentIso.{u}) (n := ⦋1⦌)).apply_symm_apply
    (ComposableArrows.mk₁ f)
  refine (congrArg (fun a : coherentIso.{u} _⦋1⦌ => liftNerve.app (op ⦋1⦌) a) he).trans ?_
  change ComposableArrows.mk₁ f ⋙ ULiftHom.up =
    ComposableArrows.mk₁ (ULiftHom.up.map f)
  refine ComposableArrows.ext₁ ?_ ?_ ?_
  all_goals rfl

private theorem liftNerve_triangle {x y z : WalkingIso.{u}} (f : x ⟶ y) (g : y ⟶ z) :
    (SSet.yonedaEquiv (X := coherentIso.{u}) (n := ⦋2⦌)).symm (ComposableArrows.mk₂ f g) ≫ liftNerve =
      triangleMap (ULiftHom.up.map f : ULiftHom.objUp x ⟶ ULiftHom.objUp y)
        (ULiftHom.up.map g : ULiftHom.objUp y ⟶ ULiftHom.objUp z) := by
  apply SSet.yonedaEquiv.injective
  rw [yonedaEquiv_comp, yonedaEquiv_triangleMap]
  have he := (SSet.yonedaEquiv (X := coherentIso.{u}) (n := ⦋2⦌)).apply_symm_apply
    (ComposableArrows.mk₂ f g)
  refine (congrArg (fun a : coherentIso.{u} _⦋2⦌ => liftNerve.app (op ⦋2⦌) a) he).trans ?_
  change ComposableArrows.mk₂ f g ⋙ ULiftHom.up =
    ComposableArrows.mk₂ (ULiftHom.up.map f) (ULiftHom.up.map g)
  refine ComposableArrows.ext₂ ?_ ?_ ?_ ?_ ?_
  all_goals rfl

private theorem exists_edgeMap (e : (Δ[1] : SSet.{u}) ⟶ nerve C) :
    ∃ (x y : C) (f : x ⟶ y), e = edgeMap f := by
  obtain ⟨x, y, f, h⟩ := ComposableArrows.mk₁_surjective (SSet.yonedaEquiv e)
  exact ⟨x, y, f, SSet.yonedaEquiv.eq_symm_apply.mpr h⟩

private theorem toNerve_factors (k : interval.{u} ⟶ nerve C) :
    ∃ F : LiftedWalkingIso.{u} ⥤ C, toCoherent ≫ liftNerve ≫ nerveMap F = k := by
  change attachment (𝟙 (Δ[1] : SSet.{u})) ⟶ nerve C at k
  obtain ⟨x, y, f, hf⟩ := exists_edgeMap (inclusion (𝟙 _) ≫ k)
  let l := leftTriangle (𝟙 (Δ[1] : SSet.{u})) ≫ k
  let r := rightTriangle (𝟙 (Δ[1] : SSet.{u})) ≫ k
  have hl₂ : stdSimplex.δ (2 : Fin 3) ≫ l = edgeMap f := by
    dsimp only [l]
    rw [← Category.assoc, (leftTriangle_faces (𝟙 _)).1, Category.id_comp, hf]
  have hl₁ : stdSimplex.δ (1 : Fin 3) ≫ l = edgeMap (𝟙 x) := by
    dsimp only [l]
    rw [← Category.assoc, (leftTriangle_faces (𝟙 _)).2]
    simp only [Category.assoc, Category.id_comp, hf, edge_source_identity]
  have hr₀ : stdSimplex.δ (0 : Fin 3) ≫ r = edgeMap f := by
    dsimp only [r]
    rw [← Category.assoc, (rightTriangle_faces (𝟙 _)).1, Category.id_comp, hf]
  have hr₁ : stdSimplex.δ (1 : Fin 3) ≫ r = edgeMap (𝟙 y) := by
    dsimp only [r]
    rw [← Category.assoc, (rightTriangle_faces (𝟙 _)).2]
    simp only [Category.assoc, Category.id_comp, hf, edge_target_identity]
  obtain ⟨g, hg, hl⟩ := left_triangle f l hl₂ hl₁
  obtain ⟨h, hh, hr⟩ := right_triangle f r hr₀ hr₁
  have hgh : h = g := by
    calc
      h = h ≫ (f ≫ g) := by rw [hg, Category.comp_id]
      _ = g := by rw [← Category.assoc, hh, Category.id_comp]
  subst h
  let e : x ≅ y := ⟨f, g, hg, hh⟩
  let F : LiftedWalkingIso.{u} ⥤ C := ULiftHom.down ⋙ WalkingIso.fromIso e
  have hF₀ : inclusion (𝟙 _) ≫ (toCoherent ≫ liftNerve ≫ nerveMap F) = edgeMap f := by
    change intervalEdge ≫ (toCoherent ≫ liftNerve ≫ nerveMap F) = edgeMap f
    rw [← Category.assoc, toCoherent_cells.1]
    change SSet.yonedaEquiv.symm (ComposableArrows.mk₁ WalkingIso.iso.hom) ≫
      liftNerve ≫ nerveMap F = _
    rw [← Category.assoc, liftNerve_edge, nerveMap_edgeMap]
    rfl
  have hFL : leftTriangle (𝟙 _) ≫ (toCoherent ≫ liftNerve ≫ nerveMap F) = l := by
    calc
      _ = (leftWitness ≫ toCoherent) ≫ liftNerve ≫ nerveMap F := (Category.assoc _ _ _).symm
      _ = leftCoherent ≫ liftNerve ≫ nerveMap F :=
        congrArg (· ≫ liftNerve ≫ nerveMap F) toCoherent_cells.2.1
      _ = l := by
        have hLift := liftNerve_triangle WalkingIso.iso.hom WalkingIso.iso.inv
        change leftCoherent ≫ liftNerve = _ at hLift
        rw [← Category.assoc, hLift, nerveMap_triangleMap, hl]
        rfl
  have hFR : rightTriangle (𝟙 _) ≫ (toCoherent ≫ liftNerve ≫ nerveMap F) = r := by
    calc
      _ = (rightWitness ≫ toCoherent) ≫ liftNerve ≫ nerveMap F := (Category.assoc _ _ _).symm
      _ = rightCoherent ≫ liftNerve ≫ nerveMap F :=
        congrArg (· ≫ liftNerve ≫ nerveMap F) toCoherent_cells.2.2
      _ = r := by
        have hLift := liftNerve_triangle WalkingIso.iso.inv WalkingIso.iso.hom
        change rightCoherent ≫ liftNerve = _ at hLift
        rw [← Category.assoc, hLift, nerveMap_triangleMap, hr]
        rfl
  have hUnique := existsUnique_extension (𝟙 (Δ[1] : SSet.{u})) (edgeMap f) l r
    (by simpa only [Category.id_comp] using hl₂)
    (by rw [Category.id_comp, edge_source_identity]; exact hl₁)
    (by simpa only [Category.id_comp] using hr₀)
    (by rw [Category.id_comp, edge_target_identity]; exact hr₁)
  exact ⟨F, hUnique.unique ⟨hF₀, hFL, hFR⟩ ⟨hf, rfl, rfl⟩⟩

private theorem isoData_injective :
    Function.Injective (fun p : Σ (x : C) (y : C), x ≅ y => Arrow.mk p.2.2.hom) := by
  rintro ⟨a, b, f⟩ ⟨c, d, g⟩ h
  have hc : a = c := congrArg Arrow.left h
  have hd : b = d := congrArg Arrow.right h
  subst c d
  obtain rfl : f = g := Iso.ext (Arrow.mk_injective _ _ h)
  rfl

private theorem liftedWalkingIsoFunctors_ext {F G : LiftedWalkingIso.{u} ⥤ C}
    (h : forward ≫ liftNerve ≫ nerveMap F = forward ≫ liftNerve ≫ nerveMap G) : F = G := by
  have hu : forward ≫ liftNerve =
      edgeMap (ULiftHom.up.map WalkingIso.iso.hom : ULiftHom.objUp WalkingIso.zero ⟶
        ULiftHom.objUp WalkingIso.one) :=
    liftNerve_edge WalkingIso.iso.hom
  rw [← Category.assoc, ← Category.assoc, hu, nerveMap_edgeMap, nerveMap_edgeMap] at h
  have hArrow := arrow_eq h
  have he : ULiftHom.up ⋙ F = (ULiftHom.up : WalkingIso.{u} ⥤ LiftedWalkingIso.{u}) ⋙ G :=
    WalkingIso.equiv.injective (isoData_injective hArrow)
  refine CategoryTheory.Functor.ext (fun x => Functor.congr_obj he x.objDown) ?_
  intro x y f
  exact Functor.congr_hom he f.down

private theorem bijective_precompose_toNerve (T : Cat.{u, u}) :
    Function.Bijective (fun g : coherentIso.{u} ⟶ nerveFunctor.obj T => toCoherent ≫ g) := by
  constructor
  · intro g h he
    let O : Cat.{u, u} := Cat.of LiftedWalkingIso.{u}
    let F : O ⟶ T := nerveFunctor.fullyfaithful.preimage (downNerve ≫ g)
    let G : O ⟶ T := nerveFunctor.fullyfaithful.preimage (downNerve ≫ h)
    have hF : nerveMap F.toFunctor = downNerve ≫ g := nerveFunctor.fullyfaithful.map_preimage _
    have hG : nerveMap G.toFunctor = downNerve ≫ h := nerveFunctor.fullyfaithful.map_preimage _
    have hFg : liftNerve ≫ nerveMap F.toFunctor = g := by
      exact (congrArg (liftNerve ≫ ·) hF).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ g) lift_down).trans (Category.id_comp g)))
    have hGh : liftNerve ≫ nerveMap G.toFunctor = h := by
      exact (congrArg (liftNerve ≫ ·) hG).trans
        ((Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ h) lift_down).trans (Category.id_comp h)))
    have hEdge := congrArg (intervalEdge ≫ ·) he
    rw [← Category.assoc, ← Category.assoc, toCoherent_cells.1, ← hFg, ← hGh] at hEdge
    have hFG := liftedWalkingIsoFunctors_ext hEdge
    rw [hFG] at hFg
    exact hFg.symm.trans hGh
  · intro k
    obtain ⟨F, hF⟩ := toNerve_factors k
    exact ⟨liftNerve ≫ nerveMap F, hF⟩

/-- The actual comparison induces an isomorphism of fundamental categories. -/
theorem isIso_hoFunctor_map_toCoherent : IsIso (hoFunctor.map toCoherent.{u}) := by
  apply CategoryTheory.isIso_of_coyoneda_map_bijective
  intro T
  let eC := nerveAdjunction.homEquiv coherentIso.{u} T
  let eF := nerveAdjunction.homEquiv interval.{u} T
  have hb := bijective_precompose_toNerve T
  have nat (f : hoFunctor.obj coherentIso.{u} ⟶ T) :
      eF (hoFunctor.map toCoherent ≫ f) = toCoherent ≫ eC f :=
    nerveAdjunction.homEquiv_naturality_left _ _
  constructor
  · intro f g h
    apply eC.injective
    apply hb.injective
    change toCoherent ≫ eC f = toCoherent ≫ eC g
    rw [← nat, ← nat]
    exact congrArg eF h
  · intro f
    obtain ⟨g, hg⟩ := hb.surjective (eF f)
    refine ⟨eC.symm g, eF.injective ?_⟩
    change eF (hoFunctor.map toCoherent ≫ eC.symm g) = eF f
    rw [nat, eC.apply_symm_apply]
    exact hg

end LeanFormalizations.Quasicategories.CisinskiFreeInverse
