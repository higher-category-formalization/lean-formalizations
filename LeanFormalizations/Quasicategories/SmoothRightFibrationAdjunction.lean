module

public import LeanFormalizations.Quasicategories.SmoothSectionAdjunction
public import LeanFormalizations.Quasicategories.RightFibrationComponentLocalization
public import Mathlib.CategoryTheory.Localization.Adjunction

/-!
# Smooth dependent products on components of right fibrations

For a smooth map, pullback has a right adjoint on the ordinary localizations of
right fibrations at pointwise equivalences. The underlying slice adjunction is the
one in [HTT 4.1.2.8](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap4sec1-cofinal.tex#L373-L405).
This supplies the right-hand adjunction on this model of components toward Cisinski
4.4.8, without identifying the entire contravariant model structure.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory SSet
open CartesianMonoidalCategory (fst lift)
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories.RightFibrationCategory

open SimplicialComponents

noncomputable section

variable {X S : SSet.{u}} {p : X ⟶ S} {R : Over X ⥤ Over S}

-- Transpose the cylinder after restriction along the counit. The same pullback
-- comparison works at both vertices and requires no fibrancy of the source.
private theorem depProd_homotopicOver (adj : Over.pullback p ⊣ R) {A B : Over X} {f g : A ⟶ B}
    (h : SectionEnrichedSlice.HomotopicOver f g) :
    SectionEnrichedSlice.HomotopicOver (R.map f) (R.map g) := by
  obtain ⟨H, hH⟩ := h
  let T := R.obj A
  let F := Over.pullback p
  let e := SectionAdjunction.pullbackShape p T Δ[1]
  let c : F.obj T ⟶ A := adj.counit.app A
  let cylinder : SectionAdjunction.shape A Δ[1] ⟶ B := Over.homMk H.h hH
  let restrict : SectionAdjunction.shape (F.obj T) Δ[1] ⟶ SectionAdjunction.shape A Δ[1] :=
    Over.homMk (c.left ▷ Δ[1]) (by simp [F, T, SectionAdjunction.shape])
  let lifted := e.inv ≫ restrict ≫ cylinder
  let transposed := (adj.homEquiv (SectionAdjunction.shape T Δ[1]) B) lifted
  have endpoint (v : (Δ[1] : SSet.{u}) _⦋0⦌) (a : A ⟶ B)
      (ha : lift (𝟙 A.left) (const v) ≫ H.h = a.left) :
      lift (𝟙 T.left) (const v) ≫ transposed.left = (R.map a).left := by
    let pin (U : Over S) : U ⟶ SectionAdjunction.shape U Δ[1] :=
      Over.homMk (lift (𝟙 U.left) (const v)) (by simp [SectionAdjunction.shape])
    let pinPullback : F.obj T ⟶ SectionAdjunction.shape (F.obj T) Δ[1] :=
      Over.homMk (lift (𝟙 (F.obj T).left) (const v)) (by simp [SectionAdjunction.shape])
    have square : F.map (pin T) = pinPullback ≫ e.hom := by
      apply Over.OverMorphism.ext
      apply pullback.hom_ext
      · apply CartesianMonoidalCategory.hom_ext <;>
          simp [F, pin, pinPullback, e, SectionAdjunction.pullbackShape, SectionAdjunction.shape]
      · simp [F, pin, pinPullback, e, SectionAdjunction.pullbackShape, SectionAdjunction.shape]
    have restricted : pinPullback ≫ restrict ≫ cylinder = c ≫ a := by
      apply Over.OverMorphism.ext
      change (lift (𝟙 (F.obj T).left) (const v) ≫ c.left ▷ Δ[1]) ≫ H.h = c.left ≫ a.left
      have natural : lift (𝟙 (F.obj T).left) (const v) ≫ c.left ▷ Δ[1] =
          c.left ≫ lift (𝟙 A.left) (const v) := by
        apply CartesianMonoidalCategory.hom_ext <;> simp
      rw [natural, Category.assoc, ha]
    have mapped : F.map (pin T) ≫ lifted = c ≫ a := by
      change F.map (pin T) ≫ e.inv ≫ restrict ≫ cylinder = c ≫ a
      rw [square, Category.assoc, Iso.hom_inv_id_assoc, restricted]
    have transposed_pin : pin T ≫ transposed = R.map a := by
      change pin T ≫ (adj.homEquiv _ B) lifted = R.map a
      rw [← adj.homEquiv_naturality_left, mapped, adj.homEquiv_naturality_right]
      have counit_eq : (adj.homEquiv T A) c = 𝟙 T := by
        apply (adj.homEquiv T A).symm.injective
        rw [Equiv.symm_apply_apply, adj.homEquiv_counit, (Over.pullback p).map_id, Category.id_comp]
      rw [counit_eq, Category.id_comp]
    exact congrArg Over.Hom.left transposed_pin
  exact ⟨{ h := transposed.left
           h₀ := endpoint _ f H.h₀
           h₁ := endpoint _ g H.h₁
           rel := by ext n x; exact x.1.property.elim }, transposed.w⟩

variable (hp : smoothMaps p) (adj : Over.pullback p ⊣ R)

/-- Restrict a slice dependent product along a smooth map to actual right fibrations. -/
def depProdOrdinary : RightFibrationCategory X ⥤ RightFibrationCategory S where
  obj A := ⟨R.obj A.obj, SectionAdjunction.rightFibrations_obj adj A.obj hp A.property⟩
  map f := ⟨R.map f.hom⟩
  map_id A := InducedCategory.hom_ext (R.map_id A.obj)
  map_comp f g := InducedCategory.hom_ext (R.map_comp f.hom g.hom)

/-- The slice unit and counit already give the adjunction on strict triangles. -/
def pullbackOrdinaryAdjunction : pullbackOrdinary p ⊣ depProdOrdinary hp adj :=
  Adjunction.mkOfUnitCounit
    { unit :=
        { app A := ⟨adj.unit.app A.obj⟩
          naturality _ _ f := InducedCategory.hom_ext (adj.unit.naturality f.hom) }
      counit :=
        { app B := ⟨adj.counit.app B.obj⟩
          naturality _ _ f := InducedCategory.hom_ext (adj.counit.naturality f.hom) }
      left_triangle := by
        apply NatTrans.ext
        funext A
        simp only [NatTrans.comp_app, Functor.associator_hom_app, Category.id_comp]
        exact InducedCategory.hom_ext (adj.left_triangle_components A.obj)
      right_triangle := by
        apply NatTrans.ext
        funext B
        simp only [NatTrans.comp_app, Functor.associator_inv_app, Category.id_comp]
        exact InducedCategory.hom_ext (adj.right_triangle_components B.obj) }

private theorem map_depProd_congr {A B : RightFibrationCategory X} {f g : A ⟶ B}
    (h : (projection _).map f = (projection _).map g) :
    (projection _).map ((depProdOrdinary hp adj).map f) =
      (projection _).map ((depProdOrdinary hp adj).map g) :=
  (projection_map_eq_iff _ _).2 (depProd_homotopicOver adj ((projection_map_eq_iff f g).1 h))

/-- Send a component of strict triangles to the class of a dependent product. -/
def depProdMap {A B : RightFibrationCategory X}
    (f : (projection _).obj A ⟶ (projection _).obj B) :
    (projection _).obj ((depProdOrdinary hp adj).obj A) ⟶
      (projection _).obj ((depProdOrdinary hp adj).obj B) :=
  (projection (RightFibrationCategory S)).map
    ((depProdOrdinary hp adj).map ((projection (RightFibrationCategory X)).preimage f))

private theorem depProdMap_comp {A B C : RightFibrationCategory X}
    (f : (projection _).obj A ⟶ (projection _).obj B)
    (g : (projection _).obj B ⟶ (projection _).obj C) :
    depProdMap hp adj (f ≫ g) = depProdMap hp adj f ≫ depProdMap hp adj g := by
  unfold depProdMap
  rw [← (projection (RightFibrationCategory S)).map_comp, ← (depProdOrdinary hp adj).map_comp]
  apply map_depProd_congr
  simp only [CategoryTheory.Functor.map_preimage, CategoryTheory.Functor.map_comp]

/-- The dependent product on the ordinary localizations. On maps choose a representative,
whose image is independent of that choice. -/
def depProdComponents :
    ComponentCategory.{u} (RightFibrationCategory X) ⥤
      ComponentCategory.{u} (RightFibrationCategory S) where
  obj A := of ((depProdOrdinary hp adj).obj A)
  map {A B} f := depProdMap hp adj (A := A) (B := B) f
  map_id A := by
    let P := projection (RightFibrationCategory X)
    let D := depProdOrdinary hp adj
    change (projection _).map (D.map (P.preimage (𝟙 (P.obj A)))) = 𝟙 _
    erw [← (projection (RightFibrationCategory S)).map_id (D.obj A), ← D.map_id A]
    apply map_depProd_congr
    erw [P.map_preimage, P.map_id]
  map_comp {A B C} f g := by
    exact depProdMap_comp hp adj (A := A) (B := B) (C := C) f g

/-- On projected triangles the action is the ordinary dependent product. -/
theorem depProdComponents_map_projection {A B : RightFibrationCategory X} (f : A ⟶ B) :
    (depProdComponents hp adj).map ((projection _).map f) =
      (projection _).map ((depProdOrdinary hp adj).map f) :=
  map_depProd_congr hp adj ((projection (RightFibrationCategory X)).map_preimage _)

/-- Smooth dependent product preserves pointwise equivalences of right fibrations. -/
theorem depProd_map_pointwise {A B : RightFibrationCategory X} (f : A ⟶ B)
    (hf : pointwiseEquivalences X f) :
    pointwiseEquivalences S ((depProdOrdinary hp adj).map f) := by
  have := (pointwiseEquivalences_iff_isIso_projection_map f).1 hf
  rw [pointwiseEquivalences_iff_isIso_projection_map, ← depProdComponents_map_projection]
  exact (depProdComponents hp adj).map_isIso _

/-- Component pullback agrees with ordinary pullback on the projections. -/
def pullbackProjectionIso (p : X ⟶ S) :
    pullbackOrdinary p ⋙ projection _ ≅ projection _ ⋙ componentFunctor (pullbackFunctor p) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (by
    intro A B f
    erw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp]
    exact (pullbackComponents_map_projection f p).symm)

/-- The square relating the restricted dependent product to its descent. -/
def depProdProjectionIso :
    depProdOrdinary hp adj ⋙ projection _ ≅ projection _ ⋙ depProdComponents hp adj :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (by
    intro A B f
    erw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp]
    exact (depProdComponents_map_projection hp adj f).symm)

local instance projectionLocalization (S : SSet.{u}) :
    (projection (RightFibrationCategory S)).IsLocalization (pointwiseEquivalences S) :=
  projection_isLocalization S

local instance pullbackSquare (p : X ⟶ S) :
    CatCommSq (pullbackOrdinary p) (projection _) (projection _)
      (componentFunctor (pullbackFunctor p)) :=
  ⟨pullbackProjectionIso p⟩

local instance depProdSquare :
    CatCommSq (depProdOrdinary hp adj) (projection _) (projection _)
      (depProdComponents hp adj) :=
  ⟨depProdProjectionIso hp adj⟩

/-- Pullback along a smooth map is left adjoint to dependent product on components. -/
def pullbackComponentsAdjunction :
    componentFunctor (pullbackFunctor p) ⊣ depProdComponents hp adj :=
  (pullbackOrdinaryAdjunction hp adj).localization
    (projection _) (pointwiseEquivalences S) (projection _) (pointwiseEquivalences X)
    (componentFunctor (pullbackFunctor p)) (depProdComponents hp adj)

/-- The localized unit is represented by the actual slice unit. -/
theorem pullbackComponentsAdjunction_unit (A : RightFibrationCategory S) :
    (pullbackComponentsAdjunction hp adj).unit.app ((projection _).obj A) =
      (projection (RightFibrationCategory S)).map
        ((pullbackOrdinaryAdjunction hp adj).unit.app A) := by
  have h := Adjunction.Localization.ε_app (pullbackOrdinaryAdjunction hp adj)
    (projection _) (pointwiseEquivalences S) (projection _)
    (componentFunctor (pullbackFunctor p)) (depProdComponents hp adj) A
  refine h.trans ?_
  let P := projection (RightFibrationCategory S)
  let Q := projection (RightFibrationCategory X)
  let F := depProdComponents hp adj
  let i := (pullbackOrdinaryAdjunction hp adj).unit.app A
  change P.map i ≫ 𝟙 _ ≫ F.map (𝟙 (Q.obj ((pullbackOrdinary p).obj A))) = P.map i
  erw [F.map_id, Category.id_comp, Category.comp_id]

/-- The localized counit is represented by the actual slice counit. -/
theorem pullbackComponentsAdjunction_counit (B : RightFibrationCategory X) :
    (pullbackComponentsAdjunction hp adj).counit.app ((projection _).obj B) =
      (projection (RightFibrationCategory X)).map
        ((pullbackOrdinaryAdjunction hp adj).counit.app B) := by
  have h := Adjunction.Localization.η_app (pullbackOrdinaryAdjunction hp adj)
    (projection _) (projection _) (pointwiseEquivalences X)
    (componentFunctor (pullbackFunctor p)) (depProdComponents hp adj) B
  refine h.trans ?_
  let P := projection (RightFibrationCategory S)
  let Q := projection (RightFibrationCategory X)
  let G := componentFunctor (pullbackFunctor p)
  let e := (pullbackOrdinaryAdjunction hp adj).counit.app B
  change G.map (𝟙 (P.obj ((depProdOrdinary hp adj).obj B))) ≫ 𝟙 _ ≫ Q.map e = Q.map e
  erw [G.map_id, Category.id_comp, Category.id_comp]
  rfl

/-- Transposing a projected triangle projects its transpose under the given slice adjunction. -/
theorem pullbackComponentsAdjunction_homEquiv (A : RightFibrationCategory S)
    (B : RightFibrationCategory X) (f : (pullbackOrdinary p).obj A ⟶ B) :
    (pullbackComponentsAdjunction hp adj).homEquiv ((projection _).obj A)
        ((projection _).obj B) ((projection (RightFibrationCategory X)).map f) =
      (projection (RightFibrationCategory S)).map
        (show A ⟶ (depProdOrdinary hp adj).obj B from ⟨adj.homEquiv A.obj B.obj f.hom⟩) := by
  erw [(pullbackComponentsAdjunction hp adj).homEquiv_unit]
  erw [pullbackComponentsAdjunction_unit, depProdComponents_map_projection,
    ← (projection (RightFibrationCategory S)).map_comp]
  apply congrArg (projection (RightFibrationCategory S)).map
  apply InducedCategory.hom_ext
  exact (adj.homEquiv_unit A.obj B.obj f.hom).symm

include hp in
/-- Smoothness alone supplies the right adjoint on components. -/
theorem pullbackComponents_isLeftAdjoint :
    (componentFunctor (pullbackFunctor p)).IsLeftAdjoint := by
  let _ := simplicialSlicePullback_isLeftAdjoint p
  exact (pullbackComponentsAdjunction hp (Adjunction.ofIsLeftAdjoint _)).isLeftAdjoint

end

end LeanFormalizations.Quasicategories.RightFibrationCategory
