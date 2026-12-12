module

public import LeanFormalizations.Quasicategories.EnrichedOver
public import LeanFormalizations.Quasicategories.JoinExtensionsAdjunction
public import LeanFormalizations.Quasicategories.SimplicialNerve.EnrichedOrdinary
public import LeanFormalizations.Quasicategories.SimplicialNerveJoin

/-!
# The strict slice and the simplicial overcategory

The projection from the strict enriched slice extends to a cone with the
structure arrows as legs. Taking the simplicial nerve and applying the
universal property of HTT Proposition 1.2.9.2 gives the comparison from
the nerve of the strict slice to the overcategory of the nerve.

No local fibrancy is needed to construct this map. The equivalence in
Lemma 6.1.3.13, cited by Remark 1.2.9.1, concerns its restriction to
bifibrant objects in the induced model category slice.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory Opposite
open CartesianMonoidalCategory (fst snd toUnit)
open scoped Simplicial CategoryTheory.Prod

universe w v u h t

namespace LeanFormalizations.Quasicategories.EnrichedOver

noncomputable section

section Cone

variable (V : Type w) [Category.{v} V] [CartesianMonoidalCategory V]
  (D : Type t) [EnrichedCategory V D] {C : Type u} [Category.{h} C]
  [EnrichedOrdinaryCategory V C]

/-- The enriched functor at the cone vertex, constant on every hom at the identity. -/
def constant (X : C) : EnrichedFunctor V D C where
  obj _ := X
  map _ _ := toUnit _ ≫ eHomEquiv V (𝟙 X)
  map_id _ := by simp
  map_comp _ _ _ := by
    rw [toUnit_eHomEquiv_tensorHom_comp_eComp, Category.id_comp,
      CartesianMonoidalCategory.comp_toUnit_assoc]

/-- Postcomposition takes a constant functor to the constant functor at the image. -/
theorem constant_comp {B : Type*} [Category B] [EnrichedOrdinaryCategory V B]
    (X : C) (G : EnrichedFunctor V C B) :
    (constant V D X).comp V G = constant V D (G.obj X) := by
  refine EnrichedFunctor.ext V (fun _ => rfl) ?_
  intro x y
  change ((toUnit _ ≫ eHomEquiv V (𝟙 X)) ≫ G.map X X) ≫ 𝟙 _ =
    toUnit _ ≫ eHomEquiv V (𝟙 (G.obj X))
  rw [Category.comp_id, Category.assoc, eHomEquiv_id, EnrichedFunctor.map_id, eHomEquiv_id]

namespace Fibers

variable {V} [HasInitial V] [HasStrictInitialObjects V] {X : C} (F : Fibers V X)

/-- The mixed forward map is the structure arrow of the left object. -/
def coneMap :
    letI := F.enrichment
    (x y : EnrichedJoin (Over X) D) → (x ⟶[V] y) ⟶
      EnrichedJoin.descObj V F.forget (constant V D X) x ⟶[V]
        EnrichedJoin.descObj V F.forget (constant V D X) y :=
  letI := F.enrichment
  fun
  | .left a, .left b => F.ι a b
  | .left a, .right _ => eHomEquiv V a.hom
  | .right _, .left _ => initial.to _
  | .right x, .right y => (constant V D X).map x y

/-- Extend the projection to a cone over any right block, with no terminality
assumption on the homs from the domains of the structure maps to `X`. -/
def cone :
    letI := F.enrichment
    EnrichedFunctor V (EnrichedJoin (Over X) D) C :=
  letI := F.enrichment
  { obj := EnrichedJoin.descObj V F.forget (constant V D X)
    map := F.coneMap D
    map_id := by
      rintro (a | x)
      · exact F.forget.map_id a
      · exact (constant V D X).map_id x
    map_comp := by
      rintro (a | x) (b | y) (c | z)
      · exact F.forget.map_comp a b c
      · change toUnit _ ≫ eHomEquiv V a.hom =
          (F.ι a b ⊗ₘ eHomEquiv V b.hom) ≫ eComp V a.left b.left X
        simpa using (F.triangle_tensor a b (𝟙_ V)).symm
      · exact (IsInitial.ofStrict (snd _ _) initialIsInitial).hom_ext _ _
      · change toUnit _ ≫ eHomEquiv V a.hom =
          (eHomEquiv V a.hom ⊗ₘ (toUnit (y ⟶[V] z) ≫ eHomEquiv V (𝟙 X))) ≫
            eComp V a.left X X
        simpa using (toUnit_eHomEquiv_tensorHom_comp_eComp (V := V) (X := 𝟙_ V)
          (Y := (y ⟶[V] z)) a.hom (𝟙 X)).symm
      · exact (IsInitial.ofStrict (fst _ _) initialIsInitial).hom_ext _ _
      · exact (IsInitial.ofStrict (fst _ _) initialIsInitial).hom_ext _ _
      · exact (IsInitial.ofStrict (snd _ _) initialIsInitial).hom_ext _ _
      · exact (constant V D X).map_comp x y z }

/-- The cone restricts to the enriched forgetful functor on the left. -/
theorem inclLeft_comp_cone :
    letI := F.enrichment
    (EnrichedJoin.inclLeft V (Over X) D).comp V (F.cone D) = F.forget := by
  let _ := F.enrichment
  refine EnrichedFunctor.ext V (fun _ => rfl) ?_
  intro a b
  change (𝟙 _ ≫ F.ι a b) ≫ 𝟙 _ = F.ι a b
  rw [Category.id_comp, Category.comp_id]

/-- The cone restricts to the constant vertex on the right. -/
theorem inclRight_comp_cone :
    letI := F.enrichment
    (EnrichedJoin.inclRight V (Over X) D).comp V (F.cone D) = constant V D X := by
  let _ := F.enrichment
  refine EnrichedFunctor.ext V (fun _ => rfl) ?_
  intro x y
  change (𝟙 _ ≫ (constant V D X).map x y) ≫ 𝟙 _ = (constant V D X).map x y
  rw [Category.id_comp, Category.comp_id]

/-- Each mixed forward hom maps to the prescribed leg. -/
theorem cone_map_mixed (a : Over X) (y : D) :
    letI := F.enrichment
    (F.cone D).map (.left a) (.right y) = eHomEquiv V a.hom :=
  rfl

end Fibers

end Cone

section Nerve

open SSet

/-- Transpose a cone along the join adjunction, with its right face specified
as an equality of simplicial maps. -/
def coneTranspose {A B K : SSet.{t}} (p : K ⟶ B) (g : simplicialJoin A K ⟶ B)
    (h : simplicialJoinInr A K ≫ g = p) : A ⟶ leftJoinExtensions p :=
  (simplicialJoinUnderRightAdjunction K).homEquiv A (Under.mk p) (Under.homMk g h)

/-- On each simplex, transposition restricts the cone along the representing map. -/
theorem coneTranspose_app {A B K : SSet.{t}} (p : K ⟶ B) (g : simplicialJoin A K ⟶ B)
    (h : simplicialJoinInr A K ≫ g = p) (d : SimplexCategoryᵒᵖ) (x : A.obj d) :
    (((coneTranspose p g h).app d) x).right =
      simplicialJoinBifunctor.map (SSet.yonedaEquiv.symm x ×ₘ 𝟙 K) ≫ g :=
  simplicialJoinUnderRight_homEquiv_app_right (U := A) (p := Under.mk p) (Under.homMk g h) d x

/-- Projecting the transpose recovers the left face. -/
theorem coneTranspose_projection {A B K : SSet.{t}} (p : K ⟶ B) (g : simplicialJoin A K ⟶ B)
    (h : simplicialJoinInr A K ≫ g = p) :
    coneTranspose p g h ≫ leftJoinExtensionsProjection p = simplicialJoinInl A K ≫ g :=
  simplicialJoinUnderRight_homEquiv_projection (U := A) (p := Under.mk p) (Under.homMk g h)

variable {C : Type (max u v)} [Category.{v} C] [SimplicialCategory C]

/-- The vertex of the simplicial nerve represented by the object `X`. -/
def nervePoint (X : C) : Δ[0] ⟶ SimplicialNerve C :=
  SSet.yonedaEquiv.symm (constant SSet.{v} (SimplicialThickening (ULift.{v} (Fin 1))) X)

/-- The enriched simplex classifying the vertex is constant at `X`. -/
theorem yonedaEquiv_nervePoint (X : C) :
    SSet.yonedaEquiv (nervePoint X) =
      constant SSet.{v} (SimplicialThickening (ULift.{v} (Fin 1))) X :=
  Equiv.apply_symm_apply _ _

/-- On object vertices the simplicial nerve map is exactly the enriched object map. -/
theorem nervePoint_map {B : Type (max u v)} [Category.{v} B] [SimplicialCategory B]
    (X : C) (G : EnrichedFunctor SSet.{v} C B) :
    nervePoint X ≫ SimplicialNerve.map G = nervePoint (G.obj X) := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, yonedaEquiv_nervePoint, yonedaEquiv_nervePoint]
  exact constant_comp SSet.{v} _ X G

namespace Fibers

variable {X : C} (F : Fibers SSet.{v} X)

/-- The nerve of the cone restricted to the vertex `X` in the right block. -/
def nerveCone :
    letI := F.enrichment
    simplicialJoin (SimplicialNerve (Over X)) Δ[0] ⟶ SimplicialNerve C :=
  letI := F.enrichment
  simplicialJoinBifunctor.map (𝟙 (SimplicialNerve (Over X)) ×ₘ nervePoint X) ≫
    (simplicialNerveJoinIso (Over X) C).inv ≫
      SimplicialNerve.map (C := ForgetEnrichment SSet.{v} (EnrichedJoin (Over X) C)) (F.cone C)

/-- The left face of the cone remembers the underlying objects and maps. -/
theorem nerveCone_inl :
    letI := F.enrichment
    simplicialJoinInl _ _ ≫ F.nerveCone = SimplicialNerve.map F.forget := by
  let _ := F.enrichment
  rw [nerveCone, ← Category.assoc, simplicialJoinInl_naturality, Category.id_comp,
    ← Category.assoc, simplicialNerveJoinIso_inl]
  exact congrArg (fun G : EnrichedFunctor SSet.{v} (Over X) C => SimplicialNerve.map G)
    (F.inclLeft_comp_cone C)

/-- The right face of the cone is the chosen object vertex. -/
theorem nerveCone_inr :
    letI := F.enrichment
    simplicialJoinInr _ _ ≫ F.nerveCone = nervePoint X := by
  let _ := F.enrichment
  rw [nerveCone, ← Category.assoc, simplicialJoinInr_naturality, Category.assoc,
    ← Category.assoc (simplicialJoinInr _ _), simplicialNerveJoinIso_inr]
  change nervePoint X ≫ SimplicialNerve.map
    ((EnrichedJoin.inclRight SSet.{v} (Over X) C).comp SSet (F.cone C)) = _
  rw [F.inclRight_comp_cone C, nervePoint_map]
  rfl

/-- The comparison from the nerve of the strict slice to the overcategory of the nerve. -/
def nerveComparison :
    letI := F.enrichment
    SimplicialNerve (Over X) ⟶ leftJoinExtensions (nervePoint X) :=
  letI := F.enrichment
  coneTranspose (nervePoint X) F.nerveCone F.nerveCone_inr

/-- On a simplex the comparison restricts the actual cone along its representing map. -/
theorem nerveComparison_app_right :
    letI := F.enrichment
    ∀ (d : SimplexCategoryᵒᵖ) (x : (SimplicialNerve (Over X)).obj d),
      ((F.nerveComparison.app d) x).right =
        simplicialJoinBifunctor.map (SSet.yonedaEquiv.symm x ×ₘ 𝟙 Δ[0]) ≫ F.nerveCone := by
  let _ := F.enrichment
  intro d x
  exact coneTranspose_app (nervePoint X) F.nerveCone F.nerveCone_inr d x

/-- The comparison lies over the nerve of the original category. -/
theorem nerveComparison_projection :
    letI := F.enrichment
    F.nerveComparison ≫ leftJoinExtensionsProjection (nervePoint X) =
      SimplicialNerve.map F.forget := by
  let _ := F.enrichment
  rw [nerveComparison, coneTranspose_projection, F.nerveCone_inl]

/-- At an object of the strict slice the comparison projects to its domain vertex. -/
theorem nerveComparison_point_projection (a : Over X) :
    letI := F.enrichment
    (nervePoint a ≫ F.nerveComparison) ≫ leftJoinExtensionsProjection (nervePoint X) =
      nervePoint a.left := by
  let _ := F.enrichment
  rw [Category.assoc, F.nerveComparison_projection]
  exact nervePoint_map a F.forget

end Fibers

/-- The comparison with the canonical pullback homs in simplicial sets. -/
abbrev simplicialNerveComparison (X : C) :=
  (Fibers.ofHasPullbacks SSet.{v} X).nerveComparison

end Nerve

end

end LeanFormalizations.Quasicategories.EnrichedOver
