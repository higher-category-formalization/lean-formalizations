module

public import LeanFormalizations.Quasicategories.ZeroEdges
public import LeanFormalizations.Quasicategories.FixedSourceArrows
import LeanFormalizations.Quasicategories.LeftMappingSpaceContractions
import LeanFormalizations.Quasicategories.MappingSpaceCylinderOpposite
import LeanFormalizations.Quasicategories.MappingSpacesKan
import LeanFormalizations.Quasicategories.TrivialVertexFiberCriterion
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct
import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction

/-!
# Coherent factorizations through the zero vertex

A triangle with constant middle vertex gives a chosen zero edge in every
member of a simplicial family. The lifting theorem permits both endpoint
families to vary and preserves a previously given family on any simplicial
subobject. See Lurie, *Higher Algebra*, Definition 1.1.1.1 and Remark
1.1.2.8, and *Higher Topos Theory*, Lemma 2.1.3.4 and Proposition 4.2.1.5.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite
open CartesianMonoidalCategory (fst snd lift)
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.Quasicategories

open SSet

noncomputable section

/-- The inclusion at the specified vertex of the triangle parameter. -/
@[expose]
def triangleCylinderVertex (i : Fin 3) (T : SSet.{u}) : T ⟶ (Δ[2] : SSet.{u}) ⊗ T :=
  lift (SSet.const (stdSimplex.obj₀Equiv.symm i)) (𝟙 T)

private theorem triangleCylinderVertex_naturality (i : Fin 3) {T U : SSet.{u}} (f : T ⟶ U) :
    triangleCylinderVertex i T ≫ (Δ[2] : SSet.{u}) ◁ f = f ≫ triangleCylinderVertex i U := by
  apply CartesianMonoidalCategory.hom_ext <;> simp [triangleCylinderVertex]

/-- The actual evaluation at a vertex of the triangle. -/
@[expose]
def triangleVertex (X : SSet.{u}) (i : Fin 3) : (ihom (Δ[2] : SSet.{u})).obj X ⟶ X :=
  triangleCylinderVertex i _ ≫ (ihom.ev (Δ[2] : SSet.{u})).app X

private theorem curry_triangleVertex {T X : SSet.{u}} (i : Fin 3)
    (f : (Δ[2] : SSet.{u}) ⊗ T ⟶ X) :
    curry f ≫ triangleVertex X i = triangleCylinderVertex i T ≫ f := by
  rw [triangleVertex, ← Category.assoc, ← triangleCylinderVertex_naturality, Category.assoc,
    whiskerLeft_curry_ihom_ev_app]

/-- The strict fiber of evaluation at the middle vertex of a triangle. -/
@[expose]
def zeroFactorizationTriangles {X : SSet.{u}} (z : X _⦋0⦌) : SSet.{u} :=
  pullback (triangleVertex X 1) (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X)

private abbrev triangleInclusion {X : SSet.{u}} (z : X _⦋0⦌) :
    zeroFactorizationTriangles z ⟶ (ihom (Δ[2] : SSet.{u})).obj X :=
  pullback.fst (triangleVertex X 1) (SSet.const z : (Δ[0] : SSet.{u}) ⟶ X)

/-- The projections are the actual first and last vertices of the triangle. -/
def zeroFactorizationTrianglesEndpoints {X : SSet.{u}} (z : X _⦋0⦌) :
    zeroFactorizationTriangles z ⟶ X ⊗ X :=
  lift (triangleInclusion z ≫ triangleVertex X 0) (triangleInclusion z ≫ triangleVertex X 2)

/-- Maps into the strict triangle fiber are families with the actual middle
vertex equal to the specified constant vertex. -/
def zeroFactorizationTrianglesHomEquiv {T X : SSet.{u}} (z : X _⦋0⦌) :
    (T ⟶ zeroFactorizationTriangles z) ≃
      {f : (Δ[2] : SSet.{u}) ⊗ T ⟶ X // triangleCylinderVertex 1 T ≫ f = SSet.const z} := by
  refine (homFiberAtVertexEquiv (triangleVertex X 1) z).trans ?_
  refine
    { toFun := fun g ↦ ⟨uncurry g.val, ?_⟩
      invFun := fun f ↦ ⟨curry f.val, (curry_triangleVertex 1 f.val).trans f.property⟩
      left_inv := fun g ↦ Subtype.ext (curry_uncurry g.val)
      right_inv := fun f ↦ Subtype.ext (uncurry_curry f.val) }
  rw [← curry_triangleVertex, curry_uncurry]
  exact g.property

private theorem zeroFactorizationTrianglesHomEquiv_naturality {T U X : SSet.{u}} (z : X _⦋0⦌)
    (i : U ⟶ T) (a : T ⟶ zeroFactorizationTriangles z) :
    (zeroFactorizationTrianglesHomEquiv z (i ≫ a)).val =
      ((Δ[2] : SSet.{u}) ◁ i) ≫ (zeroFactorizationTrianglesHomEquiv z a).val := by
  change uncurry ((i ≫ a) ≫ triangleInclusion z) =
    ((Δ[2] : SSet.{u}) ◁ i) ≫ uncurry (a ≫ triangleInclusion z)
  rw [Category.assoc, uncurry_natural_left]

private theorem zeroFactorizationTrianglesHomEquiv_atVertex {T X : SSet.{u}} (z : X _⦋0⦌)
    (i : Fin 3) (a : T ⟶ zeroFactorizationTriangles z) :
    triangleCylinderVertex i T ≫ (zeroFactorizationTrianglesHomEquiv z a).val =
      a ≫ triangleInclusion z ≫ triangleVertex X i := by
  change triangleCylinderVertex i T ≫ uncurry (a ≫ triangleInclusion z) = _
  rw [← curry_triangleVertex, curry_uncurry, Category.assoc]

/-- For a specified initial vertex, the actual target map on fixed-source
arrows lifts against every simplicial monomorphism. -/
theorem rlp_monomorphisms_fixedSourceArrowsTarget_of_isInitial
    {X : SSet.{u}} [X.Quasicategory] (z : X _⦋0⦌) (hz : IsInitial X z) :
    (monomorphisms SSet.{u}).rlp (fixedSourceArrowsTarget z) := by
  apply rlp_monomorphisms_of_leftFibrations_of_trivial_vertexFibers _
    (leftFibrations_fixedSourceArrowsTarget z)
  intro g
  let y := SSet.yonedaEquiv g
  have hg : g = SSet.const y := by
    rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  rw [hg]
  let e := fixedSourceTargetFiberIso z y
  let K := cylinderMappingFiber z y
  let R := rightMappingSpace z y
  let : R.KanComplex := rightMappingSpace_kanComplex z y
  let : K.KanComplex := cylinderMappingFiber_kanComplex z y
  let tr := terminal.from R
  let tk := terminal.from K
  let : Fibration tk := inferInstance
  have htr : HasSimplicialHomotopyInverse tr := by
    apply hasSimplicialHomotopyInverse_of_rlp_monomorphisms
    rw [SSet.rlp_monomorphisms]
    exact rightMappingSpace_terminal_rlp_of_isInitial z y hz
  let : (⊤_ SSet.{u}).KanComplex := by
    apply (isFibrant_iff _).2
    rw [show terminal.from (⊤_ SSet.{u}) = 𝟙 _ from terminal.hom_ext _ _]
    infer_instance
  let R₀ : KanHomotopyCategory.{u} := ⟨R, inferInstance⟩
  let K₀ : KanHomotopyCategory.{u} := ⟨K, inferInstance⟩
  let T₀ : KanHomotopyCategory.{u} := ⟨⊤_ SSet.{u}, inferInstance⟩
  let a := KanHomotopyCategory.classOf (X := R₀) (Y := K₀) (rightMappingSpaceToCylinderFiber z y)
  let b := KanHomotopyCategory.classOf (X := K₀) (Y := T₀) tk
  let : IsIso a :=
    (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse _).2
      (hasSimplicialHomotopyInverse_rightMappingSpaceToCylinderFiber z y)
  have : IsIso (a ≫ b) := by
    change IsIso (KanHomotopyCategory.classOf (X := R₀) (Y := T₀)
      (rightMappingSpaceToCylinderFiber z y ≫ tk))
    have ht : rightMappingSpaceToCylinderFiber z y ≫ tk = tr := terminal.hom_ext _ _
    rw [ht]
    exact (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 htr
  let : IsIso b := IsIso.of_isIso_comp_left a b
  obtain ⟨j, ⟨hj₀⟩, ⟨hj₁⟩⟩ :=
    (KanHomotopyCategory.isIso_classOf_iff_hasSimplicialHomotopyInverse (X := K₀) (Y := T₀) tk).1
      (show IsIso b from inferInstance)
  have h := rlp_monomorphisms_of_fibration_of_homotopyInverse tk j hj₀ hj₁
  rw [show terminal.from (pullback (fixedSourceArrowsTarget z) (SSet.const y : Δ[0] ⟶ X)) =
    e.hom ≫ tk from terminal.hom_ext _ _]
  exact (monomorphisms _).rlp.comp_mem _ _ (rlp_of_isIso _ _) h


private theorem exists_fixedSourceCylinderExtension {X T U : SSet.{u}} [X.Quasicategory]
    {z : X _⦋0⦌} (hz : IsInitial X z) (i : T ⟶ U) [Mono i]
    (a : (Δ[1] : SSet.{u}) ⊗ T ⟶ X) (b : U ⟶ X)
    (h₀ : leftCylinderEndpoint 0 T ≫ a = SSet.const z)
    (h₁ : leftCylinderEndpoint 1 T ≫ a = i ≫ b) :
    ∃ f : (Δ[1] : SSet.{u}) ⊗ U ⟶ X,
      ((Δ[1] : SSet.{u}) ◁ i) ≫ f = a ∧
      leftCylinderEndpoint 0 U ≫ f = SSet.const z ∧ leftCylinderEndpoint 1 U ≫ f = b := by
  let u := (fixedSourceArrowsHomEquiv z).symm ⟨a, h₀⟩
  have hu : (fixedSourceArrowsHomEquiv z u).val = a :=
    congrArg Subtype.val (Equiv.apply_symm_apply (fixedSourceArrowsHomEquiv z) ⟨a, h₀⟩)
  let sq : CommSq u i (fixedSourceArrowsTarget z) b := ⟨by
    rw [← fixedSourceArrowsHomEquiv_target, hu, h₁]⟩
  obtain ⟨L⟩ := ((rlp_monomorphisms_fixedSourceArrowsTarget_of_isInitial z hz) i
    (monomorphisms.infer_property i)).sq_hasLift sq |>.exists_lift
  let F := fixedSourceArrowsHomEquiv z L.l
  refine ⟨F.val, ?_, F.property, (fixedSourceArrowsHomEquiv_target z L.l).trans L.fac_right⟩
  rw [← fixedSourceArrowsHomEquiv_naturality, L.fac_left, hu]

private def reverseCylinderEquiv (T X : SSet.{u}) :
    (((Δ[1] : SSet.{u}) ⊗ T) ⟶ X) ≃ (((Δ[1] : SSet.{u}) ⊗ T.op) ⟶ X.op) :=
  SSet.opEquivalence.fullyFaithfulFunctor.homEquiv.trans
    ((cylinderReverse T).symm.homCongr (Iso.refl X.op))

private theorem reverseCylinderEquiv_apply {T X : SSet.{u}} (f : ((Δ[1] : SSet.{u}) ⊗ T) ⟶ X) :
    reverseCylinderEquiv T X f = (cylinderReverse T).hom ≫ SSet.opFunctor.map f := by
  change (cylinderReverse T).hom ≫ SSet.opFunctor.map f ≫ 𝟙 X.op = _
  rw [Category.comp_id]

private theorem reverseCylinderEquiv_endpoint {T X : SSet.{u}} (i : Fin 2)
    (f : ((Δ[1] : SSet.{u}) ⊗ T) ⟶ X) :
    leftCylinderEndpoint i T.op ≫ reverseCylinderEquiv T X f =
      SSet.opFunctor.map (leftCylinderEndpoint i.rev T ≫ f) := by
  rw [reverseCylinderEquiv_apply, ← Category.assoc, cylinderReverse_hom_endpoint, Functor.map_comp]

private theorem reverseCylinderEquiv_naturality {T U X : SSet.{u}} (i : T ⟶ U)
    (f : ((Δ[1] : SSet.{u}) ⊗ U) ⟶ X) :
    reverseCylinderEquiv T X (((Δ[1] : SSet.{u}) ◁ i) ≫ f) =
      ((Δ[1] : SSet.{u}) ◁ SSet.opFunctor.map i) ≫ reverseCylinderEquiv U X f := by
  rw [reverseCylinderEquiv_apply, reverseCylinderEquiv_apply, Functor.map_comp,
    ← Category.assoc, ← cylinderReverse_hom_natural, Category.assoc]

private theorem exists_fixedTargetCylinderExtension {X T U : SSet.{u}} [X.Quasicategory]
    {z : X _⦋0⦌} (hz : IsFinal X z) (i : T ⟶ U) [Mono i]
    (a : (Δ[1] : SSet.{u}) ⊗ T ⟶ X) (b : U ⟶ X)
    (h₀ : leftCylinderEndpoint 0 T ≫ a = i ≫ b)
    (h₁ : leftCylinderEndpoint 1 T ≫ a = SSet.const z) :
    ∃ f : (Δ[1] : SSet.{u}) ⊗ U ⟶ X,
      ((Δ[1] : SSet.{u}) ◁ i) ≫ f = a ∧ leftCylinderEndpoint 0 U ≫ f = b ∧
      leftCylinderEndpoint 1 U ≫ f = SSet.const z := by
  let : X.op.Quasicategory := quasicategory_op
  let : SSet.opFunctor.{u}.IsEquivalence := SSet.opEquivalence.isEquivalence_functor
  have hi : Mono (SSet.opFunctor.map i) := inferInstance
  have he₀ : leftCylinderEndpoint 0 T.op ≫ reverseCylinderEquiv T X a =
      SSet.const (SSet.opObjEquiv.symm z) := by
    rw [reverseCylinderEquiv_endpoint, show (0 : Fin 2).rev = 1 from rfl, h₁, op_const]
  have he₁ : leftCylinderEndpoint 1 T.op ≫ reverseCylinderEquiv T X a =
      SSet.opFunctor.map i ≫ SSet.opFunctor.map b := by
    rw [reverseCylinderEquiv_endpoint, show (1 : Fin 2).rev = 0 from rfl, h₀, Functor.map_comp]
  obtain ⟨k, hk, hk₀, hk₁⟩ := exists_fixedSourceCylinderExtension (isInitial_op_of_isFinal hz)
    (SSet.opFunctor.map i) (reverseCylinderEquiv T X a) (SSet.opFunctor.map b) he₀ he₁
  let f := (reverseCylinderEquiv U X).symm k
  have hf : reverseCylinderEquiv U X f = k := Equiv.apply_symm_apply _ _
  refine ⟨f, ?_, ?_, ?_⟩
  · apply (reverseCylinderEquiv T X).injective
    rw [reverseCylinderEquiv_naturality, hf, hk]
  · apply SSet.opFunctor.map_injective
    rw [← show leftCylinderEndpoint 1 U.op ≫ reverseCylinderEquiv U X f =
      SSet.opFunctor.map (leftCylinderEndpoint 0 U ≫ f) from reverseCylinderEquiv_endpoint 1 f, hf, hk₁]
  · apply SSet.opFunctor.map_injective
    rw [← show leftCylinderEndpoint 0 U.op ≫ reverseCylinderEquiv U X f =
      SSet.opFunctor.map (leftCylinderEndpoint 1 U ≫ f) from reverseCylinderEquiv_endpoint 0 f, hf, hk₀,
      op_const]


private theorem edgeFace_whiskerRight (i : Fin 2) (T : SSet.{u}) :
    stdSimplex.δ i ▷ T = snd (Δ[0] : SSet.{u}) T ≫ leftCylinderEndpoint i.rev T := by
  fin_cases i
  · apply CartesianMonoidalCategory.hom_ext
    · simp [leftCylinderEndpoint, stdSimplex.δ_zero_eq_const]
    · simp [leftCylinderEndpoint]
  · apply CartesianMonoidalCategory.hom_ext
    · simp [leftCylinderEndpoint, stdSimplex.δ_one_eq_const]
    · simp [leftCylinderEndpoint]

private theorem triangleCylinderVertex_of_face (i : Fin 2) (j : Fin 3) (T : SSet.{u}) :
    leftCylinderEndpoint i T ≫ stdSimplex.δ j ▷ T =
      triangleCylinderVertex ((SimplexCategory.δ j).toOrderHom i) T := by
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, CartesianMonoidalCategory.whiskerRight_fst,
      leftCylinderEndpoint, triangleCylinderVertex, CartesianMonoidalCategory.lift_fst]
    congr 1
  · simp [leftCylinderEndpoint, triangleCylinderVertex]

/-- The long edge of the actual universal triangle family. -/
def zeroFactorizationTrianglesLongEdge {X : SSet.{u}} (z : X _⦋0⦌) :
    zeroFactorizationTriangles z ⟶ (ihom (Δ[1] : SSet.{u})).obj X :=
  curry ((stdSimplex.δ (1 : Fin 3) ▷ zeroFactorizationTriangles z) ≫
    (zeroFactorizationTrianglesHomEquiv z (𝟙 _)).val)

/-- The long edge and the universal triangle have the same ordered endpoints. -/
theorem zeroFactorizationTrianglesLongEdge_endpoints {X : SSet.{u}} (z : X _⦋0⦌) :
    zeroFactorizationTrianglesLongEdge z ≫ arrowEndpoints X = zeroFactorizationTrianglesEndpoints z := by
  let T := zeroFactorizationTriangles z
  apply CartesianMonoidalCategory.hom_ext
  · simp only [arrowEndpoints, zeroFactorizationTrianglesEndpoints, Category.assoc,
      CartesianMonoidalCategory.lift_fst, zeroFactorizationTrianglesLongEdge, curry_arrowEndpoint]
    rw [← Category.assoc, show leftCylinderEndpoint 0 T ≫ stdSimplex.δ (1 : Fin 3) ▷ T =
      triangleCylinderVertex 0 T from triangleCylinderVertex_of_face 0 1 T,
      zeroFactorizationTrianglesHomEquiv_atVertex, Category.id_comp]
  · simp only [arrowEndpoints, zeroFactorizationTrianglesEndpoints, Category.assoc,
      CartesianMonoidalCategory.lift_snd, zeroFactorizationTrianglesLongEdge, curry_arrowEndpoint]
    rw [← Category.assoc, show leftCylinderEndpoint 1 T ≫ stdSimplex.δ (1 : Fin 3) ▷ T =
      triangleCylinderVertex 2 T from triangleCylinderVertex_of_face 1 1 T,
      zeroFactorizationTrianglesHomEquiv_atVertex, Category.id_comp]

private theorem exists_relative_triangle_from_edges {X T U : SSet.{u}} [X.Quasicategory]
    (i : T ⟶ U) [Mono i] (a : (Δ[2] : SSet.{u}) ⊗ T ⟶ X)
    (e₀₁ e₁₂ : (Δ[1] : SSet.{u}) ⊗ U ⟶ X)
    (h₀₁ : ((Δ[1] : SSet.{u}) ◁ i) ≫ e₀₁ = (stdSimplex.δ (2 : Fin 3) ▷ T) ≫ a)
    (h₁₂ : ((Δ[1] : SSet.{u}) ◁ i) ≫ e₁₂ = (stdSimplex.δ (0 : Fin 3) ▷ T) ≫ a)
    (hc : leftCylinderEndpoint 1 U ≫ e₀₁ = leftCylinderEndpoint 0 U ≫ e₁₂) :
    ∃ b : (Δ[2] : SSet.{u}) ⊗ U ⟶ X,
      ((Δ[2] : SSet.{u}) ◁ i) ≫ b = a ∧
      (stdSimplex.δ (2 : Fin 3) ▷ U) ≫ b = e₀₁ ∧
      (stdSimplex.δ (0 : Fin 3) ▷ U) ≫ b = e₁₂ := by
  let H := (Λ[2, 1] : SSet.{u})
  let k : H ⟶ (Δ[2] : SSet.{u}) := (horn 2 (1 : Fin 3)).ι
  let pu (V : SSet.{u}) := (tensorRight V).map_isPushout horn₂₁.isPushout
  have hc' : (stdSimplex.δ (0 : Fin 2) ▷ U) ≫ e₀₁ =
      (stdSimplex.δ (1 : Fin 2) ▷ U) ≫ e₁₂ := by
    rw [edgeFace_whiskerRight, edgeFace_whiskerRight, Category.assoc, Category.assoc]
    exact congrArg (snd (Δ[0] : SSet.{u}) U ≫ ·) hc
  let d : H ⊗ U ⟶ X := (pu U).desc e₀₁ e₁₂ hc'
  have hd₀ : (horn₂₁.ι₀₁ ▷ U) ≫ d = e₀₁ := (pu U).inl_desc _ _ _
  have hd₁ : (horn₂₁.ι₁₂ ▷ U) ≫ d = e₁₂ := (pu U).inr_desc _ _ _
  have hfk₀ : horn₂₁.ι₀₁ ≫ k = stdSimplex.δ (2 : Fin 3) := horn.ι_ι _ _ _
  have hfk₁ : horn₂₁.ι₁₂ ≫ k = stdSimplex.δ (0 : Fin 3) := horn.ι_ι _ _ _
  have hd : (k ▷ T) ≫ a = (H ◁ i) ≫ d := by
    apply (pu T).hom_ext
    · change (horn₂₁.ι₀₁ ▷ T) ≫ (k ▷ T) ≫ a = (horn₂₁.ι₀₁ ▷ T) ≫ (H ◁ i) ≫ d
      rw [← Category.assoc, ← comp_whiskerRight, hfk₀, ← h₀₁, ← Category.assoc, ← whisker_exchange,
        Category.assoc, hd₀]
    · change (horn₂₁.ι₁₂ ▷ T) ≫ (k ▷ T) ≫ a = (horn₂₁.ι₁₂ ▷ T) ≫ (H ◁ i) ≫ d
      rw [← Category.assoc, ← comp_whiskerRight, hfk₁, ← h₁₂, ← Category.assoc, ← whisker_exchange,
        Category.assoc, hd₁]
  let po := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) k i
  let c := po.isPushout.desc a d hd
  let q := terminal.from X
  let sq : CommSq c po.ι q (terminal.from _) := ⟨terminal.hom_ext _ _⟩
  have hk : innerAnodyneExtensions k := by
    intro _ _ m hm
    exact hm k (horn_ι_mem_innerHornInclusions (by decide) (by decide))
  have hq : innerFibrations q :=
    (innerFibration_iff _).1 ((quasicategory_iff_innerFibration X).1 inferInstance)
  obtain ⟨F⟩ := ((innerAnodyneExtensions_pushoutObjObjι' po hk) q hq).sq_hasLift sq |>.exists_lift
  have hA : ((Δ[2] : SSet.{u}) ◁ i) ≫ F.l = a := by
    change ((curriedTensor SSet).obj (Δ[2] : SSet.{u})).map i ≫ F.l = a
    rw [← po.inl_ι, Category.assoc, F.fac_left]
    exact po.isPushout.inl_desc _ _ _
  have hD : (k ▷ U) ≫ F.l = d := by
    change ((curriedTensor SSet).map k).app U ≫ F.l = d
    rw [← po.inr_ι, Category.assoc, F.fac_left]
    exact po.isPushout.inr_desc _ _ _
  refine ⟨F.l, hA, ?_, ?_⟩
  · rw [← hfk₀, comp_whiskerRight, Category.assoc, hD, hd₀]
  · rw [← hfk₁, comp_whiskerRight, Category.assoc, hD, hd₁]

private theorem exists_relative_zero_triangle {X T U : SSet.{u}} [X.Quasicategory]
    {z : X _⦋0⦌} (hz : IsZero X z) (i : T ⟶ U) [Mono i]
    (a : (Δ[2] : SSet.{u}) ⊗ T ⟶ X) (x y : U ⟶ X)
    (h₀ : triangleCylinderVertex 0 T ≫ a = i ≫ x)
    (h₁ : triangleCylinderVertex 1 T ≫ a = SSet.const z)
    (h₂ : triangleCylinderVertex 2 T ≫ a = i ≫ y) :
    ∃ b : (Δ[2] : SSet.{u}) ⊗ U ⟶ X,
      ((Δ[2] : SSet.{u}) ◁ i) ≫ b = a ∧
      triangleCylinderVertex 0 U ≫ b = x ∧
      triangleCylinderVertex 1 U ≫ b = SSet.const z ∧
      triangleCylinderVertex 2 U ≫ b = y := by
  let a₀₁ := (stdSimplex.δ (2 : Fin 3) ▷ T) ≫ a
  let a₁₂ := (stdSimplex.δ (0 : Fin 3) ▷ T) ≫ a
  have ha₀₀ : leftCylinderEndpoint 0 T ≫ a₀₁ = i ≫ x := by
    rw [show a₀₁ = _ from rfl, ← Category.assoc, triangleCylinderVertex_of_face]
    exact h₀
  have ha₀₁ : leftCylinderEndpoint 1 T ≫ a₀₁ = SSet.const z := by
    rw [show a₀₁ = _ from rfl, ← Category.assoc, triangleCylinderVertex_of_face]
    exact h₁
  have ha₁₁ : leftCylinderEndpoint 0 T ≫ a₁₂ = SSet.const z := by
    rw [show a₁₂ = _ from rfl, ← Category.assoc, triangleCylinderVertex_of_face]
    exact h₁
  have ha₁₂ : leftCylinderEndpoint 1 T ≫ a₁₂ = i ≫ y := by
    rw [show a₁₂ = _ from rfl, ← Category.assoc, triangleCylinderVertex_of_face]
    exact h₂
  obtain ⟨e₀₁, he₀₁, ex, ez₁⟩ := exists_fixedTargetCylinderExtension hz.2 i a₀₁ x ha₀₀ ha₀₁
  obtain ⟨e₁₂, he₁₂, ez₂, ey⟩ := exists_fixedSourceCylinderExtension hz.1 i a₁₂ y ha₁₁ ha₁₂
  obtain ⟨b, hb, hb₀₁, hb₁₂⟩ := exists_relative_triangle_from_edges i a e₀₁ e₁₂ he₀₁ he₁₂
    (ez₁.trans ez₂.symm)
  refine ⟨b, hb, ?_, ?_, ?_⟩
  · rw [← show leftCylinderEndpoint 0 U ≫ stdSimplex.δ (2 : Fin 3) ▷ U =
      triangleCylinderVertex 0 U from triangleCylinderVertex_of_face 0 2 U, Category.assoc, hb₀₁, ex]
  · rw [← show leftCylinderEndpoint 1 U ≫ stdSimplex.δ (2 : Fin 3) ▷ U =
      triangleCylinderVertex 1 U from triangleCylinderVertex_of_face 1 2 U, Category.assoc, hb₀₁, ez₁]
  · rw [← show leftCylinderEndpoint 1 U ≫ stdSimplex.δ (0 : Fin 3) ▷ U =
      triangleCylinderVertex 2 U from triangleCylinderVertex_of_face 1 0 U, Category.assoc, hb₁₂, ey]

/-- With a specified zero object, the ordered endpoint projection on actual
zero-factorization triangles lifts against every simplicial monomorphism. -/
theorem rlp_monomorphisms_zeroFactorizationTrianglesEndpoints {X : SSet.{u}} [X.Quasicategory]
    {z : X _⦋0⦌} (hz : IsZero X z) :
    (monomorphisms SSet.{u}).rlp (zeroFactorizationTrianglesEndpoints z) := by
  intro T U i hi
  let : Mono i := hi
  refine ⟨fun {a e} sq ↦ ?_⟩
  let x := e ≫ fst X X
  let y := e ≫ snd X X
  let A := zeroFactorizationTrianglesHomEquiv z a
  have h₀ : triangleCylinderVertex 0 T ≫ A.val = i ≫ x := by
    rw [zeroFactorizationTrianglesHomEquiv_atVertex]
    have h := congrArg (fun d ↦ d ≫ fst X X) sq.w
    simpa only [zeroFactorizationTrianglesEndpoints, Category.assoc,
      CartesianMonoidalCategory.lift_fst, x] using h
  have h₂ : triangleCylinderVertex 2 T ≫ A.val = i ≫ y := by
    rw [zeroFactorizationTrianglesHomEquiv_atVertex]
    have h := congrArg (fun d ↦ d ≫ snd X X) sq.w
    simpa only [zeroFactorizationTrianglesEndpoints, Category.assoc,
      CartesianMonoidalCategory.lift_snd, y] using h
  obtain ⟨B, hB, hBx, hBz, hBy⟩ := exists_relative_zero_triangle hz i A.val x y h₀ A.property h₂
  let b := (zeroFactorizationTrianglesHomEquiv z).symm ⟨B, hBz⟩
  have hb : (zeroFactorizationTrianglesHomEquiv z b).val = B :=
    congrArg Subtype.val (Equiv.apply_symm_apply (zeroFactorizationTrianglesHomEquiv z) ⟨B, hBz⟩)
  refine ⟨⟨{ l := b, fac_left := ?_, fac_right := ?_ }⟩⟩
  · apply (zeroFactorizationTrianglesHomEquiv z).injective
    apply Subtype.ext
    rw [zeroFactorizationTrianglesHomEquiv_naturality, hb]
    exact hB
  · apply CartesianMonoidalCategory.hom_ext
    · simpa only [zeroFactorizationTrianglesEndpoints, Category.assoc, CartesianMonoidalCategory.lift_fst,
        ← zeroFactorizationTrianglesHomEquiv_atVertex, hb] using hBx
    · simpa only [zeroFactorizationTrianglesEndpoints, Category.assoc, CartesianMonoidalCategory.lift_snd,
        ← zeroFactorizationTrianglesHomEquiv_atVertex, hb] using hBy

/-- The actual endpoint projection admits a coherent section on all pairs of vertices. -/
theorem exists_zeroFactorizationTrianglesSection {X : SSet.{u}} [X.Quasicategory]
    {z : X _⦋0⦌} (hz : IsZero X z) :
    ∃ s : X ⊗ X ⟶ zeroFactorizationTriangles z,
      s ≫ zeroFactorizationTrianglesEndpoints z = 𝟙 _ := by
  let i := (⊥ : (X ⊗ X).Subcomplex).ι
  let hBot : Limits.IsInitial (⊥ : (X ⊗ X).Subcomplex).toSSet := Subcomplex.isInitialBot
  let a := hBot.to (zeroFactorizationTriangles z)
  let p := zeroFactorizationTrianglesEndpoints z
  let sq : CommSq a i p (𝟙 _) := ⟨hBot.hom_ext _ _⟩
  obtain ⟨L⟩ := ((rlp_monomorphisms_zeroFactorizationTrianglesEndpoints hz) i
    (monomorphisms.infer_property i)).sq_hasLift sq |>.exists_lift
  exact ⟨L.l, L.fac_right⟩

end

end LeanFormalizations.Quasicategories
