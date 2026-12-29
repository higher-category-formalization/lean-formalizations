module

public import LeanFormalizations.Quasicategories.EquivalenceCoreKan
public import LeanFormalizations.Quasicategories.FixedVertexSpineFamily
public import LeanFormalizations.Quasicategories.PointwiseIsomorphisms

import all LeanFormalizations.Quasicategories.FixedVertexSpineFamily

import LeanFormalizations.Quasicategories.VertexDiagramRestriction
import LeanFormalizations.Quasicategories.FunctionSpaceCoreRestrictionPullback
import LeanFormalizations.Quasicategories.ConstantDiagramInternalHom
import LeanFormalizations.Quasicategories.EquivalenceCoreProducts
import LeanFormalizations.Quasicategories.EquivalenceCoreKanFibration
import LeanFormalizations.Quasicategories.InternalHomPushout

/-!
# Fixed-vertex fibers of the cores of simplicial function spaces

Cisinski §3.7.7.1–2. Ordered vertex evaluation on a function space and its
equivalence core form the right pullback square. The left square is the
strict fiber of core evaluation over the prescribed tuple. For a spine,
that fiber is the product of the consecutive cylinder mapping fibers.
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MonoidalCategory MonoidalClosed Opposite SSet
open scoped Simplicial SSet.modelCategoryQuillen

universe u
noncomputable section

namespace LeanFormalizations.Quasicategories.SimplexCoordinate.FixedVertexCore

/-- Simultaneous evaluation at the vertices in the given order. -/
def orderedEval {A : SSet.{u}} {I : Type u} (e : I ≃ A _⦋0⦌) (X : SSet.{u}) :
    (ihom A).obj X ⟶ ∏ᶜ fun _ : I ↦ X :=
  Pi.lift fun i ↦ PointwiseIsomorphisms.evaluation A X (e i)

/-- Ordered vertex evaluation with each coordinate restricted to the equivalence core. -/
def orderedCoreEval {A : SSet.{u}} {I : Type u} (e : I ≃ A _⦋0⦌) (X : SSet.{u}) :
    (equivalenceCore ((ihom A).obj X) : SSet.{u}) ⟶
      ∏ᶜ fun _ : I ↦ (equivalenceCore X : SSet.{u}) :=
  Pi.lift fun i ↦ equivalenceCoreMap (PointwiseIsomorphisms.evaluation A X (e i))

/-- The component of ordered evaluation is evaluation at the indicated original vertex. -/
theorem orderedEval_π {A : SSet.{u}} {I : Type u}
    (e : I ≃ A _⦋0⦌) (X : SSet.{u}) (i : I) :
    orderedEval e X ≫ Pi.π (fun _ : I ↦ X) i =
      PointwiseIsomorphisms.evaluation A X (e i) :=
  Pi.lift_comp_π _ _

/-- Each component of ordered core evaluation is the core of the corresponding evaluation. -/
theorem orderedCoreEval_π {A : SSet.{u}} {I : Type u}
    (e : I ≃ A _⦋0⦌) (X : SSet.{u}) (i : I) :
    orderedCoreEval e X ≫ Pi.π (fun _ : I ↦ (equivalenceCore X : SSet.{u})) i =
      equivalenceCoreMap (PointwiseIsomorphisms.evaluation A X (e i)) :=
  Pi.lift_comp_π _ _

private def orderedVertexCoreIso {A : SSet.{u}} {I : Type u}
    (e : I ≃ A _⦋0⦌) (X : SSet.{u}) [X.Quasicategory] :
    (equivalenceCore ((ihom (vertexDiagram A)).obj X) : SSet.{u}) ≅
      ∏ᶜ (fun _ : I ↦ (equivalenceCore X : SSet.{u})) :=
  equivalenceCoreFunctor.mapIso (constDiagramIhomIsoProduct (A _⦋0⦌) X) ≪≫
    equivalenceCorePiIso (fun _ : A _⦋0⦌ ↦ X) (fun _ ↦ inferInstance) ≪≫
    (Pi.reindex e (fun _ ↦ (equivalenceCore X : SSet.{u}))).symm

private theorem orderedVertexCoreIso_hom_π {A : SSet.{u}} {I : Type u}
    (e : I ≃ A _⦋0⦌) (X : SSet.{u}) [X.Quasicategory] (i : I) :
    (orderedVertexCoreIso e X).hom ≫ Pi.π (fun _ : I ↦ (equivalenceCore X : SSet.{u})) i =
      equivalenceCoreMap (PointwiseIsomorphisms.evaluation (vertexDiagram A) X (e i)) := by
  let E := constDiagramIhomIsoProduct (A _⦋0⦌) X
  let K : equivalenceCoreFunctor.obj (∏ᶜ (fun _ : A _⦋0⦌ ↦ X)) ≅
      ∏ᶜ (fun _ : A _⦋0⦌ ↦ (equivalenceCore X : SSet.{u})) :=
    equivalenceCorePiIso (fun _ : A _⦋0⦌ ↦ X) (fun _ ↦ inferInstance)
  have p := Pi.reindex_inv_π e (fun _ ↦ (equivalenceCore X : SSet.{u})) i
  change equivalenceCoreFunctor.map E.hom ≫ (K.hom ≫
    ((Pi.reindex e (fun _ ↦ (equivalenceCore X : SSet.{u}))).inv ≫
      Pi.π ((fun _ : A _⦋0⦌ ↦ (equivalenceCore X : SSet.{u})) ∘ e) i)) = _
  rw [p]
  have q := equivalenceCorePiIso_hom_π (fun _ : A _⦋0⦌ ↦ X) (fun _ ↦ inferInstance) (e i)
  change K.hom ≫ _ = _ at q
  rw [q]
  change equivalenceCoreFunctor.map E.hom ≫
    equivalenceCoreFunctor.map (Pi.π (fun _ : A _⦋0⦌ ↦ X) (e i)) =
      equivalenceCoreFunctor.map _
  rw [← Functor.map_comp]
  exact congrArg equivalenceCoreFunctor.map
    (constDiagramIhomIsoProduct_hom_π (A _⦋0⦌) X (e i))

/-- The right square in each of Cisinski’s diagrams is a pullback. -/
theorem isPullback_orderedCoreEval {A : SSet.{u}} {I : Type u}
    (e : I ≃ A _⦋0⦌) (X : SSet.{u}) [X.Quasicategory] :
    IsPullback (equivalenceCore ((ihom A).obj X)).ι (orderedCoreEval e X)
      (orderedEval e X) (Limits.Pi.map (fun _ : I ↦ (equivalenceCore X).ι)) := by
  let pre := vertexRestriction A X
  let E : (ihom (vertexDiagram A)).obj X ≅ ∏ᶜ (fun _ : A _⦋0⦌ ↦ X) :=
    constDiagramIhomIsoProduct (A _⦋0⦌) X
  let e₄ : (ihom (vertexDiagram A)).obj X ≅ ∏ᶜ (fun _ : I ↦ X) :=
    E ≪≫ (Pi.reindex e (fun _ ↦ X)).symm
  let e₃ := orderedVertexCoreIso e X
  have h₃ (i : I) := orderedVertexCoreIso_hom_π e X i
  have h := isPullback_equivalenceCore_ihom_pre_of_surjective_vertices (X := X)
    (vertexDiagramInclusion A) (fun v ↦ ⟨v, vertexDiagramInclusion_app_zero A v⟩)
  change IsPullback (equivalenceCore ((ihom A).obj X)).ι (equivalenceCoreMap pre) pre
    (equivalenceCore ((ihom (vertexDiagram A)).obj X)).ι at h
  have h₄ (i : I) : e₄.hom ≫ Pi.π (fun _ : I ↦ X) i =
      PointwiseIsomorphisms.evaluation (vertexDiagram A) X (e i) := by
    change (E.hom ≫ (Pi.reindex e (fun _ ↦ X)).inv) ≫
      Pi.π ((fun _ : A _⦋0⦌ ↦ X) ∘ e) i = _
    rw [Category.assoc, Pi.reindex_inv_π e (fun _ ↦ X) i]
    exact constDiagramIhomIsoProduct_hom_π (A _⦋0⦌) X (e i)
  refine h.of_iso (Iso.refl _) (Iso.refl _) e₃ e₄ (by simp) ?_ ?_ ?_
  · apply Pi.hom_ext
    intro i
    rw [Category.assoc, h₃, Iso.refl_hom, Category.id_comp, orderedCoreEval, Pi.lift_comp_π]
    change equivalenceCoreFunctor.map pre ≫ equivalenceCoreFunctor.map _ =
      equivalenceCoreFunctor.map _
    rw [← Functor.map_comp, vertexRestriction_comp_evaluation]
  · apply Pi.hom_ext
    intro i
    rw [Category.assoc, h₄, Iso.refl_hom, Category.id_comp, orderedEval, Pi.lift_comp_π]
    exact vertexRestriction_comp_evaluation A X (e i)
  · apply Pi.hom_ext
    intro i
    rw [Category.assoc, h₄, Category.assoc, Limits.Pi.map_π, ← Category.assoc,
      h₃, equivalenceCoreMap_ι]

private def spineVertices (n : ℕ) :
    Fin (n + 2) ≃ ((spineSubcomplex.{u} (n + 1) : SSet) _⦋0⦌) where
  toFun := (spinePath.{u} (n + 1)).vertex
  invFun x := stdSimplex.obj₀Equiv x.val
  left_inv i := by
    change stdSimplex.obj₀Equiv ((spinePath.{u} (n + 1)).vertex i).val = i
    rw [spinePath_vertex_coe, Equiv.apply_symm_apply]
  right_inv x := by
    apply Subtype.ext
    rw [spinePath_vertex_coe, Equiv.symm_apply_apply]

/-- The original consecutive spine vertices, indexed in the universe of the simplicial sets. -/
def liftedSpineVertices (n : ℕ) :
    ULift.{u} (Fin (n + 2)) ≃ ((spineSubcomplex.{u} (n + 1) : SSet) _⦋0⦌) :=
  Equiv.ulift.trans (spineVertices.{u} n)

/-- The standard simplex vertices, indexed in the universe of the simplicial sets. -/
def liftedSimplexVertices (n : ℕ) :
    ULift.{u} (Fin (n + 2)) ≃ ((Δ[n + 1] : SSet.{u}) _⦋0⦌) :=
  Equiv.ulift.trans (stdSimplex.obj₀Equiv.{u} (n := n + 1)).symm

/-- A lifted spine index evaluates to its original vertex on the spine. -/
theorem liftedSpineVertices_apply (n : ℕ) (i : ULift.{u} (Fin (n + 2))) :
    liftedSpineVertices.{u} n i = (spinePath.{u} (n + 1)).vertex i.down := by
  rfl

/-- A lifted simplex index evaluates to its original vertex on the simplex. -/
theorem liftedSimplexVertices_apply (n : ℕ) (i : ULift.{u} (Fin (n + 2))) :
    liftedSimplexVertices.{u} n i = stdSimplex.obj₀Equiv.symm i.down := by
  rfl

private def pointInCore {X : SSet.{u}} (x : X _⦋0⦌) :
    (Δ[0] : SSet.{u}) ⟶ (equivalenceCore X : SSet.{u}) :=
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  (equivalenceCoreLiftEquiv _ X).symm (SSet.const x)

private theorem pointInCore_ι {X : SSet.{u}} (x : X _⦋0⦌) :
    pointInCore x ≫ (equivalenceCore X).ι = SSet.const x := by
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  exact (equivalenceCoreLiftEquiv _ X).apply_symm_apply _

/-- The point of the product of cores specified by a tuple of vertices. -/
def orderedCorePoint {I : Type u} {X : SSet.{u}} (a : I → X _⦋0⦌) :
    (Δ[0] : SSet.{u}) ⟶ ∏ᶜ fun _ : I ↦ (equivalenceCore X : SSet.{u}) :=
  Pi.lift fun i ↦ pointInCore (a i)

/-- The same specified tuple in the ambient product of simplicial sets. -/
def orderedPoint {I : Type u} {X : SSet.{u}} (a : I → X _⦋0⦌) :
    (Δ[0] : SSet.{u}) ⟶ ∏ᶜ fun _ : I ↦ X :=
  Pi.lift fun i ↦ SSet.const (a i)

/-- The ambient tuple has the prescribed vertex as its component at each index. -/
theorem orderedPoint_π {I : Type u} {X : SSet.{u}} (a : I → X _⦋0⦌) (i : I) :
    orderedPoint a ≫ Pi.π (fun _ : I ↦ X) i = SSet.const (a i) :=
  Pi.lift_comp_π _ _

/-- Each coordinate of the core tuple is the corresponding prescribed vertex
after inclusion into the original quasicategory. -/
theorem orderedCorePoint_π_ι {I : Type u} {X : SSet.{u}} (a : I → X _⦋0⦌) (i : I) :
    orderedCorePoint a ≫ Pi.π (fun _ : I ↦ (equivalenceCore X : SSet.{u})) i ≫
      (equivalenceCore X).ι = SSet.const (a i) := by
  rw [← Category.assoc, orderedCorePoint, Pi.lift_comp_π, pointInCore_ι]

/-- The tuple in the product of cores maps to the prescribed ambient tuple. -/
theorem orderedCorePoint_comp {I : Type u} {X : SSet.{u}} (a : I → X _⦋0⦌) :
    orderedCorePoint a ≫ Limits.Pi.map (fun _ : I ↦ (equivalenceCore X).ι) = orderedPoint a := by
  apply Pi.hom_ext
  intro i
  rw [Category.assoc, Limits.Pi.map_π, ← Category.assoc, orderedCorePoint, Pi.lift_comp_π,
    pointInCore_ι, orderedPoint, Pi.lift_comp_π]

/-- The strict fiber of core evaluation over the prescribed vertices. -/
abbrev fixedCore {A : SSet.{u}} {I : Type u} (e : I ≃ A _⦋0⦌)
    {X : SSet.{u}} (a : I → X _⦋0⦌) :=
  pullback (orderedCoreEval e X) (orderedCorePoint a)

/-- The left square of the diagram for the strict core fiber is a pullback. -/
theorem isPullback_fixedCore {A : SSet.{u}} {I : Type u}
    (e : I ≃ A _⦋0⦌) {X : SSet.{u}} (a : I → X _⦋0⦌) :
    IsPullback (P := fixedCore e a) (pullback.fst _ _) (pullback.snd _ _)
      (orderedCoreEval e X) (orderedCorePoint a) :=
  IsPullback.of_hasPullback _ _

/-- Pasting the two squares gives the strict fiber of ambient evaluation. -/
theorem isPullback_fixedCore_ambient {A : SSet.{u}} {I : Type u}
    (e : I ≃ A _⦋0⦌) {X : SSet.{u}} [X.Quasicategory] (a : I → X _⦋0⦌) :
    IsPullback (P := fixedCore e a)
      (pullback.fst (orderedCoreEval e X) (orderedCorePoint a) ≫
        (equivalenceCore ((ihom A).obj X)).ι)
      (pullback.snd (orderedCoreEval e X) (orderedCorePoint a))
      (orderedEval e X) (orderedPoint a) := by
  rw [← orderedCorePoint_comp a]
  exact (isPullback_fixedCore e a).paste_horiz (isPullback_orderedCoreEval e X)

open CartesianMonoidalCategory in
private theorem eval_uncurry {A X T : SSet.{u}} (v : A _⦋0⦌)
    (f : T ⟶ (ihom A).obj X) :
    SSet.yonedaEquiv.symm v ▷ T ≫ uncurry f =
      snd (Δ[0] : SSet.{u}) T ≫ f ≫ PointwiseIsomorphisms.evaluation A X v := by
  have h : SSet.yonedaEquiv.symm v ▷ T ≫ A ◁ f =
      snd (Δ[0] : SSet.{u}) T ≫ f ≫ lift (SSet.const v) (𝟙 ((ihom A).obj X)) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [SSet.comp_const]
    · simp
  rw [uncurry_eq, ← Category.assoc, h]
  simp only [PointwiseIsomorphisms.evaluation, Category.assoc]

private abbrev rawFixed {A : SSet.{u}} {I : Type u} (e : I ≃ A _⦋0⦌)
    {X : SSet.{u}} (a : I → X _⦋0⦌) :=
  pullback (orderedEval e X) (orderedPoint a)

private def rawSpineHomEquiv {X T : SSet.{u}} {n : ℕ}
    (a : Fin (n + 2) → X _⦋0⦌) :
    (T ⟶ rawFixed (liftedSpineVertices.{u} n) (a ∘ ULift.down)) ≃ FixedVertexSpineFamily a T := by
  let e := liftedSpineVertices.{u} n
  let p := orderedEval e X
  let q := orderedPoint (a ∘ ULift.down)
  let projection := CartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) T
  haveI : Epi projection := epi_of_epi_fac (CartesianMonoidalCategory.lift_snd
    (SSet.const (stdSimplex.obj₀Equiv.symm (0 : Fin 1))) (𝟙 T))
  have hp (i : ULift.{u} (Fin (n + 2))) :
      p ≫ Pi.π (fun _ : ULift.{u} (Fin (n + 2)) ↦ X) i = PointwiseIsomorphisms.evaluation _ X (e i) :=
    Pi.lift_comp_π _ _
  have hq (i : ULift.{u} (Fin (n + 2))) :
      q ≫ Pi.π (fun _ : ULift.{u} (Fin (n + 2)) ↦ X) i = SSet.const (a i.down) :=
    Pi.lift_comp_π _ _
  refine { toFun := fun f ↦ ⟨uncurry (f ≫ pullback.fst p q), fun i ↦ ?_⟩
           invFun := fun f ↦ pullback.lift (curry f.val) (stdSimplex.isTerminalObj₀.from T) ?_
           left_inv := fun f ↦ ?_
           right_inv := fun f ↦ ?_ }
  · change SSet.yonedaEquiv.symm (e (ULift.up i)) ▷ T ≫ _ = projection ≫ _
    rw [eval_uncurry, ← hp (ULift.up i)]
    have h := congrArg (fun k ↦ k ≫ Pi.π (fun _ : ULift.{u} (Fin (n + 2)) ↦ X) (ULift.up i))
      (pullback.condition (f := p) (g := q))
    rw [Category.assoc, Category.assoc, hq] at h
    change projection ≫ (f ≫ pullback.fst p q) ≫ p ≫
      Pi.π (fun _ : ULift.{u} (Fin (n + 2)) ↦ X) (ULift.up i) = _
    rw [Category.assoc f, h]
    simp only [SSet.comp_const]
  · apply Pi.hom_ext
    intro i
    rw [Category.assoc, hp, Category.assoc, hq, SSet.comp_const]
    apply (cancel_epi projection).mp
    rw [← eval_uncurry, uncurry_curry]
    exact f.property i.down
  · apply pullback.hom_ext
    · rw [pullback.lift_fst, curry_uncurry]
    · apply stdSimplex.isTerminalObj₀.hom_ext
  · apply Subtype.ext
    change uncurry (pullback.lift _ _ _ ≫ pullback.fst p q) = _
    rw [pullback.lift_fst, uncurry_curry]

private theorem rawSpineHomEquiv_precomp {X S T : SSet.{u}} {n : ℕ}
    (a : Fin (n + 2) → X _⦋0⦌) (f : T ⟶ rawFixed (liftedSpineVertices.{u} n) (a ∘ ULift.down))
    (k : S ⟶ T) :
    rawSpineHomEquiv a (k ≫ f) = (rawSpineHomEquiv a f).precomp k := by
  apply Subtype.ext
  change uncurry ((k ≫ f) ≫ pullback.fst _ _) = _ ◁ k ≫ uncurry (f ≫ pullback.fst _ _)
  rw [Category.assoc, uncurry_natural_left]

/-- The cylinder mapping fibers of consecutive vertices. -/
abbrev spineFactors {X : SSet.{u}} {n : ℕ} (a : Fin (n + 2) → X _⦋0⦌)
    (i : Fin (n + 1)) : SSet.{u} :=
  cylinderMappingFiber (a i.castSucc) (a i.succ)

private def rawSpineToProduct {X : SSet.{u}} {n : ℕ} (a : Fin (n + 2) → X _⦋0⦌) :
    rawFixed (liftedSpineVertices.{u} n) (a ∘ ULift.down) ⟶ ∏ᶜ spineFactors a :=
  Pi.lift (fixedVertexSpineFamilyEquiv a (rawSpineHomEquiv a (𝟙 _)))

private theorem rawSpineToProduct_component {X T : SSet.{u}} {n : ℕ}
    (a : Fin (n + 2) → X _⦋0⦌) (k : T ⟶ rawFixed (liftedSpineVertices.{u} n) (a ∘ ULift.down))
    (i : Fin (n + 1)) :
    k ≫ rawSpineToProduct a ≫ Pi.π (spineFactors a) i =
      fixedVertexSpineFamilyEquiv a (rawSpineHomEquiv a k) i := by
  have h := rawSpineHomEquiv_precomp a (𝟙 _) k
  rw [Category.comp_id] at h
  rw [rawSpineToProduct, Pi.lift_comp_π, h, fixedVertexSpineFamilyEquiv_precomp]

private theorem isIso_rawSpineToProduct {X : SSet.{u}} {n : ℕ}
    (a : Fin (n + 2) → X _⦋0⦌) : IsIso (rawSpineToProduct a) := by
  apply isIso_of_yoneda_map_bijective
  intro T
  let e := (rawSpineHomEquiv (T := T) a).trans (fixedVertexSpineFamilyEquiv a)
  constructor
  · intro k l h
    change k ≫ rawSpineToProduct a = l ≫ rawSpineToProduct a at h
    apply e.injective
    funext i
    change fixedVertexSpineFamilyEquiv a (rawSpineHomEquiv a k) i =
      fixedVertexSpineFamilyEquiv a (rawSpineHomEquiv a l) i
    rw [← rawSpineToProduct_component, ← rawSpineToProduct_component, ← Category.assoc,
      ← Category.assoc, h]
  · intro f
    refine ⟨e.symm (fun i ↦ f ≫ Pi.π (spineFactors a) i), Pi.hom_ext _ _ (fun i ↦ ?_)⟩
    rw [Category.assoc, rawSpineToProduct_component]
    exact congrFun (e.apply_symm_apply _) i

/-- The strict core fiber of a spine is the product of the consecutive cylinder mapping fibers. -/
def fixedSpineCoreIsoProduct {X : SSet.{u}} [X.Quasicategory] {n : ℕ}
    (a : Fin (n + 2) → X _⦋0⦌) :
    fixedCore (liftedSpineVertices.{u} n) (a ∘ ULift.down) ≅ ∏ᶜ spineFactors a :=
  letI := isIso_rawSpineToProduct a
  (isPullback_fixedCore_ambient (liftedSpineVertices.{u} n) (a ∘ ULift.down)).isoPullback ≪≫
    asIso (rawSpineToProduct a)

/-- Ordered core evaluation is a Kan fibration. -/
theorem fibration_orderedCoreEval {A : SSet.{u}} {I : Type u}
    (e : I ≃ A _⦋0⦌) (X : SSet.{u}) [X.Quasicategory] :
    Fibration (orderedCoreEval e X) := by
  let pre := vertexRestriction A X
  let E := orderedVertexCoreIso e X
  have hp : Fibration (equivalenceCoreMap pre) :=
    fibration_equivalenceCoreMap_of_quasicategoryIsofibrations pre
      (quasicategoryIsofibrations_pre_of_mono (vertexDiagramInclusion A) X)
  have h : equivalenceCoreMap pre ≫ E.hom = orderedCoreEval e X := by
    apply Pi.hom_ext
    intro i
    rw [Category.assoc, orderedVertexCoreIso_hom_π, orderedCoreEval, Pi.lift_comp_π]
    change equivalenceCoreFunctor.map pre ≫ equivalenceCoreFunctor.map _ = equivalenceCoreFunctor.map _
    rw [← Functor.map_comp, vertexRestriction_comp_evaluation]
  rw [← h, SSet.modelCategoryQuillen.fibration_iff]
  exact SSet.modelCategoryQuillen.J.rlp.comp_mem _ _
    ((SSet.modelCategoryQuillen.fibration_iff _).1 hp) (MorphismProperty.rlp_of_isIso _ _)

/-- The strict fiber of ordered core evaluation is a Kan complex. -/
theorem kanComplex_fixedCore {A : SSet.{u}} {I : Type u}
    (e : I ≃ A _⦋0⦌) {X : SSet.{u}} [X.Quasicategory]
    (a : I → X _⦋0⦌) : (fixedCore e a).KanComplex := by
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  let : Fibration (pullback.snd (orderedCoreEval e X) (orderedCorePoint a)) :=
    (SSet.modelCategoryQuillen.fibration_iff _).2
      (SSet.modelCategoryQuillen.J.rlp.of_isPullback (isPullback_fixedCore e a)
        ((SSet.modelCategoryQuillen.fibration_iff _).1 (fibration_orderedCoreEval e X)))
  exact isFibrant_of_fibration (pullback.snd (orderedCoreEval e X) (orderedCorePoint a))

/-- The left square of §3.7.7.2 with the actual product as its upper left object. -/
theorem isPullback_fixedSpineProduct {X : SSet.{u}} [X.Quasicategory] {n : ℕ}
    (a : Fin (n + 2) → X _⦋0⦌) :
    let e := liftedSpineVertices.{u} n
    let b := a ∘ ULift.down
    IsPullback ((fixedSpineCoreIsoProduct a).inv ≫
        pullback.fst (orderedCoreEval e X) (orderedCorePoint b))
      (stdSimplex.isTerminalObj₀.from (∏ᶜ spineFactors a))
      (orderedCoreEval e X) (orderedCorePoint b) := by
  dsimp only
  refine (isPullback_fixedCore (liftedSpineVertices.{u} n) (a ∘ ULift.down)).of_iso
    (fixedSpineCoreIsoProduct a) (Iso.refl _) (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
  · simp
  · apply stdSimplex.isTerminalObj₀.hom_ext
  · simp
  · simp

/-- Both squares in §3.7.7.1 and the Kan property of their strict fiber. -/
theorem fixedSimplex_pullbackAndKan {X : SSet.{u}} [X.Quasicategory] (n : ℕ)
    (a : Fin (n + 2) → X _⦋0⦌) :
    let e := liftedSimplexVertices.{u} n
    let b := a ∘ ULift.down
    IsPullback (equivalenceCore ((ihom (Δ[n + 1] : SSet.{u})).obj X)).ι
      (orderedCoreEval e X) (orderedEval e X) (Limits.Pi.map (fun _ ↦ (equivalenceCore X).ι)) ∧
    IsPullback (pullback.fst (orderedCoreEval e X) (orderedCorePoint b))
      (pullback.snd (orderedCoreEval e X) (orderedCorePoint b))
      (orderedCoreEval e X) (orderedCorePoint b) ∧ (fixedCore e b).KanComplex :=
  ⟨isPullback_orderedCoreEval (liftedSimplexVertices.{u} n) X,
    isPullback_fixedCore (liftedSimplexVertices.{u} n) (a ∘ ULift.down),
    kanComplex_fixedCore (liftedSimplexVertices.{u} n) (a ∘ ULift.down)⟩

/-- Each component of the comparison evaluates the corresponding original spine edge. -/
theorem fixedSpineCoreIsoProduct_component {X T : SSet.{u}} [X.Quasicategory]
    {n : ℕ} (a : Fin (n + 2) → X _⦋0⦌)
    (f : T ⟶ fixedCore (liftedSpineVertices.{u} n) (a ∘ ULift.down)) (i : Fin (n + 1)) :
    (cylinderMappingFiberHomEquiv (a i.castSucc) (a i.succ)
      (f ≫ (fixedSpineCoreIsoProduct a).hom ≫ Pi.π (spineFactors a) i)).val =
      SSet.yonedaEquiv.symm ((spinePath (n + 1)).arrow i) ▷ T ≫
        uncurry (f ≫ pullback.fst (orderedCoreEval (liftedSpineVertices.{u} n) X)
          (orderedCorePoint (a ∘ ULift.down)) ≫
          (equivalenceCore ((ihom (spineSubcomplex (n + 1) : SSet.{u})).obj X)).ι) := by
  let h := isPullback_fixedCore_ambient (liftedSpineVertices.{u} n) (a ∘ ULift.down)
  have hfst := h.isoPullback_hom_fst
  change h.isoPullback.hom ≫ pullback.fst (orderedEval (liftedSpineVertices.{u} n) X)
    (orderedPoint (a ∘ ULift.down)) = _ at hfst
  change (cylinderMappingFiberHomEquiv (a i.castSucc) (a i.succ)
    (f ≫ (h.isoPullback.hom ≫ rawSpineToProduct a) ≫ Pi.π (spineFactors a) i)).val = _
  rw [Category.assoc, ← Category.assoc f, rawSpineToProduct_component,
    fixedVertexSpineFamilyEquiv_edge]
  change _ ≫ uncurry ((f ≫ h.isoPullback.hom) ≫
    pullback.fst (orderedEval (liftedSpineVertices.{u} n) X) (orderedPoint (a ∘ ULift.down))) = _
  rw [Category.assoc f, hfst]

end LeanFormalizations.Quasicategories.SimplexCoordinate.FixedVertexCore
