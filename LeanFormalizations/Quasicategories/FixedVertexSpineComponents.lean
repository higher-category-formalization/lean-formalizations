module

public import LeanFormalizations.Quasicategories.FixedVertexSpineComposition
import LeanFormalizations.Quasicategories.SimplicialComponentCategory
public import LeanFormalizations.Quasicategories.CylinderMappingComponents

import all LeanFormalizations.Quasicategories.CylinderMappingComponents
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Products
import Mathlib.CategoryTheory.Limits.Types.Products

/-!
# Composition of fixed-vertex spine components

Cisinski (3.7.7.6), printed p. 120. Under the component bijections for the fixed-endpoint
cylinder mapping spaces, a section followed by the literal long edge induces
composition in the homotopy category, for every choice of section.
-/

public section

open CategoryTheory CartesianMonoidalCategory Limits MonoidalCategory MonoidalClosed Opposite SSet
open scoped Simplicial LeanFormalizations.Quasicategories.SimplicialComponents

universe u
noncomputable section

namespace LeanFormalizations.Quasicategories.SimplexCoordinate.FixedVertexCore

private def orderedVertex {n : ℕ} (i : Fin (n + 1)) : (Δ[n] : SSet.{u}) _⦋0⦌ :=
  stdSimplex.obj₀Equiv.symm i

private def orderedEdge {n : ℕ} (i j : Fin (n + 1)) (hij : i ≤ j) :
    (Δ[n] : SSet.{u}).Edge (orderedVertex i) (orderedVertex j) :=
  Edge.mk (stdSimplex.edge n i j hij)
    (stdSimplex.obj₀Equiv.injective rfl) (stdSimplex.obj₀Equiv.injective rfl)

private theorem orderedEdge_refl {n : ℕ} (i : Fin (n + 1)) :
    orderedEdge.{u} i i le_rfl = Edge.id (orderedVertex i) := by
  apply Edge.ext
  ext t : 1
  fin_cases t <;> rfl

private def orderedTriangle {n : ℕ} {i j k : Fin (n + 1)} (hij : i ≤ j) (hjk : j ≤ k) :
    Edge.CompStruct (orderedEdge.{u} i j hij) (orderedEdge j k hjk)
      (orderedEdge i k (hij.trans hjk)) :=
  Edge.CompStruct.mk (stdSimplex.triangle i j k hij hjk)
    (by ext t : 1; fin_cases t <;> rfl)
    (by ext t : 1; fin_cases t <;> rfl)
    (by ext t : 1; fin_cases t <;> rfl)

/-- A simplex determines the ordered diagram of its actual edges in the homotopy category. -/
private def simplexDiagram {n : ℕ} {X : SSet.{u}} (f : (Δ[n] : SSet.{u}) ⟶ X) :
    ComposableArrows X.HomotopyCategory n where
  obj i := HomotopyCategory.mk (f.app (op ⦋0⦌) (orderedVertex i))
  map {i j} g := HomotopyCategory.homMk ((orderedEdge i j (leOfHom g)).map f)
  map_id i := by
    change HomotopyCategory.homMk ((orderedEdge i i le_rfl).map f) = 𝟙 _
    rw [orderedEdge_refl, Edge.map_id, HomotopyCategory.homMk_id]
  map_comp g h := (HomotopyCategory.homMk_comp_homMk
    ((orderedTriangle (leOfHom g) (leOfHom h)).map f)).symm

/-- The long edge of the actual simplex is the composition of its successive edge classes. -/
private theorem orderedEdge_comp {n : ℕ} {X : SSet.{u}} (f : (Δ[n] : SSet.{u}) ⟶ X) :
    let F := simplexDiagram f
    let G := ComposableArrows.mkOfObjOfMapSucc F.obj
      (fun i ↦ HomotopyCategory.homMk ((orderedEdge i.castSucc i.succ (by exact Nat.le_succ _)).map f))
    HomotopyCategory.homMk ((orderedEdge 0 (Fin.last n) (Fin.zero_le _)).map f) =
      G.map' 0 n := by
  dsimp only
  let F := simplexDiagram f
  let G := ComposableArrows.mkOfObjOfMapSucc F.obj
    (fun i ↦ HomotopyCategory.homMk ((orderedEdge i.castSucc i.succ (by exact Nat.le_succ _)).map f))
  let e : F ≅ G := ComposableArrows.isoMk (fun _ ↦ Iso.refl _) (by
    intro i hi
    change F.map' i (i + 1) ≫ 𝟙 _ = 𝟙 _ ≫ G.map' i (i + 1)
    simp only [Category.comp_id, Category.id_comp]
    exact (ComposableArrows.mkOfObjOfMapSucc_map_succ F.obj
      (fun j ↦ HomotopyCategory.homMk
        ((orderedEdge j.castSucc j.succ (by exact Nat.le_succ _)).map f)) i hi).symm)
  have h := e.hom.naturality (homOfLE (Fin.zero_le (Fin.last n)))
  change F.map' 0 n ≫ 𝟙 _ = 𝟙 _ ≫ G.map' 0 n at h
  rw [Category.comp_id, Category.id_comp] at h
  exact h


/-- The ordered composite with edge representatives labeled by the original vertices. -/
private theorem orderedEdge_comp_at {n : ℕ} {X : SSet.{u}} (f : (Δ[n] : SSet.{u}) ⟶ X)
    (a : Fin (n + 1) → X _⦋0⦌)
    (ha : ∀ i, f.app (op ⦋0⦌) (orderedVertex i) = a i)
    (e : ∀ i : Fin n, X.Edge (a i.castSucc) (a i.succ))
    (he : ∀ i, (e i).edge = ((orderedEdge i.castSucc i.succ
      (by exact Nat.le_succ _)).map f).edge)
    (l : X.Edge (a 0) (a (Fin.last n)))
    (hl : l.edge = ((orderedEdge 0 (Fin.last n) (Fin.zero_le _)).map f).edge) :
    HomotopyCategory.homMk l =
      (ComposableArrows.mkOfObjOfMapSucc (fun i ↦ HomotopyCategory.mk (a i))
        (fun i ↦ HomotopyCategory.homMk (e i))).map' 0 n := by
  have h : (fun i ↦ f.app (op ⦋0⦌) (orderedVertex i)) = a := funext ha
  subst a
  have hshort : e = fun (i : Fin n) ↦ (orderedEdge i.castSucc i.succ (by exact Nat.le_succ _)).map f := by
    funext i
    exact Edge.ext (he i)
  rw [hshort, Edge.ext hl]
  exact orderedEdge_comp f

@[reassoc]
private theorem unitHomEquiv_symm_comp {A B : SSet.{u}} (f : A ⟶ B) (v : A _⦋0⦌) :
    (SSet.unitHomEquiv B).symm (f.app _ v) = (SSet.unitHomEquiv A).symm v ≫ f := by
  apply (SSet.unitHomEquiv B).injective
  rw [Equiv.apply_symm_apply]
  exact congrArg (f.app _) ((SSet.unitHomEquiv A).apply_symm_apply v).symm

private theorem eval_uncurry'_vertex {A X : SSet.{u}} (g : 𝟙_ SSet ⟶ (ihom A).obj X)
    (v : A _⦋0⦌) :
    (uncurry' g).app (op ⦋0⦌) v =
      (SSet.unitHomEquiv X) (g ≫ lift (SSet.const v) (𝟙 ((ihom A).obj X)) ≫ (ihom.ev A).app X) := by
  let s := (SSet.unitHomEquiv A).symm v
  have hs (T : SSet.{u}) : (toUnit T : T ⟶ 𝟙_ SSet) ≫ s = SSet.const v := by
    ext d t
    rfl
  have h :
      s ≫ (ρ_ A).inv ≫ A ◁ g =
        g ≫ lift (SSet.const v) (𝟙 ((ihom A).obj X)) := by
    apply CartesianMonoidalCategory.hom_ext
    · simp only [Category.assoc, whiskerLeft_fst, rightUnitor_inv_fst, Category.comp_id,
        lift_fst, SSet.comp_const]
      have hu : toUnit (𝟙_ SSet.{u}) = 𝟙 _ := toUnit_unique _ _
      simpa only [hu, Category.id_comp] using hs (𝟙_ SSet)
    · simp only [Category.assoc, whiskerLeft_snd, rightUnitor_inv_snd_assoc, lift_snd,
        Category.comp_id]
      rw [← Category.assoc s, toUnit_unique (s ≫ toUnit A) (𝟙 _), Category.id_comp]
  apply (SSet.unitHomEquiv X).symm.injective
  rw [unitHomEquiv_symm_comp, Equiv.symm_apply_apply, uncurry', uncurry_eq]
  simpa only [s, Category.assoc] using
    congrArg (fun k ↦ k ≫ (ihom.ev A).app X) h

/-- Components of a finite simplicial product are the components of its actual factors. -/
private def finiteProductComponentsEquiv {I : Type} [Fintype I] (F : I → SSet.{u}) :
    π₀ (∏ᶜ F) ≃ (∀ i, π₀ (F i)) :=
  ((PreservesProduct.iso π₀Functor F) ≪≫ Types.productIso (fun i ↦ π₀ (F i))).toEquiv

private theorem finiteProductComponentsEquiv_apply {I : Type} [Fintype I] (F : I → SSet.{u})
    (x : π₀ (∏ᶜ F)) (i : I) :
    finiteProductComponentsEquiv F x i = mapπ₀ (Pi.π F i) x := by
  let T := fun i ↦ π₀Functor.obj (F i)
  have h :
      ((PreservesProduct.iso π₀Functor F).hom ≫ (Types.productIso T).hom) ≫
        (↾fun y : (∀ j, T j) ↦ y i) = π₀Functor.map (Pi.π F i) := by
    rw [Category.assoc, Types.productIso_hom_comp_eval, PreservesProduct.iso_hom,
      piComparison_comp_π]
  exact congrArg (fun g : π₀ (∏ᶜ F) ⟶ π₀ (F i) ↦ g x) h

private abbrev ambientSimplex {X : SSet.{u}} (n : ℕ) (a : Fin (n + 3) → X _⦋0⦌)
    (v : (fixedCore (liftedSimplexVertices.{u} (n + 1)) (a ∘ ULift.down)) _⦋0⦌) :
    (𝟙_ SSet ⟶ (ihom (Δ[n + 2] : SSet.{u})).obj X) :=
  (SSet.unitHomEquiv _).symm v ≫ pullback.fst _ _ ≫
    (equivalenceCore ((ihom (Δ[n + 2] : SSet.{u})).obj X)).ι

private theorem ambientSimplex_vertex {X : SSet.{u}} [X.Quasicategory] (n : ℕ)
    (a : Fin (n + 3) → X _⦋0⦌)
    (v : (fixedCore (liftedSimplexVertices.{u} (n + 1)) (a ∘ ULift.down)) _⦋0⦌)
    (i : Fin (n + 3)) :
    (uncurry' (ambientSimplex n a v)).app (op ⦋0⦌) (orderedVertex i) = a i := by
  let e := liftedSimplexVertices.{u} (n + 1)
  let I := ULift.{u} (Fin (n + 3))
  let j : I := ULift.up i
  have hw := (isPullback_fixedCore_ambient e (a ∘ ULift.down)).w
  have hj := congrArg (fun f ↦ f ≫ Pi.π (fun _ : I ↦ X) j) hw
  have heval := orderedEval_π e X j
  have hpoint := orderedPoint_π (a ∘ ULift.down) j
  rw [Category.assoc _ (orderedPoint _), hpoint, SSet.comp_const] at hj
  rw [Category.assoc, heval] at hj
  simp only [Category.assoc] at hj
  change _ = SSet.const (a i) at hj
  have hv : e j = orderedVertex.{u} i := liftedSimplexVertices_apply _ _
  rw [hv] at hj
  have hproject : ambientSimplex n a v ≫
      PointwiseIsomorphisms.evaluation _ X (orderedVertex i) = SSet.const (a i) := by
    simpa only [ambientSimplex, Category.assoc, SSet.comp_const] using
      congrArg (fun k ↦ (SSet.unitHomEquiv _).symm v ≫ k) hj
  rw [eval_uncurry'_vertex]
  change (SSet.unitHomEquiv X) (ambientSimplex n a v ≫
    PointwiseIsomorphisms.evaluation _ X (orderedVertex i)) = a i
  rw [hproject]
  change X.map (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op (a i) = a i
  rw [SimplexCategory.const_eq_id, op_id]
  exact ConcreteCategory.congr_hom (X.map_id _) (a i)

private theorem simplexLongEdge_yoneda (n : ℕ) :
    SSet.yonedaEquiv (simplexLongEdge.{u} n) =
      (orderedEdge (0 : Fin (n + 3)) (Fin.last (n + 2)) (Fin.zero_le _)).edge := by
  rw [SSet.yonedaEquiv_map]
  ext k : 1
  fin_cases k <;> rfl

private theorem spineInclusion_yoneda (n : ℕ) (i : Fin (n + 2)) :
    (spineSubcomplex.{u} (n + 2)).ι.app (op ⦋1⦌) ((spinePath (n + 2)).arrow i) =
      (orderedEdge i.castSucc i.succ (by exact Nat.le_succ _)).edge := by
  change ((spinePath.{u} (n + 2)).arrow i).val = _
  rw [spinePath_arrow_coe]
  ext k : 1
  fin_cases k <;> rfl

private theorem compositionOfSection_vertex {X : SSet.{u}} [X.Quasicategory] (n : ℕ)
    (a : Fin (n + 3) → X _⦋0⦌) (s : SpineSection n a)
    (v : (∏ᶜ spineFactors a) _⦋0⦌) :
    (cylinderMappingFiberVertexEquiv (a 0) (a (Fin.last (n + 2)))
      ((compositionOfSection n a s).app _ v)).edge =
    ((orderedEdge 0 (Fin.last (n + 2)) (Fin.zero_le _)).map
      (uncurry' (ambientSimplex n a (s.val.app _ v)))).edge := by
  rw [vertexEdge_edge_eq, unitHomEquiv_symm_comp, compositionOfSection_cylinder,
    ← unitHomEquiv_symm_comp_assoc s.val v, ← rightUnitor_inv_naturality_assoc]
  let f := uncurry' (ambientSimplex n a (s.val.app _ v))
  change SSet.yonedaEquiv (simplexLongEdge n ≫ f) =
    f.app _ (orderedEdge 0 (Fin.last (n + 2)) (Fin.zero_le _)).edge
  rw [SSet.yonedaEquiv_comp, simplexLongEdge_yoneda]

private theorem consecutiveEdge_vertex {X : SSet.{u}} [X.Quasicategory] (n : ℕ)
    (a : Fin (n + 3) → X _⦋0⦌)
    (v : (fixedCore (liftedSimplexVertices.{u} (n + 1)) (a ∘ ULift.down)) _⦋0⦌)
    (i : Fin (n + 2)) :
    (cylinderMappingFiberVertexEquiv (a i.castSucc) (a i.succ)
      ((fixedVertexSpineRestriction n a ≫ Pi.π (spineFactors a) i).app _ v)).edge =
    ((orderedEdge i.castSucc i.succ (by exact Nat.le_succ _)).map
      (uncurry' (ambientSimplex n a v))).edge := by
  rw [vertexEdge_edge_eq, unitHomEquiv_symm_comp, fixedVertexSpineRestriction_component]
  let j := SSet.yonedaEquiv.symm ((spinePath (n + 2)).arrow i)
  let k := (spineSubcomplex.{u} (n + 2)).ι
  let f := uncurry' (ambientSimplex n a v)
  change SSet.yonedaEquiv ((ρ_ Δ[1]).inv ≫ j ▷ 𝟙_ SSet ≫
    uncurry (ambientSimplex n a v ≫ (pre k).app X)) =
    f.app _ (orderedEdge i.castSucc i.succ (by exact Nat.le_succ _)).edge
  rw [uncurry_pre_app, ← comp_whiskerRight_assoc, ← rightUnitor_inv_naturality_assoc]
  change SSet.yonedaEquiv ((j ≫ k) ≫ f) =
    f.app _ (orderedEdge i.castSucc i.succ (by exact Nat.le_succ _)).edge
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
    spineInclusion_yoneda]

/-- Components of the actual product of cylinder fibers, expressed as consecutive
homotopy-category arrows at the original vertices. -/
def spineComponentsEquiv {X : SSet.{u}} [X.Quasicategory] (n : ℕ)
    (a : Fin (n + 3) → X _⦋0⦌) :
    π₀ (∏ᶜ spineFactors a) ≃
      (∀ i : Fin (n + 2), HomotopyCategory.mk (a i.castSucc) ⟶
        HomotopyCategory.mk (a i.succ)) :=
  (finiteProductComponentsEquiv (spineFactors a)).trans
    (Equiv.piCongrRight fun _ ↦ cylinderMappingFiberComponentsEquiv _ _)

/-- The arrow in each coordinate comes from the corresponding product projection. -/
theorem spineComponentsEquiv_apply {X : SSet.{u}} [X.Quasicategory] (n : ℕ)
    (a : Fin (n + 3) → X _⦋0⦌) (c : π₀ (∏ᶜ spineFactors a)) (i : Fin (n + 2)) :
    spineComponentsEquiv n a c i =
      cylinderMappingFiberComponentsEquiv _ _ (mapπ₀ (Pi.π (spineFactors a) i) c) := by
  change cylinderMappingFiberComponentsEquiv _ _ (finiteProductComponentsEquiv _ c i) = _
  rw [finiteProductComponentsEquiv_apply]

/-- Cisinski (3.7.7.6). For every chosen section, taking components of (3.7.7.5)
gives ordinary composition of the consecutive arrows in the homotopy category. -/
theorem compositionOfSection_components {X : SSet.{u}} [X.Quasicategory] (n : ℕ)
    (a : Fin (n + 3) → X _⦋0⦌) (s : SpineSection n a) (c : π₀ (∏ᶜ spineFactors a)) :
    cylinderMappingFiberComponentsEquiv _ _ (mapπ₀ (compositionOfSection n a s) c) =
      (ComposableArrows.mkOfObjOfMapSucc (fun i ↦ HomotopyCategory.mk (a i))
        (spineComponentsEquiv n a c)).map' 0 (n + 2) := by
  induction c using π₀.rec with
  | mk v =>
    let w := s.val.app (op ⦋0⦌) v
    have hrecover : (fixedVertexSpineRestriction n a).app _ w = v :=
      congrArg (fun f ↦ f.app (op ⦋0⦌) v) s.property
    let e (i : Fin (n + 2)) : X.Edge (a i.castSucc) (a i.succ) :=
      cylinderMappingFiberVertexEquiv _ _ ((Pi.π (spineFactors a) i).app _ v)
    have he : (fun i ↦ HomotopyCategory.homMk (e i)) =
        spineComponentsEquiv n a (π₀.mk v) := by
      funext i
      rw [spineComponentsEquiv_apply, mapπ₀_mk, cylinderMappingFiberComponentsEquiv_mk]
    rw [← he, mapπ₀_mk, cylinderMappingFiberComponentsEquiv_mk]
    let l := cylinderMappingFiberVertexEquiv (a 0) (a (Fin.last (n + 2)))
      ((compositionOfSection n a s).app _ v)
    change HomotopyCategory.homMk l = _
    refine orderedEdge_comp_at (uncurry' (ambientSimplex n a w)) a
      (ambientSimplex_vertex n a w) e (fun i ↦ ?_) l (compositionOfSection_vertex n a s v)
    have h := consecutiveEdge_vertex n a w i
    change (cylinderMappingFiberVertexEquiv (a i.castSucc) (a i.succ)
      ((Pi.π (spineFactors a) i).app _ ((fixedVertexSpineRestriction n a).app _ w))).edge =
        _ at h
    rw [hrecover] at h
    exact h

end LeanFormalizations.Quasicategories.SimplexCoordinate.FixedVertexCore
