module

public import LeanFormalizations.Quasicategories.ConeFibersPushouts
public import LeanFormalizations.Quasicategories.LeftHornOvercategoryRestriction
public import LeanFormalizations.Quasicategories.LeftRightFibrations
public import LeanFormalizations.Quasicategories.FinalObjects
public import LeanFormalizations.Quasicategories.RightMappingSpaces
public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations

import LeanFormalizations.Quasicategories.LeftAnodyneOvercategoryRestriction
import LeanFormalizations.Quasicategories.RightMappingSpaceFinal

/-!
# Postcomposition in right mapping simplicial sets

An extension over an edge restricts to a right mapping simplex at each
endpoint. In a quasicategory, restriction to the first endpoint lifts
against every monomorphism, and restriction to the last endpoint is
a right fibration. A section defines postcomposition by reading off the
last endpoint. At a vertex, the extension is the
actual triangle witnessing composition. See Lurie, *Higher Topos
Theory*, Proposition 1.2.2.3 and §2.1.2.
-/

public section

open CategoryTheory Limits Opposite MorphismProperty
open scoped CategoryTheory.Prod Simplicial

universe u

namespace LeanFormalizations.Quasicategories

noncomputable section

private theorem leftJoinExtensions_transport_app_right {D X : SSet.{u}}
    {p q : D ⟶ X} (h : p = q) {n : SimplexCategoryᵒᵖ} (f : (leftJoinExtensions p).obj n) :
    ((eqToHom (congrArg leftJoinExtensions h)).app n f).right = f.right := by
  subst q
  rfl

/-- Restriction along a composite is the composite of restrictions with its diagram transport. -/
theorem leftJoinExtensionsRestrict_comp {D E K X : SSet.{u}}
    (k : D ⟶ E) (l : E ⟶ K) (p : K ⟶ X) :
    leftJoinExtensionsRestrict (k ≫ l) p =
      leftJoinExtensionsRestrict l p ≫ leftJoinExtensionsRestrict k (l ≫ p) ≫
        eqToHom (congrArg leftJoinExtensions (Category.assoc k l p).symm) := by
  apply SSet.hom_ext
  intro n
  apply ConcreteCategory.hom_ext
  intro f
  apply Under.UnderMorphism.ext
  change simplicialJoinBifunctor.map (𝟙 _ ×ₘ (k ≫ l)) ≫ f.right =
    ((eqToHom (congrArg leftJoinExtensions (Category.assoc k l p).symm)).app n
      ((leftJoinExtensionsRestrict k (l ≫ p)).app n ((leftJoinExtensionsRestrict l p).app n f))).right
  rw [leftJoinExtensions_transport_app_right (Category.assoc k l p).symm]
  let T := SSet.stdSimplex.obj n.unop
  let r : simplicialJoin T K ⟶ X := f.right
  change simplicialJoinBifunctor.map (𝟙 T ×ₘ (k ≫ l)) ≫ r =
    simplicialJoinBifunctor.map (𝟙 T ×ₘ k) ≫ simplicialJoinBifunctor.map (𝟙 T ×ₘ l) ≫ r
  rw [← Category.assoc, ← Functor.map_comp, prod_comp, Category.id_comp]

/-- Restriction along an isomorphism of diagram shapes is an isomorphism. -/
theorem isIso_leftJoinExtensionsRestrict {D E X : SSet.{u}}
    (k : D ⟶ E) [IsIso k] (p : E ⟶ X) :
    IsIso (leftJoinExtensionsRestrict k p) := by
  let appIso (n : SimplexCategoryᵒᵖ) : IsIso ((leftJoinExtensionsRestrict k p).app n) := by
    apply (CategoryTheory.isIso_iff_bijective _).2
    let T := SSet.stdSimplex.obj n.unop
    let kT := simplicialJoinBifunctor.map (𝟙 T ×ₘ k)
    let lT := simplicialJoinBifunctor.map (𝟙 T ×ₘ inv k)
    have hleft : kT ≫ lT = 𝟙 _ := by
      dsimp [kT, lT]
      rw [← Functor.map_comp, prod_comp, Category.id_comp, IsIso.hom_inv_id]
      exact simplicialJoinBifunctor.map_id _
    have hright : lT ≫ kT = 𝟙 _ := by
      dsimp [kT, lT]
      rw [← Functor.map_comp, prod_comp, Category.id_comp, IsIso.inv_hom_id]
      exact simplicialJoinBifunctor.map_id _
    constructor
    · intro a b hab
      apply Under.UnderMorphism.ext
      have eq : kT ≫ a.right = kT ≫ b.right := congrArg (fun g ↦ g.right) hab
      have cancel (r : simplicialJoin T E ⟶ X) : lT ≫ kT ≫ r = r := by
        rw [← Category.assoc, hright, Category.id_comp]
      exact (cancel _).symm.trans ((congrArg (lT ≫ ·) eq).trans (cancel _))
    · intro g
      let r : simplicialJoin T D ⟶ X := g.right
      have hr : simplicialJoinInr T D ≫ r = k ≫ p := Under.w g
      let f : (simplicialJoinUnderRight E).obj T ⟶ Under.mk p :=
        Under.homMk (lT ≫ r) (by
          change simplicialJoinInr T E ≫ lT ≫ r = p
          dsimp only [lT]
          rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc, hr, IsIso.inv_hom_id_assoc])
      refine ⟨f, Under.UnderMorphism.ext ?_⟩
      change kT ≫ lT ≫ r = r
      rw [← Category.assoc, hleft, Category.id_comp]
  exact @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ appIso

private def firstVertexHornIso : (Δ[0] : SSet.{u}) ≅ (Λ[1, 0] : SSet.{u}) := by
  have h : SSet.horn.{u} 1 0 = SSet.stdSimplex.face {1}ᶜ := by
    apply le_antisymm
    · rw [SSet.horn_eq_iSup]
      refine iSup_le fun j ↦ ?_
      have hj : j.val ≠ 0 := j.property
      have eq : j.val = 1 := by
        rcases j with ⟨j, _⟩
        fin_cases j <;> simp_all
      rw [eq]
    · exact SSet.face_le_horn (1 : Fin 2) 0 (by decide)
  exact SSet.stdSimplex.faceSingletonComplIso (1 : Fin 2) ≪≫ SSet.Subcomplex.eqToIso h.symm

private theorem firstVertexHornIso_hom_ι :
    firstVertexHornIso.{u}.hom ≫ (SSet.horn 1 0).ι = SSet.stdSimplex.δ (1 : Fin 2) := by
  dsimp [firstVertexHornIso]
  rw [Category.assoc, SSet.Subcomplex.eqToIso_hom, SSet.Subcomplex.homOfLE_ι,
    SSet.stdSimplex.faceSingletonComplIso_hom_ι]

private theorem rlp_leftJoinExtensionsRestrict_firstVertex {X : SSet.{u}} [X.Quasicategory]
    (p : (Δ[1] : SSet.{u}) ⟶ X) :
    (monomorphisms SSet.{u}).rlp (leftJoinExtensionsRestrict (SSet.stdSimplex.δ (1 : Fin 2)) p) := by
  rw [← firstVertexHornIso_hom_ι, leftJoinExtensionsRestrict_comp]
  have : IsIso (leftJoinExtensionsRestrict firstVertexHornIso.hom ((SSet.horn 1 0).ι ≫ p)) :=
    isIso_leftJoinExtensionsRestrict _ _
  exact (monomorphisms SSet.{u}).rlp.comp_mem _ _
    (rlp_monomorphisms_leftJoinExtensionsRestrict_horn 0 (by decide) p)
    ((monomorphisms SSet.{u}).rlp.comp_mem _ _ (rlp_of_isIso (monomorphisms _) _) (rlp_of_isIso (monomorphisms _) _))

/-- Extensions over an edge with the free simplex constantly at the specified source. -/
@[expose]
def rightMappingSpaceOverEdge {X : SSet.{u}} (x : X _⦋0⦌) {y z : X _⦋0⦌}
    (e : SSet.Edge y z) : SSet.{u} :=
  pullback (leftJoinExtensionsProjection (SSet.yonedaEquiv.symm e.edge))
    (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)

private def restrictOverVertexMap {X : SSet.{u}} {p : (Δ[1] : SSet.{u}) ⟶ X}
    (w : X _⦋0⦌) (i : Fin 2) (h : SSet.stdSimplex.δ i ≫ p = SSet.const w) :
    leftJoinExtensions p ⟶ leftJoinExtensions (SSet.const w : Δ[0] ⟶ X) :=
  leftJoinExtensionsRestrict (SSet.stdSimplex.δ i) p ≫ eqToHom (congrArg leftJoinExtensions h)

private theorem restrictOverVertexMap_projection {X : SSet.{u}} {p : (Δ[1] : SSet.{u}) ⟶ X}
    (w : X _⦋0⦌) (i : Fin 2) (h : SSet.stdSimplex.δ i ≫ p = SSet.const w) :
    restrictOverVertexMap w i h ≫ leftJoinExtensionsProjection (SSet.const w : Δ[0] ⟶ X) =
      leftJoinExtensionsProjection p := by
  rw [restrictOverVertexMap, Category.assoc, leftJoinExtensions_transport_projection h,
    leftJoinExtensionsRestrict_projection]

private def restrictOverVertex {X : SSet.{u}} {p : (Δ[1] : SSet.{u}) ⟶ X}
    (x w : X _⦋0⦌) (i : Fin 2) (h : SSet.stdSimplex.δ i ≫ p = SSet.const w) :
    pullback (leftJoinExtensionsProjection p) (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) ⟶
      rightMappingSpace x w :=
  pullback.lift (pullback.fst _ _ ≫ restrictOverVertexMap w i h)
    (pullback.snd _ _) (by rw [Category.assoc, restrictOverVertexMap_projection w i h, pullback.condition])

private theorem isPullback_restrictOverVertex {X : SSet.{u}} {p : (Δ[1] : SSet.{u}) ⟶ X}
    (x w : X _⦋0⦌) (i : Fin 2) (h : SSet.stdSimplex.δ i ≫ p = SSet.const w) :
    IsPullback
      (pullback.fst (leftJoinExtensionsProjection p) (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X))
      (restrictOverVertex x w i h) (restrictOverVertexMap w i h)
      (pullback.fst (leftJoinExtensionsProjection (SSet.const w : (Δ[0] : SSet.{u}) ⟶ X))
        (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)) := by
  refine IsPullback.of_bot ?_ ?_ (IsPullback.of_hasPullback _ _)
  · have hs : restrictOverVertex x w i h ≫
      pullback.snd (leftJoinExtensionsProjection (SSet.const w : (Δ[0] : SSet.{u}) ⟶ X))
        (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) =
      pullback.snd (leftJoinExtensionsProjection p) (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) :=
      pullback.lift_snd _ _ _
    rw [hs, restrictOverVertexMap_projection w i h]
    exact IsPullback.of_hasPullback _ _
  · exact (pullback.lift_fst _ _ _).symm

/-- Restrict extensions over an edge to its first endpoint. -/
def rightMappingSpaceOverEdgeToSource {X : SSet.{u}} (x : X _⦋0⦌) {y z : X _⦋0⦌}
    (e : SSet.Edge y z) : rightMappingSpaceOverEdge x e ⟶ rightMappingSpace x y :=
  restrictOverVertex x y 1 (e.δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero y))

/-- Restrict extensions over an edge to its last endpoint. -/
def rightMappingSpaceOverEdgeToTarget {X : SSet.{u}} (x : X _⦋0⦌) {y z : X _⦋0⦌}
    (e : SSet.Edge y z) : rightMappingSpaceOverEdge x e ⟶ rightMappingSpace x z :=
  restrictOverVertex x z 0 (e.δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero z))

/-- The last-vertex map is the actual strict cone restriction at the specified source. -/
theorem rightMappingSpaceOverEdgeToTarget_eq_coneFiberRestrictTo {X : SSet.{u}}
    (x : X _⦋0⦌) {y z : X _⦋0⦌} (e : SSet.Edge y z) :
    rightMappingSpaceOverEdgeToTarget x e =
      coneFiberRestrictTo (SSet.stdSimplex.δ (0 : Fin 2))
        (e.δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero z)) x := by
  let h := e.δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero z)
  unfold rightMappingSpaceOverEdgeToTarget restrictOverVertex
  apply pullback.hom_ext
  · rw [coneFiberRestrictTo_fst (SSet.stdSimplex.δ (0 : Fin 2)) h x]
    exact pullback.lift_fst _ _ _
  · rw [coneFiberRestrictTo_snd (SSet.stdSimplex.δ (0 : Fin 2)) h x]
    exact pullback.lift_snd _ _ _

/-- Restriction from the actual edge cone to its first endpoint lifts every monomorphism. -/
theorem rlp_rightMappingSpaceOverEdgeToSource {X : SSet.{u}} [X.Quasicategory]
    (x : X _⦋0⦌) {y z : X _⦋0⦌} (e : SSet.Edge y z) :
    (monomorphisms SSet.{u}).rlp (rightMappingSpaceOverEdgeToSource x e) := by
  let p : (Δ[1] : SSet.{u}) ⟶ X := SSet.yonedaEquiv.symm e.edge
  let h : SSet.stdSimplex.δ (1 : Fin 2) ≫ p = SSet.const y :=
    e.δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero y)
  have hrlp : (monomorphisms SSet.{u}).rlp (restrictOverVertexMap y 1 h) :=
    (monomorphisms SSet.{u}).rlp.comp_mem _ _ (rlp_leftJoinExtensionsRestrict_firstVertex p)
      (rlp_of_isIso (monomorphisms SSet.{u}) _)
  exact (monomorphisms SSet.{u}).rlp.of_isPullback (isPullback_restrictOverVertex x y 1 h) hrlp

/-- Restriction from the actual edge cone to its last vertex is a right fibration. -/
theorem rightFibrations_rightMappingSpaceOverEdgeToTarget {X : SSet.{u}} [X.Quasicategory]
    (x : X _⦋0⦌) {y z : X _⦋0⦌} (e : SSet.Edge y z) :
    rightFibrations (rightMappingSpaceOverEdgeToTarget x e) := by
  let p : (Δ[1] : SSet.{u}) ⟶ X := SSet.yonedaEquiv.symm e.edge
  let h : SSet.stdSimplex.δ (0 : Fin 2) ≫ p = SSet.const z :=
    e.δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero z)
  have hr : rightFibrations (restrictOverVertexMap z 0 h) := by
    change rightFibrations
      (leftJoinExtensionsRestrict (SSet.stdSimplex.δ (0 : Fin 2)) p ≫
        eqToHom (congrArg leftJoinExtensions h))
    exact rightFibrations.comp_mem _ _
      (rightFibrations_leftJoinExtensionsRestrict_of_mono _ p)
      (rlp_of_isIso rightHornInclusions _)
  exact rightFibrations.of_isPullback (isPullback_restrictOverVertex x z 0 h) hr

/-- A fixed-source edge cone with a final first vertex lifts over the terminal
simplicial set against every simplicial monomorphism. -/
theorem rightMappingSpaceOverEdge_terminal_rlp_of_isFinal {X : SSet.{u}} [X.Quasicategory]
    (x : X _⦋0⦌) {y z : X _⦋0⦌} (e : SSet.Edge y z) (hy : IsFinal X y) :
    (monomorphisms SSet.{u}).rlp (terminal.from (rightMappingSpaceOverEdge x e)) := by
  have h : terminal.from (rightMappingSpaceOverEdge x e) =
      rightMappingSpaceOverEdgeToSource x e ≫ terminal.from (rightMappingSpace x y) :=
    terminalIsTerminal.hom_ext _ _
  rw [h]
  have hr : (monomorphisms SSet.{u}).rlp (terminal.from (rightMappingSpace x y)) := by
    rw [SSet.rlp_monomorphisms]
    exact rightMappingSpace_terminal_rlp_of_isFinal x y hy
  exact (monomorphisms SSet.{u}).rlp.comp_mem _ _ (rlp_rightMappingSpaceOverEdgeToSource x e) hr

private theorem rightMappingSpaceOverEdge_sectionExists {X : SSet.{u}} [X.Quasicategory]
    (x : X _⦋0⦌) {y z : X _⦋0⦌} (e : SSet.Edge y z) :
    ∃ s : rightMappingSpace x y ⟶ rightMappingSpaceOverEdge x e,
      s ≫ rightMappingSpaceOverEdgeToSource x e = 𝟙 _ := by
  let Y := rightMappingSpace x y
  let W := rightMappingSpaceOverEdge x e
  let q := rightMappingSpaceOverEdgeToSource x e
  let A : Y.Subcomplex := ⊥
  have hA : Limits.IsInitial (A : SSet.{u}) := SSet.Subcomplex.isInitialBot
  have : HasLiftingProperty A.ι q :=
    rlp_rightMappingSpaceOverEdgeToSource x e _ (show Mono A.ι from inferInstance)
  let sq : CommSq (hA.to W) A.ι q (𝟙 Y) := ⟨hA.hom_ext _ _⟩
  exact ⟨sq.lift, sq.fac_right⟩

/-- A chosen lift extending the simplices of the source mapping space over the edge. -/
def rightMappingSpaceOverEdgeSection {X : SSet.{u}} [X.Quasicategory]
    (x : X _⦋0⦌) {y z : X _⦋0⦌} (e : SSet.Edge y z) :
    rightMappingSpace x y ⟶ rightMappingSpaceOverEdge x e :=
  (rightMappingSpaceOverEdge_sectionExists x e).choose

/-- The chosen extensions restrict to the given simplices at the source of the edge. -/
theorem rightMappingSpaceOverEdgeSection_comp {X : SSet.{u}} [X.Quasicategory]
    (x : X _⦋0⦌) {y z : X _⦋0⦌} (e : SSet.Edge y z) :
    rightMappingSpaceOverEdgeSection x e ≫ rightMappingSpaceOverEdgeToSource x e = 𝟙 _ :=
  (rightMappingSpaceOverEdge_sectionExists x e).choose_spec

/-- Postcomposition is restriction of the chosen extensions to the target of the edge. -/
def rightMappingSpacePostcompose {X : SSet.{u}} [X.Quasicategory]
    (x : X _⦋0⦌) {y z : X _⦋0⦌} (e : SSet.Edge y z) :
    rightMappingSpace x y ⟶ rightMappingSpace x z :=
  rightMappingSpaceOverEdgeSection x e ≫ rightMappingSpaceOverEdgeToTarget x e

private theorem rightMappingSpaceVertexEquiv_edge {X : SSet.{u}} (x w : X _⦋0⦌)
    (s : (rightMappingSpace x w) _⦋0⦌) :
    (rightMappingSpaceVertexEquiv x w s).edge =
      SSet.yonedaEquiv ((simplicialJoinStdIso.{u} 0 0).inv ≫
        ((pullback.fst (leftJoinExtensionsProjection (SSet.const w : Δ[0] ⟶ X))
          (SSet.const x : Δ[0] ⟶ X)).app _ s).right) := by
  let P := (Δ[0] : SSet.{u})
  let p : Under P := Under.mk (SSet.const w)
  let e := (simplicialJoinUnderRightAdjunction P).homEquiv P p
  let f : rightMappingSpace x w ⟶ leftJoinExtensions p.hom :=
    pullback.fst (leftJoinExtensionsProjection p.hom) (SSet.const x : P ⟶ X)
  let a := e.symm (SSet.yonedaEquiv.symm s ≫ f)
  have eq := simplicialJoinUnderRight_homEquiv_app_right a (op ⦋0⦌)
    (SSet.yonedaEquiv (𝟙 P))
  change ((e a).app _ (SSet.yonedaEquiv (𝟙 P))).right = _ at eq
  rw [show e a = SSet.yonedaEquiv.symm s ≫ f from e.apply_symm_apply _] at eq
  change (f.app (op ⦋0⦌) ((SSet.yonedaEquiv.symm s).app _ (SSet.yonedaEquiv (𝟙 P)))).right = _ at eq
  rw [SSet.yonedaEquiv_symm_app_id, Equiv.symm_apply_apply] at eq
  have mapId : simplicialJoinBifunctor.map (𝟙 P ×ₘ 𝟙 P) = 𝟙 _ :=
    simplicialJoinBifunctor.map_id _
  rw [mapId] at eq
  let aMap : simplicialJoin P P ⟶ X := a.right
  let fMap : simplicialJoin P P ⟶ X := (f.app (op ⦋0⦌) s).right
  change fMap = 𝟙 _ ≫ aMap at eq
  rw [Category.id_comp] at eq
  change SSet.yonedaEquiv ((simplicialJoinStdIso.{u} 0 0).inv ≫ aMap) =
    SSet.yonedaEquiv ((simplicialJoinStdIso.{u} 0 0).inv ≫ fMap)
  rw [eq]

private theorem restrictOverVertex_vertex {X : SSet.{u}} {p : (Δ[1] : SSet.{u}) ⟶ X}
    (x w : X _⦋0⦌) (i : Fin 2) (h : SSet.stdSimplex.δ i ≫ p = SSet.const w)
    (s : (pullback (leftJoinExtensionsProjection p) (SSet.const x : Δ[0] ⟶ X)) _⦋0⦌) :
    (rightMappingSpaceVertexEquiv x w ((restrictOverVertex x w i h).app _ s)).edge =
      SSet.yonedaEquiv ((simplicialJoinStdIso.{u} 0 0).inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.stdSimplex.δ i) ≫
        ((pullback.fst (leftJoinExtensionsProjection p) (SSet.const x : Δ[0] ⟶ X)).app _ s).right) := by
  rw [rightMappingSpaceVertexEquiv_edge]
  let f : rightMappingSpace x w ⟶ leftJoinExtensions (SSet.const w : Δ[0] ⟶ X) :=
    pullback.fst (leftJoinExtensionsProjection (SSet.const w : Δ[0] ⟶ X))
      (SSet.const x : Δ[0] ⟶ X)
  have proj : restrictOverVertex x w i h ≫ f =
      pullback.fst (leftJoinExtensionsProjection p) (SSet.const x : Δ[0] ⟶ X) ≫
        restrictOverVertexMap w i h := pullback.lift_fst _ _ _
  change SSet.yonedaEquiv ((simplicialJoinStdIso.{u} 0 0).inv ≫
    (((restrictOverVertex x w i h) ≫ f).app _ s).right) = _
  rw [proj]
  change SSet.yonedaEquiv ((simplicialJoinStdIso.{u} 0 0).inv ≫
    ((eqToHom (congrArg leftJoinExtensions h)).app _ ((leftJoinExtensionsRestrict
      (SSet.stdSimplex.δ i) p).app _ ((pullback.fst (leftJoinExtensionsProjection p)
      (SSet.const x : Δ[0] ⟶ X)).app _ s))).right) = _
  rw [leftJoinExtensions_transport_app_right h]
  rfl

private theorem pointJoinEdge_delta (i : Fin 2) :
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.stdSimplex.δ i) ≫
        (simplicialJoinStdIso.{u} 0 1).hom =
      (simplicialJoinStdIso.{u} 0 0).hom ≫ SSet.stdSimplex.δ i.succ := by
  have hId : SSet.stdSimplex.{u}.map (𝟙 ⦋0⦌) = 𝟙 Δ[0] := SSet.stdSimplex.map_id _
  rw [← hId, CosimplicialObject.δ, simplicialJoinStdIso_naturality]
  congr 1
  apply congrArg SSet.stdSimplex.map
  ext k : 3
  fin_cases i <;> fin_cases k <;> decide

private theorem pointJoinEdge_opposite :
    simplicialJoinInr (Δ[0] : SSet.{u}) Δ[1] ≫ (simplicialJoinStdIso.{u} 0 1).hom =
      SSet.stdSimplex.δ (0 : Fin 3) := by
  rw [simplicialJoinStdIso_inr, CosimplicialObject.δ]
  apply congrArg SSet.stdSimplex.map
  ext k : 3
  fin_cases k <;> decide

/-- An extension over the edge at a vertex is an actual composition triangle
with the two endpoint edges obtained by restriction. -/
def rightMappingSpaceOverEdgeTriangle {X : SSet.{u}}
    (x : X _⦋0⦌) {y z : X _⦋0⦌} (e : SSet.Edge y z) (s : (rightMappingSpaceOverEdge x e) _⦋0⦌) :
    SSet.Edge.CompStruct
      (rightMappingSpaceVertexEquiv x y ((rightMappingSpaceOverEdgeToSource x e).app _ s))
      e
      (rightMappingSpaceVertexEquiv x z ((rightMappingSpaceOverEdgeToTarget x e).app _ s)) := by
  let p : (Δ[1] : SSet.{u}) ⟶ X := SSet.yonedaEquiv.symm e.edge
  let f := pullback.fst (leftJoinExtensionsProjection p) (SSet.const x : Δ[0] ⟶ X)
  let a := f.app (op ⦋0⦌) s
  let r : simplicialJoin (Δ[0] : SSet.{u}) Δ[1] ⟶ X := a.right
  let j := simplicialJoinStdIso.{u} 0 1
  let j₀ := simplicialJoinStdIso.{u} 0 0
  have edge (i : Fin 2) :
      SSet.stdSimplex.δ i.succ ≫ j.inv = j₀.inv ≫
        simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.stdSimplex.δ i) := by
    apply (cancel_mono j.hom).1
    rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.assoc,
      pointJoinEdge_delta, ← Category.assoc, Iso.inv_hom_id, Category.id_comp]
  refine SSet.Edge.CompStruct.mk (SSet.yonedaEquiv (j.inv ≫ r)) ?_ ?_ ?_
  · rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
    change SSet.yonedaEquiv ((SSet.stdSimplex.δ (1 : Fin 2).succ ≫ j.inv) ≫ r) = _
    rw [edge, Category.assoc]
    exact (restrictOverVertex_vertex x y 1
      (e.δ_one_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero y)) s).symm
  · have base : SSet.stdSimplex.δ (0 : Fin 3) ≫ j.inv = simplicialJoinInr (Δ[0] : SSet.{u}) Δ[1] := by
      rw [← pointJoinEdge_opposite, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    have hr : simplicialJoinInr (Δ[0] : SSet.{u}) Δ[1] ≫ r = p := Under.w a
    rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc, base, hr]
    exact SSet.yonedaEquiv.apply_symm_apply e.edge
  · rw [← SSet.stdSimplex.yonedaEquiv_δ_comp, ← Category.assoc]
    change SSet.yonedaEquiv ((SSet.stdSimplex.δ (0 : Fin 2).succ ≫ j.inv) ≫ r) = _
    rw [edge, Category.assoc]
    exact (restrictOverVertex_vertex x z 0
      (e.δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero z)) s).symm


/-- A specified composition triangle gives a vertex of the actual edge cone fiber
whose last-vertex restriction is the specified composite. -/
theorem exists_rightMappingSpaceOverEdge_vertex_of_triangle {X : SSet.{u}}
    {x y z : X _⦋0⦌} {u : SSet.Edge x y} {v : SSet.Edge y z} {e : SSet.Edge x z}
    (τ : SSet.Edge.CompStruct u v e) :
    ∃ s : (rightMappingSpaceOverEdge x v) _⦋0⦌,
      rightMappingSpaceVertexEquiv x z ((rightMappingSpaceOverEdgeToTarget x v).app _ s) = e := by
  let p : (Δ[1] : SSet.{u}) ⟶ X := SSet.yonedaEquiv.symm v.edge
  let T : SSet.{u} := Δ[0]
  let j := simplicialJoinStdIso.{u} 0 1
  let d := SSet.yonedaEquiv.symm τ.simplex
  let r := j.hom ≫ d
  have h₀ : simplicialJoinInr (Δ[0] : SSet.{u}) Δ[1] ≫ r = p := by
    rw [show r = j.hom ≫ d from rfl, ← Category.assoc, pointJoinEdge_opposite]
    apply SSet.yonedaEquiv.injective
    rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
    exact τ.d₀.trans (Equiv.apply_symm_apply _ _).symm
  let a := (leftJoinExtensionsSimplexEquiv p ⦋0⦌).symm ⟨r, h₀⟩
  have ha : (leftJoinExtensionsProjection p).app (op ⦋0⦌) a = x := by
    change SSet.yonedaEquiv (simplicialJoinInl Δ[0] Δ[1] ≫ r) = x
    have h₁ : simplicialJoinInl (Δ[0] : SSet.{u}) Δ[1] ≫ j.hom =
        SSet.stdSimplex.δ (1 : Fin 2) ≫ SSet.stdSimplex.δ (2 : Fin 3) := by
      dsimp [j]
      rw [simplicialJoinStdIso_inl, CosimplicialObject.δ, CosimplicialObject.δ, ← Functor.map_comp]
      apply congrArg SSet.stdSimplex.{u}.map
      decide
    rw [show r = j.hom ≫ d from rfl, ← Category.assoc, h₁, Category.assoc,
      SSet.stdSimplex.yonedaEquiv_δ_comp, SSet.stdSimplex.yonedaEquiv_δ_comp,
      Equiv.apply_symm_apply, τ.d₂]
    exact u.src_eq
  let f := SSet.yonedaEquiv.symm a
  have hc : f ≫ leftJoinExtensionsProjection p = 𝟙 T ≫ SSet.const x := by
    apply SSet.yonedaEquiv.injective
    rw [Category.id_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply,
      SSet.yonedaEquiv_const, ha]
  let l : T ⟶ rightMappingSpaceOverEdge x v := pullback.lift f (𝟙 T) hc
  let s := SSet.yonedaEquiv l
  have hp : (pullback.fst (leftJoinExtensionsProjection p) (SSet.const x : T ⟶ X)).app (op ⦋0⦌) s = a := by
    change (pullback.fst (leftJoinExtensionsProjection p) (SSet.const x : T ⟶ X)).app
      (op ⦋0⦌) (SSet.yonedaEquiv l) = a
    rw [← SSet.yonedaEquiv_comp]
    change SSet.yonedaEquiv (l ≫ pullback.fst (leftJoinExtensionsProjection p)
      (SSet.const x : T ⟶ X)) = a
    exact (congrArg SSet.yonedaEquiv (pullback.lift_fst _ _ hc)).trans (Equiv.apply_symm_apply _ _)
  refine ⟨s, SSet.Edge.ext ?_⟩
  change (rightMappingSpaceVertexEquiv x z ((restrictOverVertex x z (0 : Fin 2)
    (v.δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero z))).app _ s)).edge = e.edge
  rw [restrictOverVertex_vertex (p := p) x z 0
    (v.δ_zero_yonedaEquiv_symm.trans (SSet.yonedaEquiv_symm_zero z)) s, hp]
  change SSet.yonedaEquiv ((simplicialJoinStdIso.{u} 0 0).inv ≫
    simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ SSet.stdSimplex.δ (0 : Fin 2)) ≫
    j.hom ≫ d) = _
  rw [← Category.assoc _ j.hom d, pointJoinEdge_delta]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
  exact τ.d₁

/-- At vertices the postcomposition map returns the long edge of the
chosen composition triangle. -/
def rightMappingSpacePostcompose_triangle {X : SSet.{u}} [X.Quasicategory]
    (x : X _⦋0⦌) {y z : X _⦋0⦌} (e : SSet.Edge y z) (s : (rightMappingSpace x y) _⦋0⦌) :
    SSet.Edge.CompStruct (rightMappingSpaceVertexEquiv x y s) e
      (rightMappingSpaceVertexEquiv x z ((rightMappingSpacePostcompose x e).app _ s)) := by
  have eq : (rightMappingSpaceOverEdgeToSource x e).app _ ((rightMappingSpaceOverEdgeSection x e).app _ s) = s :=
    ConcreteCategory.congr_hom (congr_app (rightMappingSpaceOverEdgeSection_comp x e) (op ⦋0⦌)) s
  change SSet.Edge.CompStruct (rightMappingSpaceVertexEquiv x y s) e
    (rightMappingSpaceVertexEquiv x z ((rightMappingSpaceOverEdgeToTarget x e).app _
      ((rightMappingSpaceOverEdgeSection x e).app _ s)))
  simpa only [eq] using rightMappingSpaceOverEdgeTriangle x e
    ((rightMappingSpaceOverEdgeSection x e).app _ s)

end

end LeanFormalizations.Quasicategories
