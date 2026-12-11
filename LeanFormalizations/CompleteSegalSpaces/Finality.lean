module

public import LeanFormalizations.CompleteSegalSpaces.Basic
public import LeanFormalizations.CompleteSegalSpaces.CoherentNerveMappingSpaces
public import LeanFormalizations.CompleteSegalSpaces.RowZeroAdjunction
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# Ordered mapping spaces in complete Segal spaces

The mapping space from `x` to `y` is the fiber of the horizontal
degree-one matching map. Its source is face one and its target is
face zero, as in Rezk's *A model for the homotopy theory of homotopy
theory*, §5.1. Reedy fibrancy makes the strict fiber a Kan model.

The constant-finality predicate is the analytic target for
`is-final-constant-is-final` in `rzk-formalizations`.
To use the Kan-fiber theorem for that predicate, the ambient
functor object needs its own Reedy fibrancy proof.
-/

@[expose] public section

open CategoryTheory Limits Opposite HomotopicalAlgebra MonoidalCategory MonoidalClosed MorphismProperty
open SSet.modelCategoryQuillen
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.CompleteSegalSpaces

/-- A vertex of the object space, at horizontal and vertical degree zero. -/
abbrev Vertex (X : BisimplicialSet.{u}) := (X.obj (op ⦋0⦌)) _⦋0⦌

private theorem boundary_one_apply_eq (d : SimplexCategoryᵒᵖ)
    (a : (∂Δ[1] : SSet.{u}).obj d) (i j : Fin (d.unop.len + 1)) :
    SSet.stdSimplex.asOrderHom a.val i = SSet.stdSimplex.asOrderHom a.val j := by
  by_contra h
  apply a.property
  intro v
  by_cases hEq : SSet.stdSimplex.asOrderHom a.val i = v
  · exact ⟨i, hEq⟩
  · refine ⟨j, ?_⟩
    omega

/-- Map the two vertices of the horizontal boundary to `x` and `y`,
extending each by its degeneracies. -/
def orderedBoundaryMap {T : SSet.{u}} (x y : T _⦋0⦌) :
    (∂Δ[1] : SSet.{u}) ⟶ T where
  app d := ↾fun a ↦
    (SSet.const (X := (∂Δ[1] : SSet.{u}))
      (if SSet.stdSimplex.asOrderHom a.val 0 = 0 then x else y)).app d a
  naturality d e θ := by
    apply ConcreteCategory.hom_ext
    intro a
    have hvalue :
        SSet.stdSimplex.asOrderHom (((∂Δ[1] : SSet.{u}).map θ a).val) 0 =
          SSet.stdSimplex.asOrderHom a.val 0 :=
      boundary_one_apply_eq d a (θ.unop.toOrderHom 0) 0
    change (SSet.const (if
      SSet.stdSimplex.asOrderHom (((∂Δ[1] : SSet.{u}).map θ a).val) 0 = 0 then x else y)).app e
        ((∂Δ[1] : SSet.{u}).map θ a) =
      T.map θ ((SSet.const (if SSet.stdSimplex.asOrderHom a.val 0 = 0 then x else y)).app d a)
    rw [hvalue]
    exact (SSet.const (if SSet.stdSimplex.asOrderHom a.val 0 = 0 then x else y)
      (X := (∂Δ[1] : SSet.{u}))).naturality_apply θ a

private theorem orderedBoundaryMap_face {T : SSet.{u}} (x y : T _⦋0⦌) (i : Fin 2) :
    SSet.boundary.ι i ≫ orderedBoundaryMap x y =
      SSet.const (if (SimplexCategory.δ i).toOrderHom 0 = 0 then x else y) := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro a
  have h₀ : SSet.stdSimplex.asOrderHom a 0 = 0 := by
    apply Fin.ext
    omega
  have h : SSet.stdSimplex.asOrderHom ((SSet.boundary.ι i).app d a).val 0 =
      (SimplexCategory.δ i).toOrderHom 0 :=
    congrArg (SimplexCategory.δ i).toOrderHom h₀
  change (SSet.const (if SSet.stdSimplex.asOrderHom ((SSet.boundary.ι i).app d a).val 0 = 0
    then x else y)).app d ((SSet.boundary.ι i).app d a) = _
  rw [h]
  rfl

@[simp]
theorem orderedBoundaryMap_source {T : SSet.{u}} (x y : T _⦋0⦌) :
    SSet.boundary.ι (1 : Fin 2) ≫ orderedBoundaryMap x y = SSet.const x := by
  have h : (SimplexCategory.δ (1 : Fin 2)).toOrderHom 0 = 0 := rfl
  rw [orderedBoundaryMap_face, ite_eq_left h]

@[simp]
theorem orderedBoundaryMap_target {T : SSet.{u}} (x y : T _⦋0⦌) :
    SSet.boundary.ι (0 : Fin 2) ≫ orderedBoundaryMap x y = SSet.const y := by
  have h : (SimplexCategory.δ (0 : Fin 2)).toOrderHom 0 ≠ 0 := by decide
  rw [orderedBoundaryMap_face, ite_eq_right h]

private theorem orderedBoundaryMap_comp {T U : SSet.{u}} (x y : T _⦋0⦌) (f : T ⟶ U) :
    orderedBoundaryMap x y ≫ f = orderedBoundaryMap (f.app _ x) (f.app _ y) := by
  apply SSet.boundary.hom_ext
  intro i
  fin_cases i <;> rw [← Category.assoc] <;> simp

/-- The point of the horizontal matching object with source `x` and target `y`. -/
def orderedBoundaryPoint (X : BisimplicialSet.{u}) (x y : Vertex X) :
    (Δ[0] : SSet.{u}) ⟶ matchingObject X 1 where
  app d := ↾fun a ↦ orderedBoundaryMap ((SSet.const x).app d a) ((SSet.const y).app d a)
  naturality d e θ := by
    apply ConcreteCategory.hom_ext
    intro a
    change orderedBoundaryMap ((SSet.const x).app e ((Δ[0] : SSet.{u}).map θ a))
        ((SSet.const y).app e ((Δ[0] : SSet.{u}).map θ a)) =
      orderedBoundaryMap ((SSet.const x).app d a) ((SSet.const y).app d a) ≫
        Functor.whiskerLeft X (SSet.evaluation.map θ)
    rw [orderedBoundaryMap_comp]
    rw [(SSet.const (X := (Δ[0] : SSet.{u})) x).naturality_apply θ a,
      (SSet.const (X := (Δ[0] : SSet.{u})) y).naturality_apply θ a]
    rfl

private theorem matchingMap_face (X : BisimplicialSet.{u}) (d : SimplexCategoryᵒᵖ)
    (s : (X.obj (op ⦋1⦌)).obj d) (i : Fin 2) :
    SSet.yonedaEquiv (SSet.boundary.ι i ≫ (matchingMap X 1).app d s) =
      (X.map (SimplexCategory.δ i).op).app d s := by
  have h : (matchingMap X 1).app d s =
      (SSet.boundary 1).ι ≫ (SSet.yonedaEquiv (X := horizontalColumn X d)).symm s := rfl
  rw [h, ← Category.assoc, SSet.boundary.ι_ι, SSet.stdSimplex.yonedaEquiv_δ_comp,
    Equiv.apply_symm_apply]
  rfl

/-- Matching at an ordered pair requires face one to be the source and face zero
to be the target, in each vertical degree. -/
theorem matchingMap_eq_orderedBoundaryPoint_iff (X : BisimplicialSet.{u}) (x y : Vertex X)
    (d : SimplexCategoryᵒᵖ) (s : (X.obj (op ⦋1⦌)).obj d) (a : (Δ[0] : SSet.{u}).obj d) :
    (matchingMap X 1).app d s = (orderedBoundaryPoint X x y).app d a ↔
      (X.map (SimplexCategory.δ (1 : Fin 2)).op).app d s = (SSet.const x).app d a ∧
      (X.map (SimplexCategory.δ (0 : Fin 2)).op).app d s = (SSet.const y).app d a := by
  change (matchingMap X 1).app d s =
    orderedBoundaryMap ((SSet.const x).app d a) ((SSet.const y).app d a) ↔ _
  constructor
  · intro h
    constructor
    · rw [← matchingMap_face X d s 1, h, orderedBoundaryMap_source, SSet.yonedaEquiv_const]
    · rw [← matchingMap_face X d s 0, h, orderedBoundaryMap_target, SSet.yonedaEquiv_const]
  · intro ⟨hs, ht⟩
    apply SSet.boundary.hom_ext
    intro i
    apply SSet.yonedaEquiv.injective
    fin_cases i
    · change SSet.yonedaEquiv (SSet.boundary.ι (0 : Fin 2) ≫ (matchingMap X 1).app d s) =
        SSet.yonedaEquiv (SSet.boundary.ι (0 : Fin 2) ≫ orderedBoundaryMap _ _)
      rwa [matchingMap_face, orderedBoundaryMap_target, SSet.yonedaEquiv_const]
    · change SSet.yonedaEquiv (SSet.boundary.ι (1 : Fin 2) ≫ (matchingMap X 1).app d s) =
        SSet.yonedaEquiv (SSet.boundary.ι (1 : Fin 2) ≫ orderedBoundaryMap _ _)
      rwa [matchingMap_face, orderedBoundaryMap_source, SSet.yonedaEquiv_const]

/-- The actual strict fiber of the Reedy matching map at the ordered endpoints. -/
noncomputable abbrev orderedMappingSpace (X : BisimplicialSet.{u}) (x y : Vertex X) : SSet.{u} :=
  pullback (matchingMap X 1) (orderedBoundaryPoint X x y)

/-- In each vertical degree the fiber consists of the edges with the specified source and target. -/
noncomputable def orderedMappingSpaceObjEquiv (X : BisimplicialSet.{u}) (x y : Vertex X)
    (d : SimplexCategoryᵒᵖ) (a : (Δ[0] : SSet.{u}).obj d) :
    (orderedMappingSpace X x y).obj d ≃
      {s : (X.obj (op ⦋1⦌)).obj d //
        (X.map (SimplexCategory.δ (1 : Fin 2)).op).app d s = (SSet.const x).app d a ∧
        (X.map (SimplexCategory.δ (0 : Fin 2)).op).app d s = (SSet.const y).app d a} := by
  let F := SSet.evaluation.obj d
  let p := matchingMap X 1
  let b := orderedBoundaryPoint X x y
  let hT := SSet.stdSimplex.isTerminalObj₀.isTerminalObj F (Δ[0] : SSet.{u})
  letI : Unique (F.obj (Δ[0] : SSet.{u})) := Types.isTerminalEquivUnique _ hT
  let e := PreservesPullback.iso F p b ≪≫ Types.pullbackIsoPullback (F.map p) (F.map b)
  let hMatch (s : (X.obj (op ⦋1⦌)).obj d) :=
    matchingMap_eq_orderedBoundaryPoint_iff X x y d s a
  refine e.toEquiv.trans
    { toFun := fun q => ⟨q.val.1, (hMatch q.val.1).mp ?_⟩
      invFun := fun s => ⟨⟨s.val, a⟩, (hMatch s.val).mpr s.property⟩
      left_inv := fun q => Subtype.ext (Prod.ext rfl (Subsingleton.elim _ _))
      right_inv := fun _ => rfl }
  have h := q.property
  change p.app d q.val.1 = b.app d q.val.2 at h
  rw [Subsingleton.elim q.val.2 a] at h
  exact h

/-- Reedy fibrancy makes the ordered mapping space a Kan complex. -/
theorem kanComplex_orderedMappingSpace {X : BisimplicialSet.{u}} (hX : IsReedyFibrant X)
    (x y : Vertex X) : SSet.KanComplex (orderedMappingSpace X x y) := by
  let p := matchingMap X 1
  let b := orderedBoundaryPoint X x y
  have hp := (SSet.modelCategoryQuillen.fibration_iff p).mp (hX 1)
  have hpb := (J.rlp).of_isPullback (IsPullback.of_hasPullback p b) hp
  exact (isFibrant_iff_of_isTerminal (pullback.snd p b) SSet.stdSimplex.isTerminalObj₀).2
    ((SSet.modelCategoryQuillen.fibration_iff (pullback.snd p b)).2 hpb)

/-- Contractibility in the Kan model, expressed by boundary lifting for the terminal map. -/
def IsContractible (T : SSet.{u}) : Prop :=
  I.rlp (SSet.stdSimplex.isTerminalObj₀.from T)

/-- A final vertex has contractible incoming mapping spaces. -/
def IsFinalVertex (X : BisimplicialSet.{u}) (z : Vertex X) : Prop :=
  ∀ x : Vertex X, IsContractible (orderedMappingSpace X x z)

/-- An initial vertex has contractible outgoing mapping spaces. -/
def IsInitialVertex (X : BisimplicialSet.{u}) (z : Vertex X) : Prop :=
  ∀ x : Vertex X, IsContractible (orderedMappingSpace X z x)

/-- The point object with both simplicial directions terminal. -/
abbrev vertexObject : BisimplicialSet.{u} := verticallyDiscrete.obj (Δ[0] : SSet.{u})

/-- The point object is terminal in simplicial spaces. -/
noncomputable def vertexObjectIsTerminal : IsTerminal vertexObject.{u} :=
  IsTerminal.isTerminalObj verticallyDiscrete _ SSet.stdSimplex.isTerminalObj₀

/-- A vertex classifies a unique map from the point object. -/
def vertexMapEquiv (X : BisimplicialSet.{u}) : (vertexObject ⟶ X) ≃ Vertex X :=
  (verticallyDiscreteAdjRowZero.homEquiv _ X).trans SSet.yonedaEquiv

/-- Evaluating a map out of the point at its unique vertex recovers the classified vertex. -/
theorem vertexMapEquiv_eq_app (X : BisimplicialSet.{u}) (f : vertexObject ⟶ X)
    (a : (Δ[0] : SSet.{u}) _⦋0⦌) :
    vertexMapEquiv X f = (f.app (op ⦋0⦌)).app (op ⦋0⦌) a := by
  let hT := SSet.stdSimplex.isTerminalObj₀.{u}.isTerminalObj
    (SSet.evaluation.obj (op ⦋0⦌)) (Δ[0] : SSet.{u})
  let : Unique ((Δ[0] : SSet.{u}) _⦋0⦌) := Types.isTerminalEquivUnique _ hT
  have ha : a = SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})) := Subsingleton.elim _ _
  subst a
  change SSet.yonedaEquiv ((verticallyDiscreteAdjRowZero.homEquiv _ X) f) =
    (rowZero.map f).app _ (SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u})))
  rw [Adjunction.homEquiv_apply]
  have hUnit : verticallyDiscreteAdjRowZero.unit.app (Δ[0] : SSet.{u}) = 𝟙 (Δ[0] : SSet.{u}) :=
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  rw [hUnit]
  exact SSet.yonedaEquiv_comp _ _

/-- The actual constant map of complete Segal spaces at `z`. -/
noncomputable def constantMap (Y X : CompleteSegalSpace.{u}) (z : Vertex X.obj) : Y ⟶ X :=
  ⟨vertexObjectIsTerminal.from Y.obj ≫ (vertexMapEquiv X.obj).symm z⟩

/-- The constant map takes every vertex to its specified value. -/
theorem constantMap_vertex (Y X : CompleteSegalSpace.{u}) (z : Vertex X.obj) (y : Vertex Y.obj) :
    (((constantMap Y X z).hom.app (op ⦋0⦌)).app (op ⦋0⦌)) y = z := by
  let p := vertexObjectIsTerminal.from Y.obj
  let v := (vertexMapEquiv X.obj).symm z
  change (v.app (op ⦋0⦌)).app (op ⦋0⦌) ((p.app (op ⦋0⦌)).app (op ⦋0⦌) y) = z
  rw [← vertexMapEquiv_eq_app, Equiv.apply_symm_apply]

/-- The ambient internal hom is the functor object under consideration. -/
noncomputable abbrev functorObject (Y X : CompleteSegalSpace.{u}) : BisimplicialSet.{u} :=
  (ihom Y.obj).obj X.obj

/-- The point of the functor object represented by the constant map. -/
noncomputable def constantFunctorVertex (Y X : CompleteSegalSpace.{u}) (z : Vertex X.obj) :
    Vertex (functorObject Y X) :=
  vertexMapEquiv _ (curry (CartesianMonoidalCategory.fst Y.obj vertexObject ≫ (constantMap Y X z).hom))

/-- Uncurrying the point of the functor object evaluates to the constant map. -/
theorem uncurry_constantFunctorVertex (Y X : CompleteSegalSpace.{u}) (z : Vertex X.obj) :
    uncurry ((vertexMapEquiv (functorObject Y X)).symm (constantFunctorVertex Y X z)) =
      CartesianMonoidalCategory.fst Y.obj vertexObject ≫ (constantMap Y X z).hom := by
  simp [constantFunctorVertex]

/-- The analytic target for constant finality. In a Reedy-fibrant functor object
these are the contractible Kan models of the incoming mapping spaces. -/
def IsFinalConstant (Y X : CompleteSegalSpace.{u}) (z : Vertex X.obj) : Prop :=
  IsFinalVertex (functorObject Y X) (constantFunctorVertex Y X z)

private abbrev walkingArrow : BisimplicialSet.{u} := verticallyDiscrete.obj (Δ[1] : SSet.{u})

private noncomputable abbrev walkingVertex (i : Fin 2) : Vertex walkingArrow.{u} :=
  SSet.stdSimplex.obj₀Equiv.symm i

private noncomputable def walkingMappingSpaceObjEquiv (i j : Fin 2) (d : SimplexCategoryᵒᵖ) :
    (orderedMappingSpace walkingArrow.{u} (walkingVertex.{u} i) (walkingVertex.{u} j)).obj d ≃ PLift (i ≤ j) := by
  let a : (Δ[0] : SSet.{u}).obj d :=
    SSet.stdSimplex.objEquiv.symm (SimplexCategory.const d.unop ⦋0⦌ 0)
  let e := orderedMappingSpaceObjEquiv walkingArrow.{u} (walkingVertex.{u} i) (walkingVertex.{u} j) d a
  let edgeEq (s : (Δ[1] : SSet.{u}) _⦋1⦌) (k : Fin 2) :
      SSet.stdSimplex.obj₀Equiv.{u}
        ((walkingArrow.{u}.map (SimplexCategory.δ k).op).app d s) =
      SSet.stdSimplex.asOrderHom s ((SimplexCategory.δ k).toOrderHom 0) := rfl
  refine e.trans
    { toFun := fun s => ⟨?_⟩
      invFun := fun h => ?_
      left_inv := fun s => ?_
      right_inv := fun _ => Subsingleton.elim _ _ }
  · have hs := congrArg SSet.stdSimplex.obj₀Equiv.{u} s.property.1
    have ht := congrArg SSet.stdSimplex.obj₀Equiv.{u} s.property.2
    change _ = SSet.stdSimplex.obj₀Equiv.{u} (walkingVertex.{u} i) at hs
    change _ = SSet.stdSimplex.obj₀Equiv.{u} (walkingVertex.{u} j) at ht
    rw [edgeEq, Equiv.apply_symm_apply] at hs ht
    change SSet.stdSimplex.asOrderHom s.val 0 = i at hs
    change SSet.stdSimplex.asOrderHom s.val 1 = j at ht
    calc
      i = SSet.stdSimplex.asOrderHom s.val 0 := hs.symm
      _ ≤ SSet.stdSimplex.asOrderHom s.val 1 := (SSet.stdSimplex.asOrderHom s.val).monotone (by decide)
      _ = j := ht
  · let f : Fin 2 →o Fin 2 :=
      ⟨fun k => if k = 0 then i else j, by
        intro k l hkl
        fin_cases k <;> fin_cases l
        · exact le_rfl
        · exact h.down
        · exact ((by decide : ¬ (1 : Fin 2) ≤ 0) hkl).elim
        · exact le_rfl⟩
    refine ⟨SSet.stdSimplex.objMk f, ?_, ?_⟩
    · apply SSet.stdSimplex.obj₀Equiv.{u}.injective
      change _ = SSet.stdSimplex.obj₀Equiv.{u} (walkingVertex.{u} i)
      rw [edgeEq, Equiv.apply_symm_apply]
      rfl
    · apply SSet.stdSimplex.obj₀Equiv.{u}.injective
      change _ = SSet.stdSimplex.obj₀Equiv.{u} (walkingVertex.{u} j)
      rw [edgeEq, Equiv.apply_symm_apply]
      rfl
  · apply Subtype.ext
    apply SSet.stdSimplex.objEquiv.injective
    apply SimplexCategory.Hom.ext
    ext k
    fin_cases k
    · have h : i = SSet.stdSimplex.asOrderHom s.val 0 :=
        (congrArg SSet.stdSimplex.obj₀Equiv.{u} s.property.1).symm
      simp only [SSet.stdSimplex.objMk, Equiv.apply_symm_apply]
      change i.val = (SSet.stdSimplex.asOrderHom s.val 0).val
      exact congrArg Fin.val h
    · have h : j = SSet.stdSimplex.asOrderHom s.val 1 :=
        (congrArg SSet.stdSimplex.obj₀Equiv.{u} s.property.2).symm
      simp only [SSet.stdSimplex.objMk, Equiv.apply_symm_apply]
      change j.val = (SSet.stdSimplex.asOrderHom s.val 1).val
      exact congrArg Fin.val h

/-- A mapping space in the walking arrow is contractible exactly when the
ordered endpoints support an arrow. -/
private theorem walkingMappingSpace_isContractible_iff (i j : Fin 2) :
    IsContractible (orderedMappingSpace walkingArrow.{u} (walkingVertex i) (walkingVertex j)) ↔
      i ≤ j := by
  let T := orderedMappingSpace walkingArrow.{u} (walkingVertex i) (walkingVertex j)
  let p := SSet.stdSimplex.isTerminalObj₀.from T
  constructor
  · intro h
    let e : (Δ[0] : SSet.{u}) ⟶ T :=
      let sq : CommSq (initialBoundaryZero.to T) (SSet.boundary 0).ι p (𝟙 _) :=
        ⟨initialBoundaryZero.hom_ext _ _⟩
      letI := h (SSet.boundary 0).ι (boundary_ι_mem_I 0)
      sq.lift
    exact (walkingMappingSpaceObjEquiv i j (op ⦋0⦌) (SSet.yonedaEquiv e)).down
  · intro h
    have hp : IsIso p := by
      apply (NatTrans.isIso_iff_isIso_app p).mpr
      intro d
      apply (isIso_iff_bijective (p.app d)).mpr
      let hUnique : Unique (PLift (i ≤ j)) := ⟨⟨⟨h⟩⟩, fun _ => Subsingleton.elim _ _⟩
      let : Unique (T.obj d) := (walkingMappingSpaceObjEquiv i j d).uniqueCongr.symm hUnique
      let : Unique ((Δ[0] : SSet.{u}).obj d) :=
        Types.isTerminalEquivUnique _
          (SSet.stdSimplex.isTerminalObj₀.{u}.isTerminalObj (SSet.evaluation.obj d) (Δ[0] : SSet.{u}))
      exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun a => ⟨default, Subsingleton.elim _ _⟩⟩
    exact rlp_of_isIso I p

-- The only final endpoint is 1 and the only initial endpoint is 0.
example :
    IsFinalVertex walkingArrow.{0} (walkingVertex 1) ∧
      ¬ IsFinalVertex walkingArrow.{0} (walkingVertex 0) ∧
      IsInitialVertex walkingArrow.{0} (walkingVertex 0) ∧
      ¬ IsInitialVertex walkingArrow.{0} (walkingVertex 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective x
    exact (walkingMappingSpace_isContractible_iff i 1).mpr (Fin.le_last i)
  · intro h
    exact (by decide : ¬ (1 : Fin 2) ≤ 0)
      ((walkingMappingSpace_isContractible_iff 1 0).mp (h (walkingVertex 1)))
  · intro x
    obtain ⟨i, rfl⟩ := SSet.stdSimplex.obj₀Equiv.symm.surjective x
    exact (walkingMappingSpace_isContractible_iff 0 i).mpr (Fin.zero_le i)
  · intro h
    exact (by decide : ¬ (1 : Fin 2) ≤ 0)
      ((walkingMappingSpace_isContractible_iff 1 0).mp (h (walkingVertex 0)))

end LeanFormalizations.CompleteSegalSpaces
