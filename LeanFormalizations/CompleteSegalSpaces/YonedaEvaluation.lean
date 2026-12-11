module

public import LeanFormalizations.CompleteSegalSpaces.Finality
public import LeanFormalizations.CompleteSegalSpaces.HorizontalRestrictionTranspose
public import LeanFormalizations.CompleteSegalSpaces.RelativeHorizontalRestriction
public import LeanFormalizations.CompleteSegalSpaces.SegalCotensor
public import LeanFormalizations.Quasicategories.JoinExtensionsAdjunction
public import LeanFormalizations.Quasicategories.PointUndercategoryInitial
public import LeanFormalizations.Quasicategories.PrefixPointJoinHornPushout
public import LeanFormalizations.Quasicategories.StandardSimplexInitialEdgeFace

import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
import Mathlib.CategoryTheory.Limits.Yoneda

/-!
# The covariant representable of a simplicial space

The representable of a vertex is the columnwise point undercategory.
Joining the vertex with a horizontal simplex gives the extra initial
vertex of a simplex in the representable. Its projection forgets
that first vertex.

The Reedy comparison is computed by adjoining the full base simplex
to the joined boundary. The left-fibration comparison uses the
initial edge and the face opposite the initial vertex.

In the Reedy slice, the vertical mapping space computes the derived
mapping space from a Reedy-cofibrant object to a relative Reedy
fibration. The family correspondence below identifies the simplices
of that mapping space, and the evaluation map restricts to the
identity inside the strict Kan vertex fiber. This is the analytic map
for the covariant Yoneda comparison.

See [Rasekh, *Yoneda Lemma for Simplicial Spaces*](https://arxiv.org/abs/1711.03160).
-/

@[expose] public section

open CategoryTheory Functor Limits Opposite HomotopicalAlgebra MorphismProperty
open CategoryTheory MonoidalCategory MonoidalClosed
open scoped Simplicial CategoryTheory.Prod SSet.modelCategoryQuillen
open SSet.modelCategoryQuillen
open LeanFormalizations.Quasicategories

universe u

namespace LeanFormalizations.CompleteSegalSpaces

/-- A vertex extended by vertical degeneracies to the indicated column. -/
def vertexInColumn (X : BisimplicialSet.{u}) (a : Vertex X) (d : SimplexCategoryᵒᵖ) :
    (horizontalColumn X d) _⦋0⦌ :=
  (X.obj (op ⦋0⦌)).map (SimplexCategory.isTerminalZero.from d.unop).op a

@[simp]
theorem vertexInColumn_zero (X : BisimplicialSet.{u}) (a : Vertex X) :
    vertexInColumn X a (op ⦋0⦌) = a := by
  unfold vertexInColumn
  rw [SimplexCategory.isTerminalZero.from_self]
  simp

/-- Vertical simplicial maps carry the extended vertex to the next extended vertex. -/
theorem vertexInColumn_natural (X : BisimplicialSet.{u}) (a : Vertex X)
    {d e : SimplexCategoryᵒᵖ} (θ : d ⟶ e) :
    (((transposeSimplicialSpace X).map θ).app (op ⦋0⦌)) (vertexInColumn X a d) =
      vertexInColumn X a e := by
  let A := X.obj (op ⦋0⦌)
  let v (d : SimplexCategoryᵒᵖ) := (SimplexCategory.isTerminalZero.from d.unop).op
  change A.map θ (A.map (v d) a) = A.map (v e) a
  have h : v d ≫ θ = v e := congrArg Quiver.Hom.op (SimplexCategory.isTerminalZero.hom_ext _ _)
  rw [← CategoryTheory.comp_apply, ← Functor.map_comp, h]

/-- The columns of a simplicial space, pointed by the vertical degeneracies of a vertex. -/
def pointedColumns (X : BisimplicialSet.{u}) (a : Vertex X) :
    SimplexCategoryᵒᵖ ⥤ Under (Δ[0] : SSet.{u}) where
  obj d := Under.mk (SSet.const (vertexInColumn X a d))
  map {d e} θ := Under.homMk ((transposeSimplicialSpace X).map θ) (by
    change (SSet.const (vertexInColumn X a d)) ≫ (transposeSimplicialSpace X).map θ =
      SSet.const (vertexInColumn X a e)
    rw [SSet.const_comp, vertexInColumn_natural])
  map_id d := Under.UnderMorphism.ext ((transposeSimplicialSpace X).map_id d)
  map_comp θ ψ := Under.UnderMorphism.ext ((transposeSimplicialSpace X).map_comp θ ψ)

/-- The representable simplicial space with source fixed at a vertex. -/
noncomputable def covariantRepresentable (X : BisimplicialSet.{u}) (a : Vertex X) :
    BisimplicialSet.{u} :=
  transposeSimplicialSpace (pointedColumns X a ⋙ joinExtensionsArrow Δ[0] ⋙ Arrow.leftFunc)

/-- Columnwise restriction of a join extension to the free simplex. -/
noncomputable def covariantRepresentableColumnProjection (X : BisimplicialSet.{u}) (a : Vertex X) :
    pointedColumns X a ⋙ joinExtensionsArrow Δ[0] ⋙ Arrow.leftFunc ⟶
      transposeSimplicialSpace X where
  app d := by
    change joinExtensions (SSet.const (vertexInColumn X a d) : (Δ[0] : SSet.{u}) ⟶ _) ⟶
      horizontalColumn X d
    exact joinExtensionsProjection (SSet.const (vertexInColumn X a d))
  naturality _ _ θ := ((joinExtensionsArrow Δ[0]).map ((pointedColumns X a).map θ)).w

/-- Projection of the covariant representable forgets the initial vertex. -/
noncomputable def covariantRepresentableProjection (X : BisimplicialSet.{u}) (a : Vertex X) :
    covariantRepresentable X a ⟶ X :=
  horizontalColumnFunctors.flip.map (covariantRepresentableColumnProjection X a)

/-- The identity simplex of the representable is the degeneracy of its selected vertex. -/
noncomputable def covariantRepresentableIdentity (X : BisimplicialSet.{u}) (a : Vertex X) :
    Vertex (covariantRepresentable X a) := by
  change (joinExtensions (SSet.const (vertexInColumn X a (op ⦋0⦌)) :
    (Δ[0] : SSet.{u}) ⟶ _)) _⦋0⦌
  exact pointUndercategoryIdentity (vertexInColumn X a (op ⦋0⦌))

/-- The identity simplex projects to the selected vertex. -/
@[simp]
theorem covariantRepresentableProjection_identity (X : BisimplicialSet.{u}) (a : Vertex X) :
    ((covariantRepresentableProjection X a).app (op ⦋0⦌)).app (op ⦋0⦌)
      (covariantRepresentableIdentity X a) = a := by
  change (joinExtensionsProjection (SSet.const (vertexInColumn X a (op ⦋0⦌)))).app (op ⦋0⦌)
    (pointUndercategoryIdentity _) = a
  rw [joinExtensionsProjection_app_identity, vertexInColumn_zero]

/-- A horizontal family in the representable is a family of extensions of the
specified vertex along the corresponding join inclusion. -/
noncomputable def covariantRepresentableWeightedEquiv (X : BisimplicialSet.{u}) (a : Vertex X)
    (K : SSet.{u}) (d : SimplexCategoryᵒᵖ) :
    (horizontalWeightedLimit (covariantRepresentable X a) K).obj d ≃
      ((simplicialJoinUnderLeft (Δ[0] : SSet.{u})).obj K ⟶ (pointedColumns X a).obj d) := by
  change (K ⟶ (joinExtensionsArrow Δ[0] ⋙ Arrow.leftFunc).obj ((pointedColumns X a).obj d)) ≃ _
  exact ((simplicialJoinUnderLeftAdjunction Δ[0]).homEquiv K ((pointedColumns X a).obj d)).symm

/-- Restriction of a horizontal family acts by its joined restriction under this equivalence. -/
theorem covariantRepresentableWeightedEquiv_restrict (X : BisimplicialSet.{u}) (a : Vertex X)
    {K L : SSet.{u}} (i : K ⟶ L) (d : SimplexCategoryᵒᵖ)
    (s : (horizontalWeightedLimit (covariantRepresentable X a) L).obj d) :
    covariantRepresentableWeightedEquiv X a K d
      ((horizontalRestriction (covariantRepresentable X a) i).app d s) =
      (simplicialJoinUnderLeft (Δ[0] : SSet.{u})).map i ≫
        covariantRepresentableWeightedEquiv X a L d s := by
  exact (simplicialJoinUnderLeftAdjunction (Δ[0] : SSet.{u})).homEquiv_naturality_left_symm i s

/-- At a vertical simplicial operator, a join extension is postcomposed
with the pointed column map. -/
theorem covariantRepresentableWeightedEquiv_map (X : BisimplicialSet.{u}) (a : Vertex X)
    (K : SSet.{u}) {d e : SimplexCategoryᵒᵖ} (θ : d ⟶ e)
    (s : (horizontalWeightedLimit (covariantRepresentable X a) K).obj d) :
    covariantRepresentableWeightedEquiv X a K e
      ((horizontalWeightedLimit (covariantRepresentable X a) K).map θ s) =
      covariantRepresentableWeightedEquiv X a K d s ≫ (pointedColumns X a).map θ := by
  let J := simplicialJoinUnderLeftAdjunction (Δ[0] : SSet.{u})
  let t : K ⟶ (joinExtensionsArrow Δ[0] ⋙ Arrow.leftFunc).obj ((pointedColumns X a).obj d) := s
  let f := (pointedColumns X a).map θ
  change (J.homEquiv K ((pointedColumns X a).obj e)).symm
      (t ≫ (joinExtensionsArrow Δ[0] ⋙ Arrow.leftFunc).map f) =
      (J.homEquiv K ((pointedColumns X a).obj d)).symm t ≫ f
  exact J.homEquiv_naturality_right_symm t f

/-- View a family in the representable as a family in the original space
indexed by the join with the fixed initial vertex. -/
noncomputable def covariantRepresentableJoinMap (X : BisimplicialSet.{u}) (a : Vertex X) (K : SSet.{u}) :
    horizontalWeightedLimit (covariantRepresentable X a) K ⟶
      horizontalWeightedLimit X (simplicialJoin (Δ[0] : SSet.{u}) K) where
  app d := ↾fun s => (covariantRepresentableWeightedEquiv X a K d s).right
  naturality d e θ := by
    apply ConcreteCategory.hom_ext
    intro s
    have h := congrArg Under.Hom.right (covariantRepresentableWeightedEquiv_map X a K θ s)
    exact h

/-- Joining the horizontal weight preserves the restriction of a family. -/
@[reassoc]
theorem covariantRepresentableJoinMap_restrict (X : BisimplicialSet.{u}) (a : Vertex X)
    {K L : SSet.{u}} (i : K ⟶ L) :
    horizontalRestriction (covariantRepresentable X a) i ≫ covariantRepresentableJoinMap X a K =
      covariantRepresentableJoinMap X a L ≫
        horizontalRestriction X ((simplicialJoinUnderLeft (Δ[0] : SSet.{u})).map i).right := by
  ext d s
  exact congrArg Under.Hom.right (covariantRepresentableWeightedEquiv_restrict X a i d s)

/-- The projection of a horizontal family is restriction to the free factor of the join. -/
theorem covariantRepresentableWeightedEquiv_projection (X : BisimplicialSet.{u}) (a : Vertex X)
    (K : SSet.{u}) (d : SimplexCategoryᵒᵖ)
    (s : (horizontalWeightedLimit (covariantRepresentable X a) K).obj d) :
    (horizontalWeightedLimitMap (covariantRepresentableProjection X a) K).app d s =
      simplicialJoinInr (Δ[0] : SSet.{u}) K ≫
        (covariantRepresentableWeightedEquiv X a K d s).right := by
  let p := (pointedColumns X a).obj d
  let e := (simplicialJoinUnderLeftAdjunction (Δ[0] : SSet.{u})).homEquiv K p
  let t : K ⟶ (joinExtensionsArrow Δ[0] ⋙ Arrow.leftFunc).obj p := s
  change t ≫ joinExtensionsProjection p.hom =
    simplicialJoinInr Δ[0] K ≫ (e.symm t).right
  calc
    _ = e (e.symm t) ≫ joinExtensionsProjection p.hom :=
      congrArg (· ≫ joinExtensionsProjection p.hom) (e.apply_symm_apply t).symm
    _ = _ := simplicialJoinUnderLeft_homEquiv_projection (e.symm t)

/-- The actual projection of a joined family is its restriction to the free factor. -/
@[reassoc]
theorem covariantRepresentableJoinMap_projection (X : BisimplicialSet.{u}) (a : Vertex X) (K : SSet.{u}) :
    covariantRepresentableJoinMap X a K ≫ horizontalRestriction X (simplicialJoinInr Δ[0] K) =
      horizontalWeightedLimitMap (covariantRepresentableProjection X a) K := by
  ext d s
  exact (covariantRepresentableWeightedEquiv_projection X a K d s).symm

/-- The selected vertex as a point of the horizontal vertex-weighted limit. -/
def vertexWeightedPoint (X : BisimplicialSet.{u}) (a : Vertex X) :
    (Δ[0] : SSet.{u}) ⟶ horizontalWeightedLimit X Δ[0] where
  app d := ↾fun _ => SSet.const (vertexInColumn X a d)
  naturality d e θ := by
    apply ConcreteCategory.hom_ext
    intro s
    change SSet.const (vertexInColumn X a e) =
      SSet.const (vertexInColumn X a d) ≫ (transposeSimplicialSpace X).map θ
    rw [SSet.const_comp, vertexInColumn_natural]

@[reassoc]
theorem covariantRepresentableJoinMap_vertex (X : BisimplicialSet.{u}) (a : Vertex X) (K : SSet.{u}) :
    covariantRepresentableJoinMap X a K ≫ horizontalRestriction X (simplicialJoinInl Δ[0] K) =
    SSet.stdSimplex.isTerminalObj₀.from _ ≫ vertexWeightedPoint X a := by
  ext d s
  exact Under.w (covariantRepresentableWeightedEquiv X a K d s)

instance covariantRepresentableJoinMap_mono (X : BisimplicialSet.{u}) (a : Vertex X) (K : SSet.{u}) :
    Mono (covariantRepresentableJoinMap X a K) := by
  apply (NatTrans.mono_iff_mono_app _).2
  intro d
  apply (mono_iff_injective _).2
  intro s t h
  exact (covariantRepresentableWeightedEquiv X a K d).injective (Under.UnderMorphism.ext h)

private noncomputable def liftJoinMap {X : BisimplicialSet.{u}} {a : Vertex X} {K T : SSet.{u}}
    (f : T ⟶ horizontalWeightedLimit X (simplicialJoin (Δ[0] : SSet.{u}) K))
    (h : f ≫ horizontalRestriction X (simplicialJoinInl Δ[0] K) =
      SSet.stdSimplex.isTerminalObj₀.from T ≫ vertexWeightedPoint X a) :
    T ⟶ horizontalWeightedLimit (covariantRepresentable X a) K := by
  let g (d : SimplexCategoryᵒᵖ) (t : T.obj d) :
      (simplicialJoinUnderLeft (Δ[0] : SSet.{u})).obj K ⟶ (pointedColumns X a).obj d :=
    Under.homMk (f.app d t) (ConcreteCategory.congr_hom (NatTrans.congr_app h d) t)
  refine { app := fun d ↦ ↾fun t => (covariantRepresentableWeightedEquiv X a K d).symm (g d t)
           naturality := ?_ }
  intro d e θ
  apply ConcreteCategory.hom_ext
  intro t
  apply (covariantRepresentableWeightedEquiv X a K e).injective
  change (covariantRepresentableWeightedEquiv X a K e)
      ((covariantRepresentableWeightedEquiv X a K e).symm (g e (T.map θ t))) =
    (covariantRepresentableWeightedEquiv X a K e)
      ((horizontalWeightedLimit (covariantRepresentable X a) K).map θ
      ((covariantRepresentableWeightedEquiv X a K d).symm (g d t)))
  rw [covariantRepresentableWeightedEquiv_map, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  apply Under.UnderMorphism.ext
  exact f.naturality_apply θ t

private theorem liftJoinMap_comp {X : BisimplicialSet.{u}} {a : Vertex X} {K T : SSet.{u}}
    (f : T ⟶ horizontalWeightedLimit X (simplicialJoin (Δ[0] : SSet.{u}) K))
    (h : f ≫ horizontalRestriction X (simplicialJoinInl Δ[0] K) =
      SSet.stdSimplex.isTerminalObj₀.from T ≫ vertexWeightedPoint X a) :
    liftJoinMap f h ≫ covariantRepresentableJoinMap X a K = f := by
  ext d t
  let g : (simplicialJoinUnderLeft (Δ[0] : SSet.{u})).obj K ⟶ (pointedColumns X a).obj d :=
    Under.homMk (f.app d t) (ConcreteCategory.congr_hom (NatTrans.congr_app h d) t)
  let e := covariantRepresentableWeightedEquiv X a K d
  exact congrArg Under.Hom.right (e.apply_symm_apply g)

/-- A representable weighted family is the strict fiber over the chosen
initial vertex of the joined family. -/
theorem isPullback_covariantRepresentableJoinMap (X : BisimplicialSet.{u}) (a : Vertex X) (K : SSet.{u}) :
    IsPullback (covariantRepresentableJoinMap X a K) (SSet.stdSimplex.isTerminalObj₀.from _)
      (horizontalRestriction X (simplicialJoinInl Δ[0] K)) (vertexWeightedPoint X a) := by
  let w := covariantRepresentableJoinMap_vertex X a K
  apply IsPullback.of_isLimit' ⟨w⟩
  refine PullbackCone.IsLimit.mk w (fun cone => liftJoinMap cone.fst ?_) ?_ ?_ ?_
  · rw [← SSet.stdSimplex.isTerminalObj₀.hom_ext cone.snd
      (SSet.stdSimplex.isTerminalObj₀.from cone.pt)]
    exact cone.condition
  · intro cone
    exact liftJoinMap_comp _ _
  · intro cone
    exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  · intro cone l h₁ _
    apply (cancel_mono (covariantRepresentableJoinMap X a K)).mp
    rw [h₁, liftJoinMap_comp]

/-- Restriction along a composite is reverse composition of the restrictions. -/
theorem horizontalRestriction_comp (X : BisimplicialSet.{u}) {K L M : SSet.{u}}
    (f : K ⟶ L) (g : L ⟶ M) :
    horizontalRestriction X (f ≫ g) = horizontalRestriction X g ≫ horizontalRestriction X f := by
  ext d s
  exact Category.assoc _ _ _

private def horizontalWeightFunctor (X : BisimplicialSet.{u}) : SSet.{u}ᵒᵖ ⥤ SSet.{u} where
  obj K := horizontalWeightedLimit X K.unop
  map f := horizontalRestriction X f.unop
  map_id K := by
    ext d s
    exact Category.id_comp _
  map_comp f g := horizontalRestriction_comp X g.unop f.unop

private instance horizontalWeightFunctor_preservesLimitsOfShape (X : BisimplicialSet.{u})
    (J : Type) [Category* J] [HasLimitsOfShape J (Type u)] :
    PreservesLimitsOfShape J (horizontalWeightFunctor X) := by
  apply preservesLimitsOfShape_of_evaluation
  intro d
  change PreservesLimitsOfShape J (yoneda.obj (horizontalColumn X d))
  infer_instance

/-- Restricting a horizontal pushout of weights yields a pullback of the
corresponding spaces of families. -/
theorem isPullback_horizontalRestriction_of_isPushout (X : BisimplicialSet.{u})
    {K L M N : SSet.{u}} {f : K ⟶ L} {g : K ⟶ M} {p : L ⟶ N} {q : M ⟶ N}
    (h : IsPushout f g p q) :
    IsPullback (horizontalRestriction X p) (horizontalRestriction X q)
      (horizontalRestriction X f) (horizontalRestriction X g) :=
  (horizontalWeightFunctor X).map_isPullback h.op.flip

set_option backward.isDefEq.respectTransparency false in
/-- The relative restriction for a representable is a base change of ordinary
restriction along the comparison from the joined boundary and full base. -/
theorem exists_isPullback_covariantRepresentable_relativeRestriction
    (X : BisimplicialSet.{u}) (a : Vertex X) {K L P : SSet.{u}} (i : K ⟶ L)
    (p : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ P) (q : L ⟶ P)
    (c : P ⟶ simplicialJoin (Δ[0] : SSet.{u}) L)
    (po : IsPushout (simplicialJoinInr Δ[0] K) i p q)
    (hp : p ≫ c = ((simplicialJoinUnderLeft (Δ[0] : SSet.{u})).map i).right)
    (hq : q ≫ c = simplicialJoinInr Δ[0] L) :
    ∃ m : relativeHorizontalRestrictionTarget (covariantRepresentableProjection X a) i ⟶
        horizontalWeightedLimit X P,
      IsPullback (covariantRepresentableJoinMap X a L)
        (relativeHorizontalRestriction (covariantRepresentableProjection X a) i)
        (horizontalRestriction X c) m := by
  let f := covariantRepresentableProjection X a
  let ji : simplicialJoin (Δ[0] : SSet.{u}) K ⟶ simplicialJoin (Δ[0] : SSet.{u}) L :=
    ((simplicialJoinUnderLeft Δ[0]).map i).right
  change p ≫ c = ji at hp
  let J₀ := covariantRepresentableJoinMap X a K
  let J₁ := covariantRepresentableJoinMap X a L
  let T := relativeHorizontalRestrictionTarget f i
  let r := relativeHorizontalRestriction f i
  let d₀ := pullback.fst (horizontalWeightedLimitMap f K) (horizontalRestriction X i)
  let d₁ := pullback.snd (horizontalWeightedLimitMap f K) (horizontalRestriction X i)
  let hP := isPullback_horizontalRestriction_of_isPushout X po
  have hAgree : (d₀ ≫ J₀) ≫ horizontalRestriction X (simplicialJoinInr Δ[0] K) =
      d₁ ≫ horizontalRestriction X i := by
    rw [Category.assoc, covariantRepresentableJoinMap_projection]
    exact pullback.condition
  let m : T ⟶ horizontalWeightedLimit X P := hP.lift (d₀ ≫ J₀) d₁ hAgree
  have hm₀ : m ≫ horizontalRestriction X p = d₀ ≫ J₀ := hP.lift_fst _ _ _
  have hm₁ : m ≫ horizontalRestriction X q = d₁ := hP.lift_snd _ _ _
  have hOuter : IsPullback (m ≫ horizontalRestriction X q) d₀
      (horizontalRestriction X i) (J₀ ≫ horizontalRestriction X (simplicialJoinInr Δ[0] K)) := by
    rw [hm₁, covariantRepresentableJoinMap_projection]
    exact (IsPullback.of_hasPullback (horizontalWeightedLimitMap f K) (horizontalRestriction X i)).flip
  have hMiddle : IsPullback m d₀ (horizontalRestriction X p) J₀ :=
    hOuter.of_right hm₀ hP.flip
  have hBottom := hMiddle.paste_vert (isPullback_covariantRepresentableJoinMap X a K)
  have hUnder : simplicialJoinInl (Δ[0] : SSet.{u}) K ≫ ji = simplicialJoinInl Δ[0] L :=
    Under.w ((simplicialJoinUnderLeft (Δ[0] : SSet.{u})).map i)
  have hComposed :
      horizontalRestriction X c ≫
        (horizontalRestriction X p ≫ horizontalRestriction X (simplicialJoinInl Δ[0] K)) =
      horizontalRestriction X (simplicialJoinInl Δ[0] L) := by
    rw [← Category.assoc, ← horizontalRestriction_comp, hp, ← horizontalRestriction_comp, hUnder]
  have hJoin : horizontalRestriction (covariantRepresentable X a) i ≫ J₀ =
      J₁ ≫ horizontalRestriction X ji :=
    covariantRepresentableJoinMap_restrict X a i
  have hProjection : J₁ ≫ horizontalRestriction X (simplicialJoinInr Δ[0] L) =
      horizontalWeightedLimitMap f L :=
    covariantRepresentableJoinMap_projection X a L
  have hTop : J₁ ≫ horizontalRestriction X c = r ≫ m := by
    apply hP.hom_ext
    · rw [Category.assoc, ← horizontalRestriction_comp, hp, ← hJoin,
        Category.assoc, hm₀, ← Category.assoc]
      exact congrArg (· ≫ J₀) (relativeHorizontalRestriction_fst f i).symm
    · rw [Category.assoc, ← horizontalRestriction_comp, hq, hProjection,
        Category.assoc, hm₁]
      exact (relativeHorizontalRestriction_snd f i).symm
  refine ⟨m, IsPullback.of_bot ?_ hTop hBottom⟩
  rw [hComposed, SSet.stdSimplex.isTerminalObj₀.hom_ext
    (r ≫ (d₀ ≫ SSet.stdSimplex.isTerminalObj₀.from _)) (SSet.stdSimplex.isTerminalObj₀.from _)]
  exact isPullback_covariantRepresentableJoinMap X a L

/-- The projection from a point representable of a Reedy-fibrant simplicial
space is a relative Reedy fibration. -/
theorem isReedyFibration_covariantRepresentableProjection {X : BisimplicialSet.{u}}
    (hX : IsReedyFibrant X) (a : Vertex X) :
    IsReedyFibration (covariantRepresentableProjection X a) := by
  apply (isReedyFibration_iff_relativeHorizontalRestriction_boundary _).2
  intro n
  let i := (SSet.boundary.{u} n).ι
  let p := prefixPointJoinBoundaryToBoundary.{u} n
  let q := SSet.boundary.ι.{u} (0 : Fin (n + 2))
  let e := prefixPointJoinStdIso.{u} n
  let c := (SSet.boundary (n + 1)).ι ≫ e.inv
  have hp : p ≫ c = ((simplicialJoinUnderLeft (Δ[0] : SSet.{u})).map i).right := by
    dsimp only [p, c, e]
    rw [← Category.assoc, prefixPointJoinBoundaryToBoundary_ι, Category.assoc,
      Iso.hom_inv_id, Category.comp_id]
    rfl
  have hq : q ≫ c = simplicialJoinInr (Δ[0] : SSet.{u}) Δ[n] := by
    apply (cancel_mono e.hom).mp
    simp only [q, c, e, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      SSet.boundary.ι_ι, prefixPointJoinStdIso_base]
  obtain ⟨m, h⟩ := exists_isPullback_covariantRepresentable_relativeRestriction X a i p q c
    (prefixPointJoinBoundary_isPushout n) hp hq
  let : Mono c := mono_comp _ _
  apply (SSet.modelCategoryQuillen.fibration_iff _).2
  exact (J.rlp).of_isPullback h
    ((SSet.modelCategoryQuillen.fibration_iff _).1 (horizontalRestriction_fibration_of_isReedyFibrant hX c))

/-- Inclusion of the initial vertex of the horizontal standard simplex. -/
abbrev horizontalInitialVertex (n : ℕ) : (Δ[0] : SSet.{u}) ⟶ Δ[n] :=
  SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0)

/-- A Reedy left fibration has trivial Kan initial-vertex comparisons
in every horizontal degree. -/
def IsReedyLeftFibration {E X : BisimplicialSet.{u}} (f : E ⟶ X) : Prop :=
  IsReedyFibration f ∧ ∀ n, (monomorphisms SSet.{u}).rlp
    (relativeHorizontalRestriction f (horizontalInitialVertex n))

/-- For a Segal space, the covariant representable has the required
initial-vertex lifting property. -/
theorem isReedyLeftFibration_covariantRepresentableProjection {X : BisimplicialSet.{u}}
    (hX : IsSegalSpace X) (a : Vertex X) :
    IsReedyLeftFibration (covariantRepresentableProjection X a) := by
  refine ⟨isReedyFibration_covariantRepresentableProjection hX.1 a, ?_⟩
  intro n
  let i := horizontalInitialVertex.{u} n
  let j := SSet.stdSimplex.δ.{u} (0 : Fin 2)
  let e := prefixPointJoinStdIso.{u} n
  let e₀ := prefixPointJoinStdIso.{u} 0
  let p := e₀.hom ≫ pushout.inl j i
  let q := pushout.inr j i
  let c := initialEdgeFaceComparison.{u} n ≫ e.inv
  have po : IsPushout (simplicialJoinInr (Δ[0] : SSet.{u}) Δ[0]) i p q := by
    refine (IsPushout.of_hasPushout j i).of_iso
      (Iso.refl _) e₀.symm (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_
    · change SSet.stdSimplex.δ (0 : Fin 2) ≫ (prefixPointJoinStdIso.{u} 0).inv =
        𝟙 _ ≫ simplicialJoinInr Δ[0] Δ[0]
      rw [Category.id_comp, ← prefixPointJoinStdIso_base, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    · simp
    · simp [p]
    · simp [q]
  have hp : p ≫ c = ((simplicialJoinUnderLeft (Δ[0] : SSet.{u})).map i).right := by
    apply (cancel_mono e.hom).mp
    change (e₀.hom ≫ pushout.inl j i) ≫
        (initialEdgeFaceComparison n ≫ e.inv) ≫ e.hom =
      simplicialJoinBifunctor.map (𝟙 Δ[0] ×ₘ i) ≫ e.hom
    simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have hEdge : pushout.inl j i ≫ initialEdgeFaceComparison n =
        SSet.stdSimplex.map (SimplexCategory.mkOfLe (0 : Fin (n + 2)) 1 (Fin.zero_le _)) :=
      initialEdgeFaceComparison_inl n
    rw [hEdge]
    exact (prefixPointJoinStdIso_map_initialVertex n).symm
  have hq : q ≫ c = simplicialJoinInr (Δ[0] : SSet.{u}) Δ[n] := by
    apply (cancel_mono e.hom).mp
    simp only [q, c, e, Category.assoc, Iso.inv_hom_id, Category.comp_id, prefixPointJoinStdIso_base]
    exact initialEdgeFaceComparison_inr n
  obtain ⟨m, h⟩ := exists_isPullback_covariantRepresentable_relativeRestriction X a i p q c po hp hq
  have hc : SSet.innerAnodyneExtensions c :=
    SSet.innerAnodyneExtensions.comp_mem _ _ (innerAnodyneExtensions_initialEdgeFaceComparison n)
      (SSet.innerAnodyneExtensions.of_isIso _)
  exact (monomorphisms SSet.{u}).rlp.of_isPullback h
    (horizontalRestriction_rlp_monomorphisms_of_innerAnodyne hX hc)

/-- The vertical simplicial mapping object. Its vertical parameters live in the
horizontal zero level of the ambient internal hom. -/
noncomputable abbrev verticalMappingObject (A E : BisimplicialSet.{u}) : SSet.{u} :=
  ((ihom A).obj E).obj (op ⦋0⦌)

/-- A standard vertical point identifies with the horizontal zero level of
the terminal bisimplicial point. -/
noncomputable def verticalPointIso : (Δ[0] : SSet.{u}) ≅ vertexObject.obj (op ⦋0⦌) :=
  SSet.stdSimplex.isTerminalObj₀.uniqueUpToIso
    (vertexObjectIsTerminal.isTerminalObj ((evaluation SimplexCategoryᵒᵖ SSet.{u}).obj (op ⦋0⦌)) _)

/-- A bisimplicial point restricts to a point of the object space. -/
noncomputable def verticalPoint {X : BisimplicialSet.{u}} (f : vertexObject ⟶ X) :
    (Δ[0] : SSet.{u}) ⟶ X.obj (op ⦋0⦌) :=
  verticalPointIso.hom ≫ f.app (op ⦋0⦌)

@[reassoc]
theorem verticalPoint_comp {X Y : BisimplicialSet.{u}} (f : vertexObject ⟶ X) (g : X ⟶ Y) :
    verticalPoint f ≫ g.app (op ⦋0⦌) = verticalPoint (f ≫ g) := by
  simp only [verticalPoint, NatTrans.comp_app, Category.assoc]

/-- The map from the point that specifies the constant family of a diagram. -/
noncomputable def diagramMapPoint {A X : BisimplicialSet.{u}} (f : A ⟶ X) :
    vertexObject ⟶ (ihom A).obj X :=
  MonoidalClosed.curry (CartesianMonoidalCategory.fst A vertexObject ≫ f)

@[reassoc]
theorem diagramMapPoint_postcompose {A E X : BisimplicialSet.{u}} (f : A ⟶ E) (p : E ⟶ X) :
    diagramMapPoint f ≫ (ihom A).map p = diagramMapPoint (f ≫ p) := by
  unfold diagramMapPoint
  rw [← curry_natural_right, Category.assoc]

/-- The fixed base diagram as a point of the vertical simplicial mapping object. -/
noncomputable abbrev verticalDiagramPoint {A X : BisimplicialSet.{u}} (f : A ⟶ X) :
    (Δ[0] : SSet.{u}) ⟶ verticalMappingObject A X :=
  verticalPoint (diagramMapPoint f)

/-- The vertical mapping space over a fixed diagram is the actual fiber
of postcomposition at that diagram. -/
noncomputable abbrev verticalSliceMappingSpace {A E X : BisimplicialSet.{u}}
    (p : E ⟶ X) (f : A ⟶ X) : SSet.{u} :=
  pullback (((ihom A).map p).app (op ⦋0⦌)) (verticalDiagramPoint f)

/-- A vertical simplicial parameter, constant in the horizontal direction. -/
abbrev verticalParameter (K : SSet.{u}) : BisimplicialSet.{u} :=
  transposeSimplicialSpace (verticallyDiscrete.obj K)

/-- A map from a vertical parameter is a map into the horizontal object level. -/
def verticalParameterHomEquiv (K : SSet.{u}) (U : BisimplicialSet.{u}) :
    (verticalParameter K ⟶ U) ≃ (K ⟶ U.obj (op ⦋0⦌)) where
  toFun f := (verticallyDiscreteAdjRowZero.homEquiv K (transposeSimplicialSpace U))
    (horizontalColumnFunctors.flip.map f)
  invFun f := horizontalColumnFunctors.flip.map
    ((verticallyDiscreteAdjRowZero.homEquiv K (transposeSimplicialSpace U)).symm f)
  left_inv f := by
    change horizontalColumnFunctors.flip.map
      ((verticallyDiscreteAdjRowZero.homEquiv K (transposeSimplicialSpace U)).symm
        ((verticallyDiscreteAdjRowZero.homEquiv K (transposeSimplicialSpace U))
          (horizontalColumnFunctors.flip.map f))) = f
    rw [Equiv.symm_apply_apply]
    rfl
  right_inv f := Equiv.apply_symm_apply
    (verticallyDiscreteAdjRowZero.homEquiv K (transposeSimplicialSpace U)) f

private theorem verticalParameterHomEquiv_postcompose
    {K : SSet.{u}} {T U : BisimplicialSet.{u}} (f : verticalParameter K ⟶ T) (g : T ⟶ U) :
    verticalParameterHomEquiv K U (f ≫ g) =
      verticalParameterHomEquiv K T f ≫ g.app (op ⦋0⦌) := by
  exact verticallyDiscreteAdjRowZero.homEquiv_naturality_right
    (horizontalColumnFunctors.flip.map f) (horizontalColumnFunctors.flip.map g)

/-- A vertical family of maps uncurries to a map out of the product with the
vertical parameter. -/
noncomputable def verticalMappingFamilyEquiv (A E : BisimplicialSet.{u}) (K : SSet.{u}) :
    (K ⟶ verticalMappingObject A E) ≃ (A ⊗ verticalParameter K ⟶ E) :=
  (verticalParameterHomEquiv K ((ihom A).obj E)).symm.trans
    ((ihom.adjunction A).homEquiv (verticalParameter K) E).symm

/-- The mapping-family correspondence commutes with postcomposition. -/
theorem verticalMappingFamilyEquiv_postcompose {A E X : BisimplicialSet.{u}}
    (p : E ⟶ X) (K : SSet.{u}) (g : K ⟶ verticalMappingObject A E) :
    verticalMappingFamilyEquiv A X K (g ≫ ((ihom A).map p).app (op ⦋0⦌)) =
      verticalMappingFamilyEquiv A E K g ≫ p := by
  let t := (verticalParameterHomEquiv K ((ihom A).obj E)).symm g
  have h : (verticalParameterHomEquiv K ((ihom A).obj X)).symm
      (g ≫ ((ihom A).map p).app (op ⦋0⦌)) = t ≫ (ihom A).map p := by
    apply (verticalParameterHomEquiv K ((ihom A).obj X)).injective
    rw [Equiv.apply_symm_apply, verticalParameterHomEquiv_postcompose]
    exact congrArg (· ≫ ((ihom A).map p).app (op ⦋0⦌))
      ((verticalParameterHomEquiv K ((ihom A).obj E)).apply_symm_apply g).symm
  change uncurry ((verticalParameterHomEquiv K ((ihom A).obj X)).symm
    (g ≫ ((ihom A).map p).app (op ⦋0⦌))) = uncurry t ≫ p
  rw [h, uncurry_natural_right]

/-- The constant family of a base diagram is the diagram after the product projection. -/
theorem verticalMappingFamilyEquiv_constant {A X : BisimplicialSet.{u}}
    (f : A ⟶ X) (K : SSet.{u}) :
    verticalMappingFamilyEquiv A X K
      (SSet.stdSimplex.isTerminalObj₀.from K ≫ verticalDiagramPoint f) =
      CartesianMonoidalCategory.fst A (verticalParameter K) ≫ f := by
  let t := vertexObjectIsTerminal.from (verticalParameter K)
  let s := SSet.stdSimplex.isTerminalObj₀.from K
  have h : (verticalParameterHomEquiv K ((ihom A).obj X)).symm (s ≫ verticalDiagramPoint f) =
      t ≫ diagramMapPoint f := by
    apply (verticalParameterHomEquiv K ((ihom A).obj X)).injective
    rw [Equiv.apply_symm_apply, verticalParameterHomEquiv_postcompose]
    change s ≫ verticalPointIso.hom ≫ (diagramMapPoint f).app (op ⦋0⦌) =
      verticalParameterHomEquiv K vertexObject t ≫ (diagramMapPoint f).app (op ⦋0⦌)
    rw [← Category.assoc]
    congr 1
    exact (SSet.stdSimplex.isTerminalObj₀.ofIso verticalPointIso).hom_ext _ _
  change uncurry ((verticalParameterHomEquiv K ((ihom A).obj X)).symm
    (s ≫ verticalDiagramPoint f)) = _
  rw [h, diagramMapPoint, uncurry_natural_left, uncurry_curry, ← Category.assoc,
    CartesianMonoidalCategory.whiskerLeft_fst]

/-- A map into the vertical slice mapping space is exactly a simplicial
family of maps over the specified base diagram. -/
noncomputable def verticalSliceMappingSpaceHomEquiv {A E X : BisimplicialSet.{u}}
    (p : E ⟶ X) (f : A ⟶ X) (K : SSet.{u}) :
    (K ⟶ verticalSliceMappingSpace p f) ≃
      {g : A ⊗ verticalParameter K ⟶ E //
        g ≫ p = CartesianMonoidalCategory.fst A (verticalParameter K) ≫ f} := by
  let c := (((ihom A).map p).app (op ⦋0⦌))
  let v := verticalDiagramPoint f
  let e := verticalMappingFamilyEquiv A E K
  let t := SSet.stdSimplex.isTerminalObj₀.from K
  have hFamily (g : {g : A ⊗ verticalParameter K ⟶ E //
      g ≫ p = CartesianMonoidalCategory.fst A (verticalParameter K) ≫ f}) :
      e.symm g.val ≫ c = t ≫ v := by
    apply (verticalMappingFamilyEquiv A X K).injective
    rw [verticalMappingFamilyEquiv_postcompose, Equiv.apply_symm_apply, verticalMappingFamilyEquiv_constant]
    exact g.property
  refine
    { toFun := fun g => ⟨e (g ≫ pullback.fst c v), ?_⟩
      invFun := fun g => pullback.lift (e.symm g.val) t (hFamily g)
      left_inv := fun g => ?_
      right_inv := fun g => ?_ }
  · rw [← verticalMappingFamilyEquiv_postcompose, Category.assoc, pullback.condition,
      ← Category.assoc, SSet.stdSimplex.isTerminalObj₀.hom_ext
        (g ≫ pullback.snd c v) (SSet.stdSimplex.isTerminalObj₀.from K),
      verticalMappingFamilyEquiv_constant]
  · apply pullback.hom_ext
    · rw [pullback.lift_fst]
      exact e.symm_apply_apply (g ≫ pullback.fst c v)
    · exact SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  · apply Subtype.ext
    calc
      _ = e (e.symm g.val) := congrArg e (pullback.lift_fst _ _ (hFamily g))
      _ = _ := e.apply_symm_apply g.val

/-- Evaluation at a specified point, with vertical parameters varying. -/
noncomputable def evaluationAtPoint {A : BisimplicialSet.{u}} (i : vertexObject ⟶ A)
    (E : BisimplicialSet.{u}) : (ihom A).obj E ⟶ E :=
  CartesianMonoidalCategory.lift (vertexObjectIsTerminal.from ((ihom A).obj E) ≫ i) (𝟙 _) ≫ (ihom.ev A).app E

private theorem evaluationAtPoint_comp {A T E : BisimplicialSet.{u}}
    (i : vertexObject ⟶ A) (g : T ⟶ (ihom A).obj E) :
    g ≫ evaluationAtPoint i E = CartesianMonoidalCategory.lift (vertexObjectIsTerminal.from T ≫ i) g ≫ (ihom.ev A).app E := by
  rw [evaluationAtPoint, ← Category.assoc]
  congr 1
  apply CartesianMonoidalCategory.hom_ext
  · simp only [Category.assoc, CartesianMonoidalCategory.lift_fst]
    rw [← Category.assoc]
    exact congrArg (· ≫ i) (vertexObjectIsTerminal.hom_ext _ _)
  · simp

/-- Evaluation commutes with postcomposition in the target. -/
theorem evaluationAtPoint_natural {A E X : BisimplicialSet.{u}} (i : vertexObject ⟶ A)
    (p : E ⟶ X) :
    ((ihom A).map p) ≫ evaluationAtPoint i X = evaluationAtPoint i E ≫ p := by
  have h := (ihom.ev A).naturality p
  change A ◁ ((ihom A).map p) ≫ (ihom.ev A).app X = (ihom.ev A).app E ≫ p at h
  rw [evaluationAtPoint_comp, evaluationAtPoint, Category.assoc, ← h,
    ← Category.assoc, CartesianMonoidalCategory.lift_whiskerLeft, Category.id_comp]

/-- Evaluation of the point representing a map is ordinary restriction to the point. -/
theorem diagramMapPoint_evaluationAtPoint {A X : BisimplicialSet.{u}} (i : vertexObject ⟶ A)
    (f : A ⟶ X) :
    diagramMapPoint f ≫ evaluationAtPoint i X = i ≫ f := by
  rw [evaluationAtPoint_comp]
  have h : vertexObjectIsTerminal.from vertexObject.{u} = 𝟙 _ := vertexObjectIsTerminal.hom_ext _ _
  rw [h, Category.id_comp]
  calc
    _ = CartesianMonoidalCategory.lift i (𝟙 vertexObject) ≫ uncurry (diagramMapPoint f) := by
      rw [uncurry_eq, ← Category.assoc, CartesianMonoidalCategory.lift_whiskerLeft, Category.id_comp]
    _ = _ := by rw [diagramMapPoint, uncurry_curry, CartesianMonoidalCategory.lift_fst_assoc]

/-- Evaluation in the vertical slice takes values in the actual strict
fiber of the object map over the image of the selected point. -/
noncomputable def verticalSlicePointEvaluation {A E X : BisimplicialSet.{u}}
    (p : E ⟶ X) (f : A ⟶ X) (i : vertexObject ⟶ A) :
    verticalSliceMappingSpace p f ⟶
      pullback (p.app (op ⦋0⦌)) (verticalPoint (i ≫ f)) :=
  pullback.lift (pullback.fst _ _ ≫ (evaluationAtPoint i E).app (op ⦋0⦌))
    (pullback.snd _ _) (by
      rw [Category.assoc, ← NatTrans.comp_app, ← evaluationAtPoint_natural, NatTrans.comp_app,
        ← Category.assoc, pullback.condition, Category.assoc]
      change pullback.snd _ _ ≫ verticalPoint (diagramMapPoint f) ≫
          (evaluationAtPoint i X).app (op ⦋0⦌) = _
      rw [verticalPoint_comp, diagramMapPoint_evaluationAtPoint])

private theorem fibration_objZero_of_isReedyFibration {E X : BisimplicialSet.{u}} {p : E ⟶ X}
    (hp : IsReedyFibration p) : Fibration (p.app (op ⦋0⦌)) := by
  let f := horizontalWeightedLimitMap p (∂Δ[0] : SSet.{u})
  let g := matchingMap X 0
  let : IsIso f := isIso_of_isTerminal (matchingObjectZeroTerminal E) (matchingObjectZeroTerminal X) f
  have h : relativeMatchingMap p 0 ≫ pullback.snd f g = p.app (op ⦋0⦌) := pullback.lift_snd _ _ _
  rw [← h, SSet.modelCategoryQuillen.fibration_iff]
  exact (J.rlp).comp_mem _ _ ((SSet.modelCategoryQuillen.fibration_iff _).1 (hp 0))
    (rlp_of_isIso J _)

/-- The object-map fiber used by evaluation is a Kan complex for a Reedy fibration. -/
theorem kanComplex_verticalSlicePointFiber {E X : BisimplicialSet.{u}} {p : E ⟶ X}
    (hp : IsReedyFibration p) (z : vertexObject ⟶ X) :
    SSet.KanComplex (pullback (p.app (op ⦋0⦌)) (verticalPoint z)) := by
  let f := p.app (op ⦋0⦌)
  let g := verticalPoint z
  have hf := (SSet.modelCategoryQuillen.fibration_iff _).1 (fibration_objZero_of_isReedyFibration hp)
  have h := (J.rlp).of_isPullback (IsPullback.of_hasPullback f g) hf
  exact (isFibrant_iff_of_isTerminal (pullback.snd f g) SSet.stdSimplex.isTerminalObj₀).2
    ((SSet.modelCategoryQuillen.fibration_iff _).2 h)

/-- The map from the point object picking out the identity in the representable. -/
noncomputable def covariantRepresentableIdentityMap (X : BisimplicialSet.{u}) (a : Vertex X) :
    vertexObject ⟶ covariantRepresentable X a :=
  (vertexMapEquiv (covariantRepresentable X a)).symm (covariantRepresentableIdentity X a)

/-- On the object space the identity map picks out a constant simplicial point over `a`. -/
theorem covariantRepresentableIdentityMap_projection (X : BisimplicialSet.{u}) (a : Vertex X) :
    verticalPoint (covariantRepresentableIdentityMap X a ≫ covariantRepresentableProjection X a) =
      SSet.const a := by
  apply SSet.yonedaEquiv.injective
  let t := SSet.yonedaEquiv verticalPointIso.{u}.hom
  have h := vertexMapEquiv_eq_app (covariantRepresentable X a) (covariantRepresentableIdentityMap X a) t
  have ha : ((covariantRepresentableIdentityMap X a).app (op ⦋0⦌)).app (op ⦋0⦌) t =
      covariantRepresentableIdentity X a := by
    rw [← h, covariantRepresentableIdentityMap, Equiv.apply_symm_apply]
  rw [← verticalPoint_comp, SSet.yonedaEquiv_comp, verticalPoint, SSet.yonedaEquiv_comp,
    SSet.yonedaEquiv_const, ha, covariantRepresentableProjection_identity]

/-- Covariant Yoneda evaluation takes a family over the base to its value at
the identity simplex, in the strict fiber of the object map. -/
noncomputable def covariantYonedaEvaluation {E X : BisimplicialSet.{u}} (p : E ⟶ X) (a : Vertex X) :
    verticalSliceMappingSpace p (covariantRepresentableProjection X a) ⟶
      pullback (p.app (op ⦋0⦌)) (SSet.const a : (Δ[0] : SSet.{u}) ⟶ _) :=
  verticalSlicePointEvaluation p (covariantRepresentableProjection X a)
    (covariantRepresentableIdentityMap X a) ≫
    eqToHom (congrArg (fun z : (Δ[0] : SSet.{u}) ⟶ X.obj (op ⦋0⦌) => pullback (p.app (op ⦋0⦌)) z)
      (covariantRepresentableIdentityMap_projection X a))

/-- The strict fiber of covariant Yoneda evaluation is Kan for a Reedy fibration. -/
theorem kanComplex_covariantYonedaFiber {E X : BisimplicialSet.{u}} {p : E ⟶ X}
    (hp : IsReedyFibration p) (a : Vertex X) :
    SSet.KanComplex (pullback (p.app (op ⦋0⦌)) (SSet.const a : (Δ[0] : SSet.{u}) ⟶ _)) := by
  rw [← covariantRepresentableIdentityMap_projection X a]
  exact kanComplex_verticalSlicePointFiber hp
    (covariantRepresentableIdentityMap X a ≫ covariantRepresentableProjection X a)

/-- The identity section of the covariant representable in the vertical slice. -/
noncomputable def covariantRepresentableIdentitySection (X : BisimplicialSet.{u}) (a : Vertex X) :
    (Δ[0] : SSet.{u}) ⟶ verticalSliceMappingSpace
      (covariantRepresentableProjection X a) (covariantRepresentableProjection X a) :=
  pullback.lift (verticalDiagramPoint (𝟙 (covariantRepresentable X a))) (𝟙 _) (by
    rw [Category.id_comp]
    change verticalPoint (diagramMapPoint (𝟙 (covariantRepresentable X a))) ≫
        (((ihom (covariantRepresentable X a)).map (covariantRepresentableProjection X a)).app (op ⦋0⦌)) =
      verticalPoint (diagramMapPoint (covariantRepresentableProjection X a))
    rw [verticalPoint_comp, diagramMapPoint_postcompose, Category.id_comp])

/-- Evaluating the identity section at the identity simplex recovers that
simplex as a point of the strict fiber. -/
theorem covariantYonedaEvaluation_identity (X : BisimplicialSet.{u}) (a : Vertex X) :
    covariantRepresentableIdentitySection X a ≫
        covariantYonedaEvaluation (covariantRepresentableProjection X a) a ≫ pullback.fst _ _ =
      verticalPoint (covariantRepresentableIdentityMap X a) := by
  have fstCast {E B : SSet.{u}} (f : E ⟶ B) {b b' : (Δ[0] : SSet.{u}) ⟶ B} (h : b = b') :
      eqToHom (congrArg (fun z : (Δ[0] : SSet.{u}) ⟶ B => pullback f z) h) ≫ pullback.fst f b' =
      pullback.fst f b := by
    cases h
    simp
  rw [covariantYonedaEvaluation, Category.assoc,
    fstCast _ (covariantRepresentableIdentityMap_projection X a)]
  unfold verticalSlicePointEvaluation covariantRepresentableIdentitySection
  rw [pullback.lift_fst, ← Category.assoc, pullback.lift_fst]
  change verticalPoint (diagramMapPoint (𝟙 (covariantRepresentable X a))) ≫
      (evaluationAtPoint (covariantRepresentableIdentityMap X a)
        (covariantRepresentable X a)).app (op ⦋0⦌) = _
  rw [verticalPoint_comp, diagramMapPoint_evaluationAtPoint, Category.comp_id]

/-- A representable simplex is a simplex one degree larger whose first
vertex is the selected vertex. -/
noncomputable def covariantRepresentableObjEquiv (X : BisimplicialSet.{u}) (a : Vertex X)
    (n : ℕ) (d : SimplexCategoryᵒᵖ) :
    ((covariantRepresentable X a).obj (op ⦋n⦌)).obj d ≃
      {s : (X.obj (op ⦋n + 1⦌)).obj d //
        (X.map (SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0).op).app d s = vertexInColumn X a d} := by
  let C := horizontalColumn X d
  let j := (Δ[0] : SSet.{u})
  let E := prefixPointJoinStdIso.{u} n
  let ι := SimplexCategory.const ⦋0⦌ ⦋n + 1⦌ 0
  let p : j ⟶ C := SSet.const (vertexInColumn X a d)
  let left := simplicialJoinInl j (Δ[n] : SSet.{u})
  let e := joinExtensionsSimplexEquiv p ⦋n⦌
  change (joinExtensions p).obj (op ⦋n⦌) ≃
    {s : C _⦋n + 1⦌ // C.map ι.op s = vertexInColumn X a d}
  refine e.trans
    { toFun := fun f => ⟨SSet.yonedaEquiv (X := C) (E.inv ≫ f.val), ?_⟩
      invFun := fun s => ⟨E.hom ≫ SSet.yonedaEquiv.symm s.val, ?_⟩
      left_inv := fun f => ?_
      right_inv := fun s => ?_ }
  · rw [SSet.yonedaEquiv_naturality, ← prefixPointJoinStdIso_point n]
    change SSet.yonedaEquiv ((left ≫ E.hom) ≫ E.inv ≫ f.val) = _
    rw [Category.assoc, Iso.hom_inv_id_assoc, f.property]
    exact SSet.yonedaEquiv_const _
  · change left ≫ E.hom ≫ SSet.yonedaEquiv.symm s.val = p
    apply SSet.yonedaEquiv.injective
    rw [← Category.assoc, prefixPointJoinStdIso_point, ← SSet.yonedaEquiv_naturality,
      Equiv.apply_symm_apply]
    exact s.property.trans (SSet.yonedaEquiv_const _).symm
  · apply Subtype.ext
    simp
  · apply Subtype.ext
    simp

/-- Under the degreewise identification, the projection is the face opposite vertex zero. -/
theorem covariantRepresentableProjection_objEquiv (X : BisimplicialSet.{u}) (a : Vertex X)
    (n : ℕ) (d : SimplexCategoryᵒᵖ) (s : ((covariantRepresentable X a).obj (op ⦋n⦌)).obj d) :
    ((covariantRepresentableProjection X a).app (op ⦋n⦌)).app d s =
      (X.map (SimplexCategory.δ (0 : Fin (n + 2))).op).app d
        (covariantRepresentableObjEquiv X a n d s).val := by
  let C := horizontalColumn X d
  let t : (simplicialJoinUnderLeft (Δ[0] : SSet.{u})).obj Δ[n] ⟶
      Under.mk (SSet.const (X := (Δ[0] : SSet.{u})) (Y := C) (vertexInColumn X a d)) := s
  let u' : simplicialJoin (Δ[0] : SSet.{u}) Δ[n] ⟶ C := t.right
  change SSet.yonedaEquiv (X := C) (simplicialJoinInr Δ[0] Δ[n] ≫ u') =
    C.map (SimplexCategory.δ (0 : Fin (n + 2))).op
      (SSet.yonedaEquiv (X := C) ((prefixPointJoinStdIso n).inv ≫ u'))
  have h : simplicialJoinInr (Δ[0] : SSet.{u}) Δ[n] ≫ (prefixPointJoinStdIso n).hom =
      SSet.stdSimplex.map (SimplexCategory.δ (0 : Fin (n + 2))) := prefixPointJoinStdIso_base n
  rw [SSet.yonedaEquiv_naturality, ← h, Category.assoc, Iso.hom_inv_id_assoc]

end LeanFormalizations.CompleteSegalSpaces
