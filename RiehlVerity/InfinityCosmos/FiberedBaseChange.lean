module

public import RiehlVerity.InfinityCosmos.SliceFunctorSpaces
public import LeanFormalizations.InfinityCosmos.CosmologicalHomotopyTwoFunctor
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Basic

/-!
# Changing the base of a fibered adjunction

[Riehl–Verity, *Elements of ∞-Category Theory*, Lemma 3.6.6, pp.94–95](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=108).

The two functors act on the actual simplicial fibers of the slice.
Conicality makes the first projection of a pullback jointly monic with
the base projection on every representable. On slice homs the latter
component is already fixed. This reduces functoriality to enriched
composition in the ambient category.

Mathlib [enriched whiskering](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Enriched/Ordinary/Basic.lean#L68-L162)
by Joël Riou (copyright 2024), including the calculation for sliding a
map through composition adapted from `eHom_whisker_cancel`,
[mapping pullback squares](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/IsPullback/Basic.lean#L793-L802)
by Kim Morrison, Joël Riou and Calle Sönne (copyright 2022 Kim Morrison),
and [mapping adjunctions](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Adjunction/Basic.lean#L388-L401)
by Yuma Mizuno and Fernando Chu (copyright 2023 Yuma Mizuno).
Apache-2.0, see `LICENSES/Mathlib-Apache-2.0.txt`.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory SimplicialCategory
open CartesianMonoidalCategory (toUnit isTerminalTensorUnit)

universe v u

namespace LeanFormalizations.InfinityCosmos.Slice

noncomputable section

open HomotopyTwoCategory

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
  {K : InfinityCosmos C} {A B : C}

private theorem pre_point {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    eHomEquiv SSet.{v} g ≫ eHomWhiskerRight SSet.{v} f Z = eHomEquiv SSet.{v} (f ≫ g) := by
  rw [eHomWhiskerRight, eHomEquiv_comp]
  rfl

private theorem post_point {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) :
    eHomEquiv SSet.{v} f ≫ eHomWhiskerLeft SSet.{v} X g = eHomEquiv SSet.{v} (f ≫ g) := by
  rw [eHomWhiskerLeft, eHomEquiv_comp, unitors_inv_equal, rightUnitor_inv_comp_tensorHom_assoc]

private theorem slide {X Y Y' Z : C} (g : Y ⟶ Y') :
    eHomWhiskerLeft SSet.{v} X g ▷ sHom Y' Z ≫ eComp SSet X Y' Z =
      sHom X Y ◁ eHomWhiskerRight SSet.{v} g Z ≫ eComp SSet X Y Z := by
  dsimp [eHomWhiskerLeft, eHomWhiskerRight]
  simp only [MonoidalCategory.whiskerLeft_comp_assoc, whisker_assoc_symm,
    triangle_assoc_comp_left_inv_assoc, e_assoc', Category.assoc, comp_whiskerRight_assoc]

private theorem over_base (p q : K.Slice B) :
    (forget K B).map p q ≫ eHomWhiskerLeft SSet p.left q.projection =
      toUnit _ ≫ eHomEquiv SSet p.projection := (isPullback p q).w

private theorem ext_over {p q : K.Slice B} {T : SSet.{v}} {a b : T ⟶ sHom p q}
    (h : a ≫ (forget K B).map p q = b ≫ (forget K B).map p q) : a = b :=
  (isPullback p q).hom_ext h (isTerminalTensorUnit.hom_ext _ _)

/-- Package a simplicial family of strict triangles as a map into the slice hom. -/
def liftOver (p q : K.Slice B) {T : SSet.{v}} (a : T ⟶ sHom p.left q.left)
    (h : a ≫ eHomWhiskerLeft SSet p.left q.projection =
      toUnit T ≫ eHomEquiv SSet p.projection) : T ⟶ sHom p q :=
  (isPullback p q).lift a (toUnit T) h

private theorem liftOver_forget (p q : K.Slice B) {T : SSet.{v}} (a : T ⟶ sHom p.left q.left)
    (h : a ≫ eHomWhiskerLeft SSet p.left q.projection =
      toUnit T ≫ eHomEquiv SSet p.projection) :
    liftOver p q a h ≫ (forget K B).map p q = a :=
  (isPullback p q).lift_fst _ _ _

section Projection

variable (K) (k : A ⟶ B) (hk : K.isofibrations k)

/-- Keep the domain and compose the structure map with the given isofibration. -/
def projectObj (p : K.Slice A) : K.Slice B :=
  mk (p.projection ≫ k) (K.isofibration_comp p.prop hk)

private theorem post_over {X Y : C} {T : SSet.{v}} (a : T ⟶ sHom X Y)
    (p : X ⟶ A) (q : Y ⟶ A)
    (h : a ≫ eHomWhiskerLeft SSet X q = toUnit T ≫ eHomEquiv SSet p) :
    a ≫ eHomWhiskerLeft SSet X (q ≫ k) = toUnit T ≫ eHomEquiv SSet (p ≫ k) := by
  rw [eHomWhiskerLeft_comp, ← Category.assoc, h, Category.assoc, post_point]

/-- A family of maps over A is also a family over B. -/
def projectHom (p q : K.Slice A) :
    sHom p q ⟶ sHom (projectObj K k hk p) (projectObj K k hk q) :=
  liftOver _ _ ((forget K A).map p q) (by
    exact post_over k ((forget K A).map p q) p.projection q.projection (over_base p q))

private theorem projectHom_forget (p q : K.Slice A) :
    projectHom K k hk p q ≫
      (forget K B).map (projectObj K k hk p) (projectObj K k hk q) = (forget K A).map p q := by
  unfold projectHom
  exact liftOver_forget _ _ _ _

/-- Composition of structure maps along an isofibration, enriched over simplicial sets. -/
def project : EnrichedFunctor SSet.{v} (K.Slice A) (K.Slice B) where
  obj := projectObj K k hk
  map := projectHom K k hk
  map_id p := by
    apply ext_over
    rw [Category.assoc, EnrichedFunctor.map_id, projectHom_forget]
    exact (forget K A).map_id p
  map_comp p q r := by
    apply ext_over
    rw [Category.assoc, Category.assoc,
      EnrichedFunctor.map_comp, tensorHom_comp_tensorHom_assoc,
      projectHom_forget, projectHom_forget, projectHom_forget]
    exact (forget K A).map_comp p q r

theorem project_projection (p : K.Slice A) :
    ((project K k hk).obj p).projection = p.projection ≫ k := rfl

theorem project_forget (p q : K.Slice A) :
    (project K k hk).map p q ≫
      (forget K B).map ((project K k hk).obj p) ((project K k hk).obj q) = (forget K A).map p q :=
  projectHom_forget K k hk p q

private theorem map_point {D : Type*} [Category.{v} D] [SimplicialCategory D]
    (G : EnrichedFunctor SSet.{v} D (K.Slice B)) {p q : D} (f : p ⟶ q) :
    eHomEquiv SSet ((underlyingFunctor G).map f).left =
      eHomEquiv SSet f ≫ G.map p q ≫ (forget K B).map (G.obj p) (G.obj q) := by
  rw [← point_forget, ← Category.assoc]
  exact congrArg (· ≫ (forget K B).map (G.obj p) (G.obj q))
    (Equiv.apply_symm_apply (eHomEquiv SSet) (eHomEquiv SSet f ≫ G.map p q))

theorem project_left {p q : K.Slice A} (f : p ⟶ q) :
    ((underlyingFunctor (project K k hk)).map f).left = f.left := by
  apply (eHomEquiv SSet).injective
  exact (map_point K (project K k hk) f).trans
    ((congrArg (eHomEquiv SSet f ≫ ·) (project_forget K k hk p q)).trans (point_forget f))

end Projection

section Reindex

variable (K) (k : A ⟶ B)

/-- The pullback projection to the new base. -/
def reindexObj (p : K.Slice B) : K.Slice A :=
  letI : HasPullback p.projection k := (K.pullback p.projection k p.prop).toHasLimit
  mk (pullback.snd p.projection k) (K.isofibration_of_isPullback
    (IsPullback.of_hasPullback p.projection k) p.prop)

/-- Comparison to the original domain. -/
def reindexFst (p : K.Slice B) : (reindexObj K k p).left ⟶ p.left :=
  let : HasPullback p.projection k := (K.pullback p.projection k p.prop).toHasLimit
  pullback.fst p.projection k

theorem reindex_isPullback (p : K.Slice B) :
    IsPullback (reindexFst K k p) (reindexObj K k p).projection p.projection k := by
  let : HasPullback p.projection k := (K.pullback p.projection k p.prop).toHasLimit
  exact IsPullback.of_hasPullback p.projection k

theorem reindex_representable (p : K.Slice B) (X : C) :
    IsPullback (eHomWhiskerLeft SSet X (reindexFst K k p))
      (eHomWhiskerLeft SSet X (reindexObj K k p).projection)
      (eHomWhiskerLeft SSet X p.projection) (eHomWhiskerLeft SSet X k) := by
  let := K.pullback p.projection k p.prop
  exact (eCoyoneda SSet.{v} X).map_isPullback (reindex_isPullback K k p)

private theorem square {X Y U : C} {T : SSet.{v}} (a : T ⟶ sHom X Y)
    (p : X ⟶ B) (q : Y ⟶ B) (g : U ⟶ X) (t : U ⟶ A) (w : g ≫ p = t ≫ k)
    (h : a ≫ eHomWhiskerLeft SSet X q = toUnit T ≫ eHomEquiv SSet p) :
    (a ≫ eHomWhiskerRight SSet g Y) ≫ eHomWhiskerLeft SSet U q =
      (toUnit T ≫ eHomEquiv SSet t) ≫ eHomWhiskerLeft SSet U k := by
  rw [Category.assoc, ← eHom_whisker_exchange, ← Category.assoc, h, Category.assoc,
    pre_point, w, Category.assoc, post_point]

/-- The family of lifted maps determined by its two projections. -/
def reindexFamily (p q : K.Slice B) :
    sHom p q ⟶ sHom (reindexObj K k p).left (reindexObj K k q).left :=
  (reindex_representable K k q (reindexObj K k p).left).lift
    ((forget K B).map p q ≫ eHomWhiskerRight SSet (reindexFst K k p) q.left)
    (toUnit _ ≫ eHomEquiv SSet (reindexObj K k p).projection) (by
      exact square k ((forget K B).map p q) p.projection q.projection
        (reindexFst K k p) (reindexObj K k p).projection (reindex_isPullback K k p).w
        (over_base p q))

/-- Action on the simplicial set of maps over the base. -/
def reindexHom (p q : K.Slice B) : sHom p q ⟶ sHom (reindexObj K k p) (reindexObj K k q) :=
  liftOver _ _ (reindexFamily K k p q) (by
    exact (reindex_representable K k q (reindexObj K k p).left).lift_snd _ _ _)

private theorem reindexHom_fst (p q : K.Slice B) :
    reindexHom K k p q ≫ (forget K A).map (reindexObj K k p) (reindexObj K k q) ≫
        eHomWhiskerLeft SSet (reindexObj K k p).left (reindexFst K k q) =
      (forget K B).map p q ≫ eHomWhiskerRight SSet (reindexFst K k p) q.left := by
  unfold reindexHom
  erw [← Category.assoc, liftOver_forget]
  exact (reindex_representable K k q (reindexObj K k p).left).lift_fst _ _ _

private theorem fixed_component {S T U V : SSet.{v}} (a b : S ⟶ T) (j : T ⟶ U)
    (l : U ⟶ V) (m : 𝟙_ SSet ⟶ V) (h : j ≫ l = toUnit T ≫ m) :
    (a ≫ j) ≫ l = (b ≫ j) ≫ l := by
  rw [Category.assoc, Category.assoc b, h, ← Category.assoc, ← Category.assoc b,
    isTerminalTensorUnit.hom_ext (a ≫ toUnit T) (b ≫ toUnit T)]

private theorem first_ext (p q : K.Slice B) {T : SSet.{v}}
    {a b : T ⟶ sHom (reindexObj K k p) (reindexObj K k q)}
    (h : a ≫ (forget K A).map (reindexObj K k p) (reindexObj K k q) ≫
        eHomWhiskerLeft SSet (reindexObj K k p).left (reindexFst K k q) =
      b ≫ (forget K A).map (reindexObj K k p) (reindexObj K k q) ≫
        eHomWhiskerLeft SSet (reindexObj K k p).left (reindexFst K k q)) : a = b := by
  apply ext_over
  apply (reindex_representable K k q (reindexObj K k p).left).hom_ext
  · exact (Category.assoc _ _ _).trans (h.trans (Category.assoc _ _ _).symm)
  · exact fixed_component a b ((forget K A).map (reindexObj K k p) (reindexObj K k q))
      (eHomWhiskerLeft SSet _ (reindexObj K k q).projection)
      (eHomEquiv SSet (reindexObj K k p).projection)
      (over_base (reindexObj K k p) (reindexObj K k q))

private theorem compose_squares {X Y Z X' Y' Z' : C} {S T : SSet.{v}}
    (x : X' ⟶ X) (y : Y' ⟶ Y) (z : Z' ⟶ Z) (a : S ⟶ sHom X Y) (b : T ⟶ sHom Y Z)
    (c : S ⟶ sHom X' Y') (d : T ⟶ sHom Y' Z')
    (h : c ≫ eHomWhiskerLeft SSet X' y = a ≫ eHomWhiskerRight SSet x Y)
    (i : d ≫ eHomWhiskerLeft SSet Y' z = b ≫ eHomWhiskerRight SSet y Z) :
    (a ⊗ₘ b) ≫ eComp SSet X Y Z ≫ eHomWhiskerRight SSet x Z =
      (c ⊗ₘ d) ≫ eComp SSet X' Y' Z' ≫ eHomWhiskerLeft SSet X' z := by
  rw [eComp_eHomWhiskerRight, eComp_eHomWhiskerLeft, ← tensorHom_id, ← id_tensorHom,
    tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, Category.comp_id,
    Category.comp_id, ← h, i, ← Category.comp_id b, ← Category.comp_id c,
    ← tensorHom_comp_tensorHom_assoc, ← tensorHom_comp_tensorHom_assoc,
    tensorHom_id, id_tensorHom, slide, Category.comp_id, Category.comp_id]

private theorem reindex_comp (p q r : K.Slice B) :
    eComp SSet p q r ≫ reindexHom K k p r =
      (reindexHom K k p q ⊗ₘ reindexHom K k q r) ≫
        eComp SSet (reindexObj K k p) (reindexObj K k q) (reindexObj K k r) := by
  apply first_ext K k p r
  have h (s t : K.Slice B) :
      (reindexHom K k s t ≫ (forget K A).map (reindexObj K k s) (reindexObj K k t)) ≫
        eHomWhiskerLeft SSet (reindexObj K k s).left (reindexFst K k t) =
      (forget K B).map s t ≫ eHomWhiskerRight SSet (reindexFst K k s) t.left :=
    (Category.assoc _ _ _).trans (reindexHom_fst K k s t)
  rw [Category.assoc, Category.assoc (_ ⊗ₘ _), reindexHom_fst]
  refine ((forget K B).map_comp_assoc p q r _).trans ?_
  refine Eq.trans ?_ (congrArg ((reindexHom K k p q ⊗ₘ reindexHom K k q r) ≫ ·)
    ((forget K A).map_comp_assoc (reindexObj K k p) (reindexObj K k q)
      (reindexObj K k r) _)).symm
  rw [tensorHom_comp_tensorHom_assoc]
  exact compose_squares (reindexFst K k p) (reindexFst K k q) (reindexFst K k r)
    _ _ _ _ (h p q) (h q r)

private theorem reindex_id (p : K.Slice B) :
    eId SSet p ≫ reindexHom K k p p = eId SSet (reindexObj K k p) := by
  apply first_ext K k p p
  rw [Category.assoc, reindexHom_fst]
  refine ((forget K B).map_id_assoc p _).trans ?_
  refine Eq.trans ?_ ((forget K A).map_id_assoc (reindexObj K k p) _).symm
  change eId SSet p.left ≫ eHomWhiskerRight SSet (reindexFst K k p) p.left =
    eId SSet (reindexObj K k p).left ≫ eHomWhiskerLeft SSet _ (reindexFst K k p)
  rw [← eHomEquiv_id, ← eHomEquiv_id, pre_point, post_point, Category.comp_id, Category.id_comp]

/-- Pull back isofibrations along any map, acting on all simplicial families. -/
def reindex : EnrichedFunctor SSet.{v} (K.Slice B) (K.Slice A) where
  obj := reindexObj K k
  map := reindexHom K k
  map_id := by exact reindex_id K k
  map_comp := by exact reindex_comp K k

/-- The first projection square for the entire simplicial hom. -/
theorem reindex_forget (p q : K.Slice B) :
    (reindex K k).map p q ≫ (forget K A).map ((reindex K k).obj p) ((reindex K k).obj q) ≫
        eHomWhiskerLeft SSet ((reindex K k).obj p).left (reindexFst K k q) =
      (forget K B).map p q ≫ eHomWhiskerRight SSet (reindexFst K k p) q.left :=
  reindexHom_fst K k p q

private theorem eval_square {S T U V : SSet.{v}} (f : 𝟙_ SSet ⟶ S) (a : S ⟶ T) (b : T ⟶ U)
    (c : U ⟶ V) (d : S ⟶ V) (u : 𝟙_ SSet ⟶ U) (h : u = f ≫ a ≫ b) (i : a ≫ b ≫ c = d) :
    u ≫ c = f ≫ d := by rw [h, Category.assoc, Category.assoc, i]

/-- The underlying arrow is the pullback of the specified map over the base. -/
theorem reindex_left {p q : K.Slice B} (f : p ⟶ q) :
    ((underlyingFunctor (reindex K k)).map f).left ≫ reindexFst K k q =
      reindexFst K k p ≫ f.left := by
  apply (eHomEquiv SSet).injective
  refine (post_point _ _).symm.trans ?_
  refine (eval_square _ _ _ _ _ _ (map_point K (reindex K k) f)
    (reindex_forget K k p q)).trans ?_
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ eHomWhiskerRight SSet (reindexFst K k p) q.left)
      (point_forget f)).trans (pre_point _ _))

end Reindex

open Bicategory

variable (K) (k : A ⟶ B)

/-- Elements 3.6.6(i). Pull back both adjoints, with their unit and counit, along any map. -/
def reindexAdjunction {p q : K.Slice B} {f : of p ⟶ of q} {g : of q ⟶ of p}
    (adj : f ⊣ g) :
    (mapEnriched (reindex K k)).map f ⊣ (mapEnriched (reindex K k)).map g :=
  (mapEnriched (reindex K k)).mapAdjunction adj

/-- Elements 3.6.6(ii). Project the fibered adjunction along an isofibration. -/
def projectAdjunction (hk : K.isofibrations k) {p q : K.Slice A}
    {f : of p ⟶ of q} {g : of q ⟶ of p} (adj : f ⊣ g) :
    (mapEnriched (project K k hk)).map f ⊣ (mapEnriched (project K k hk)).map g :=
  (mapEnriched (project K k hk)).mapAdjunction adj

end

end LeanFormalizations.InfinityCosmos.Slice
