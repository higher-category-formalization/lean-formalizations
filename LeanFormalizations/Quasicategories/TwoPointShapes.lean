module

public import LeanFormalizations.Quasicategories.FinalObjects
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.InducedCategory

/-!
# Shapes in the slice of doubly pointed simplicial sets

In [Hebestreit–Heuts–Ruit, §6.1](https://arxiv.org/pdf/2111.00069v2#page=34),
`sSet_{*,*}` is the category under `∂Δ[1]`. Its two ends are ordered, not
necessarily different. For a small family of shapes the labels, rather than
objects of the large ambient slice, index the domains of its costructured arrows.
-/

@[expose] public section
open CategoryTheory Limits Opposite SSet
open scoped Simplicial
universe u v
namespace LeanFormalizations.Quasicategories.TwoPoint
noncomputable section

/-- The two markings form a map, not necessarily a subcomplex inclusion. -/
abbrev Obj := Under (∂Δ[1] : SSet.{u})

/-- Faces are numbered by the omitted vertex. -/
def src (A : Obj.{u}) : Δ[0] ⟶ A.right := boundary.ι (1 : Fin 2) ≫ A.hom
def tgt (A : Obj.{u}) : Δ[0] ⟶ A.right := boundary.ι (0 : Fin 2) ≫ A.hom

/-- Supply the two ends as point maps, in source–target order. -/
abbrev mark {X : SSet.{u}} (s t : Δ[0] ⟶ X) : Obj :=
  Under.mk (boundaryOneOfVertices (SSet.yonedaEquiv s) (SSet.yonedaEquiv t))

@[simp] theorem src_mark {X : SSet.{u}} (s t : Δ[0] ⟶ X) : src (mark s t) = s := by
  exact boundaryOneOfVertices_face s t 1
@[simp] theorem tgt_mark {X : SSet.{u}} (s t : Δ[0] ⟶ X) : tgt (mark s t) = t := by
  exact boundaryOneOfVertices_face s t 0

/-- No separation condition: every ordered pair, including a repeated point, gives one marking. -/
def endsEquiv (X : SSet.{u}) : ((∂Δ[1] : SSet.{u}) ⟶ X) ≃ ((Δ[0] ⟶ X) × (Δ[0] ⟶ X)) where
  toFun f := (src (Under.mk f), tgt (Under.mk f))
  invFun k := (mark k.1 k.2).hom
  left_inv f := by
    apply boundary.hom_ext; intro i; fin_cases i
    · exact tgt_mark _ _
    · exact src_mark _ _
  right_inv k := Prod.ext (src_mark _ _) (tgt_mark _ _)

/-- The coslice object for an ordered pair of vertices. -/
abbrev vertices {X : SSet.{u}} (x y : X _⦋0⦌) := mark (SSet.const x) (SSet.const y)

/-- An arbitrary boundary marking is determined by its two faces. -/
theorem boundary_iff {A B : Obj.{u}} (f : A.right ⟶ B.right) :
    A.hom ≫ f = B.hom ↔ src A ≫ f = src B ∧ tgt A ≫ f = tgt B := by
  constructor
  · intro h
    simp only [src, tgt, Category.assoc, h, and_self]
  · intro ⟨hs, ht⟩
    apply boundary.hom_ext; intro i; fin_cases i
    · exact (Category.assoc ..).symm.trans ht
    · exact (Category.assoc ..).symm.trans hs

/-- View a map under the boundary as a simplicial map with its two endpoint equations. -/
def homEquiv (A B : Obj.{u}) : (A ⟶ B) ≃
    { f : A.right ⟶ B.right // src A ≫ f = src B ∧ tgt A ≫ f = tgt B } where
  toFun f := ⟨f.right, (boundary_iff f.right).1 (Under.w f)⟩
  invFun f := Under.homMk f.val ((boundary_iff f.val).2 f.property)
  left_inv _ := Under.UnderMorphism.ext rfl
  right_inv _ := Subtype.ext rfl

/-- The endpoint-preservation equations in degree zero, as used by a bundled pair of vertices. -/
def verticesHomEquiv {X Y : SSet.{u}} (x y : X _⦋0⦌) (s t : Y _⦋0⦌) :
    (vertices x y ⟶ vertices s t) ≃ { f : X ⟶ Y // f.app _ x = s ∧ f.app _ y = t } :=
  (homEquiv _ _).trans <| Equiv.subtypeEquivRight (fun f ↦ by
    have eq (a b : Y _⦋0⦌) : (SSet.const a : Δ[0] ⟶ Y) = SSet.const b ↔ a = b :=
      ⟨fun h ↦ by simpa only [SSet.yonedaEquiv_const] using congrArg SSet.yonedaEquiv h,
       fun h ↦ congrArg SSet.const h⟩
    simp only [vertices, src_mark, tgt_mark, SSet.const_comp, eq])

@[reassoc (attr := simp)] theorem src_map {A B : Obj.{u}} (h : A ⟶ B) : src A ≫ h.right = src B :=
  ((homEquiv A B h).property).1
@[reassoc (attr := simp)] theorem tgt_map {A B : Obj.{u}} (h : A ⟶ B) : tgt A ≫ h.right = tgt B :=
  ((homEquiv A B h).property).2

/-- The labels form an induced category; a map of shapes need not be the identity
just because its two labels agree. Nor are two labels identified if they realize to the same object. -/
abbrev Shapes {I : Type v} (R : I → Obj.{u}) := InducedCategory Obj R

/-- The full category of labelled shape maps over `B`, small when `I : Type u`. -/
abbrev ShapedOver {I : Type v} (R : I → Obj.{u}) (B : Obj.{u}) : Type (max v u) := CostructuredArrow (inducedFunctor R) B

variable {I : Type v} (R : I → Obj.{u}) {B C D : Obj.{u}}

/-- Keep the label even when the same marked map occurs at another label. -/
def labelled (i : I) (a : R i ⟶ B) : ShapedOver R B :=
  CostructuredArrow.mk (Y := (show Shapes R from i)) a

/-- The small comma objects are exactly labelled pointed maps, not their image in the slice. -/
def labelsEquiv (B : Obj.{u}) : (Σ i, R i ⟶ B) ≃ ShapedOver R B where
  toFun k := labelled R k.1 k.2
  invFun a := ⟨a.left, a.hom⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Between two labels all pointed maps *over the target* are allowed. -/
def arrowsEquiv (a b : ShapedOver R B) : (a ⟶ b) ≃
    { k : R a.left ⟶ R b.left // k ≫ b.hom = a.hom } where
  toFun k := ⟨k.left.hom, CostructuredArrow.w k⟩
  invFun k := CostructuredArrow.homMk (InducedCategory.homMk k.val) k.property
  left_inv _ := CostructuredArrow.ext _ _ rfl
  right_inv _ := Subtype.ext rfl

/-- Forget only the label, landing in the slice of the category under the boundary. -/
abbrev inclusion (B : Obj.{u}) : ShapedOver R B ⥤ Over B :=
  CostructuredArrow.pre (inducedFunctor R) (𝟭 _) B

instance (B : Obj.{u}) : (inclusion R B).Full := inferInstanceAs (CostructuredArrow.pre _ _ _).Full
instance (B : Obj.{u}) : (inclusion R B).Faithful := inferInstanceAs (CostructuredArrow.pre _ _ _).Faithful

def fullyFaithful (B : Obj.{u}) : (inclusion R B).FullyFaithful := Functor.FullyFaithful.ofFullyFaithful _

/-- Postcomposition leaves both labels and the map of shapes unchanged. -/
abbrev post (h : B ⟶ C) : ShapedOver R B ⥤ ShapedOver R C := CostructuredArrow.map h

@[simp] theorem post_labelled (h : B ⟶ C) (i : I) (a : R i ⟶ B) :
    (post R h).obj (labelled R i a) = labelled R i (a ≫ h) := rfl

theorem post_left (h : B ⟶ C) {a b : ShapedOver R B} (k : a ⟶ b) :
    ((post R h).map k).left = k.left := rfl

theorem post_id (B : Obj.{u}) : post R (𝟙 B) = 𝟭 (ShapedOver R B) := rfl
theorem post_comp (h : B ⟶ C) (k : C ⟶ D) : post R (h ≫ k) = post R h ⋙ post R k := rfl

/-- No injectivity of `R` is needed: a map to this object is determined by its composite with `a`. -/
def terminalLabel (i : I) (a : R i ⟶ B) [IsIso a] : IsTerminal (labelled R i a) :=
  let ai : B ⟶ R i := inv a
  IsTerminal.ofUniqueHom (fun x ↦ CostructuredArrow.homMk (InducedCategory.homMk (x.hom ≫ ai)) (by
    change (x.hom ≫ ai) ≫ a = x.hom
    simp [ai])) fun x f ↦ CostructuredArrow.ext _ _ (by
      apply InducedCategory.hom_ext
      apply (cancel_mono a).1
      exact (CostructuredArrow.w f).trans (by
        change x.hom = (x.hom ≫ ai) ≫ a
        rw [Category.assoc, show ai ≫ a = 𝟙 _ from IsIso.inv_hom_id a, Category.comp_id]))

end
end LeanFormalizations.Quasicategories.TwoPoint
