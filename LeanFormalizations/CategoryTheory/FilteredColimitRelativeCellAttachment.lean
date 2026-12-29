module

public import Mathlib.CategoryTheory.Presentable.Finite
public import Mathlib.CategoryTheory.SmallObject.Construction
import Mathlib.CategoryTheory.Presentable.Comma

/-!
# One round of cell attachment with varying target

For an arrow `p`, cells are indexed by commutative squares from a generator
into `p`, not just maps into its domain. When both endpoints of each generator
are finitely presentable, the whole square is finitely presentable in the
arrow category. The argument of `FilteredColimitCellAttachment` for terminal
targets can therefore be applied to these squares to descend the pushout.
This is a one-step prerequisite for a filtered-colimit-preserving relative
right-horn replacement, toward [HTT Corollary 4.1.2.4](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap4sec1-cofinal.tex#L334-L340).
It does not yet prove the iterated replacement or right-anodyne closure.
-/

public section

open CategoryTheory Limits Opposite SmallObject

universe u v w

namespace LeanFormalizations.CategoryTheory

noncomputable section

variable {C : Type v} [Category.{u} C] [HasColimitsOfSize.{u, u} C]
  {I : Type w} {A B : I → C} (f : ∀ i, A i ⟶ B i)
  [∀ {X Y : C} (p : X ⟶ Y), HasColimitsOfShape (Discrete (FunctorObjIndex f p)) C]

private abbrev cellIndex {p : Arrow C} {i : I} (w : Arrow.mk (f i) ⟶ p) :
    FunctorObjIndex f p.hom := ⟨i, w.left, w.right, w.w⟩

/-- The cell attached at the actual square `w`, retaining its bottom map. -/
def relativeCell {p : Arrow C} {i : I} (w : Arrow.mk (f i) ⟶ p) : B i ⟶ functorObj f p.hom :=
  Sigma.ι (functorObjTgtFamily f p.hom) (cellIndex f w) ≫ ρFunctorObj f p.hom

@[reassoc]
theorem relativeCell_boundary {p : Arrow C} {i : I} (w : Arrow.mk (f i) ⟶ p) :
    f i ≫ relativeCell f w = w.left ≫ ιFunctorObj f p.hom :=
  (cellIndex f w).comm

@[reassoc (attr := simp)]
theorem relativeCell_projection {p : Arrow C} {i : I} (w : Arrow.mk (f i) ⟶ p) :
    relativeCell f w ≫ πFunctorObj f p.hom = w.right := by simp [relativeCell, π'FunctorObj, cellIndex]

@[reassoc]
theorem relativeCell_naturality {p q : Arrow C} {i : I} (w : Arrow.mk (f i) ⟶ p) (τ : p ⟶ q) :
    relativeCell f w ≫ functorMap f τ = relativeCell f (w ≫ τ) := by
  simp only [relativeCell, functorMap, Category.assoc, ρFunctorObj, pushout.map, pushout.inr_desc]
  exact ι_functorMapTgt_assoc f τ i w.left w.right w.w _ rfl _ rfl _

private theorem attachment_hom_ext {p : Arrow C} {Z : C} {g h : functorObj f p.hom ⟶ Z}
    (old : ιFunctorObj f p.hom ≫ g = ιFunctorObj f p.hom ≫ h)
    (cells : ∀ (i : I) (w : Arrow.mk (f i) ⟶ p), relativeCell f w ≫ g = relativeCell f w ≫ h) :
    g = h := by
  apply pushout.hom_ext old
  ext ⟨i, a, b, hb⟩
  exact (Category.assoc _ _ _).symm.trans ((cells i (Arrow.homMk a b hb)).trans (Category.assoc _ _ _))

variable [∀ i, IsFinitelyPresentable.{u} (A i)] [∀ i, IsFinitelyPresentable.{u} (B i)]
variable {J : Type u} [SmallCategory J] [IsFiltered J]

attribute [local instance] Cardinal.fact_isRegular_aleph0

set_option backward.isDefEq.respectTransparency false in
private theorem attachmentLeft_preservesColimitsOfShape :
    PreservesColimitsOfShape J (SmallObject.functor f ⋙ Arrow.leftFunc) := by
  let (i : I) : IsFinitelyPresentable.{u} (Arrow.mk (f i)) :=
    Comma.isCardinalPresentable_mk (F₁ := 𝟭 C) (F₂ := 𝟭 C) (κ := Cardinal.aleph0) (f i)
  constructor
  intro F
  constructor
  intro c hc
  constructor
  -- A map out of the attached domain is determined on the old domain and on each cell.
  let D := SmallObject.functor f ⋙ Arrow.leftFunc
  let U := Functor.whiskerRight (SmallObject.ε f) Arrow.leftFunc
  let hcL := isColimitOfPreserves (Arrow.leftFunc : Arrow C ⥤ C) hc
  let old (s : Cocone (F ⋙ D)) : Cocone (F ⋙ Arrow.leftFunc) :=
    ⟨s.pt, Functor.whiskerLeft F U ≫ s.ι⟩
  -- Descend the *square* indexing the new cell, so its bottom map also descends.
  let cellCocone (s : Cocone (F ⋙ D)) (i : I) : Cocone (F ⋙ coyoneda.obj (op (Arrow.mk (f i)))) := {
    pt := B i ⟶ s.pt
    ι := {
      app j := TypeCat.ofHom (fun w ↦ relativeCell f w ≫ s.ι.app j)
      naturality j k g := by
        ext w
        change relativeCell f (w ≫ F.map g) ≫ s.ι.app k = relativeCell f w ≫ s.ι.app j
        rw [← relativeCell_naturality_assoc]
        exact congrArg (relativeCell f w ≫ ·) (s.w g) } }
  let cellColim (i : I) := isColimitOfPreserves (coyoneda.obj (op (Arrow.mk (f i)))) hc
  let cellDesc (s : Cocone (F ⋙ D)) (i : I) (w : Arrow.mk (f i) ⟶ c.pt) : B i ⟶ s.pt :=
    (cellColim i).desc (cellCocone s i) w
  have cellFac (s : Cocone (F ⋙ D)) (i : I) (j : J) (w : Arrow.mk (f i) ⟶ F.obj j) :
      cellDesc s i (w ≫ c.ι.app j) = relativeCell f w ≫ s.ι.app j :=
    congr($((cellColim i).fac (cellCocone s i) j) w)
  -- The two descended maps agree on every attaching boundary by finite presentability.
  let desc (s : Cocone (F ⋙ D)) : functorObj f c.pt.hom ⟶ s.pt :=
    pushout.desc (hcL.desc (old s)) (Sigma.desc (fun k ↦ cellDesc s k.i (Arrow.homMk k.t k.b k.w))) (by
      ext k
      let w : Arrow.mk (f k.i) ⟶ c.pt := Arrow.homMk k.t k.b k.w
      obtain ⟨j, w', hw⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hc w
      change w' ≫ c.ι.app j = w at hw
      have ht : w'.left ≫ (c.ι.app j).left = k.t := congrArg CommaMorphism.left hw
      simp only [functorObjTop, functorObjLeft, functorObjLeftFamily, Sigma.ι_comp_desc_assoc,
        Sigma.ι_map_assoc, Sigma.ι_comp_desc]
      change k.t ≫ hcL.desc (old s) = f k.i ≫ cellDesc s k.i w
      rw [← ht, Category.assoc, ← hw, cellFac, relativeCell_boundary_assoc]
      exact congrArg (w'.left ≫ ·) (hcL.fac (old s) j))
  have descOld (s : Cocone (F ⋙ D)) : ιFunctorObj f c.pt.hom ≫ desc s = hcL.desc (old s) :=
    pushout.inl_desc _ _ _
  have descCell (s : Cocone (F ⋙ D)) (i : I) (w : Arrow.mk (f i) ⟶ c.pt) :
      relativeCell f w ≫ desc s = cellDesc s i w := by
    change (_ ≫ ρFunctorObj f c.pt.hom) ≫ desc s = _
    rw [Category.assoc, show ρFunctorObj f c.pt.hom ≫ desc s = _ from pushout.inr_desc _ _ _,
      Sigma.ι_comp_desc]
    rfl
  refine ⟨desc, ?_, ?_⟩
  · intro s j
    change functorMap f (c.ι.app j) ≫ desc s = s.ι.app j
    apply attachment_hom_ext f
    · rw [ιFunctorObj_naturality_assoc, descOld]
      exact hcL.fac (old s) j
    · intro i w
      rw [relativeCell_naturality_assoc, descCell, cellFac]
  · intro s m hm
    have stage (j : J) : functorMap f (c.ι.app j) ≫ m = s.ι.app j := hm j
    apply attachment_hom_ext f
    · rw [descOld]
      apply hcL.hom_ext
      intro j
      change (c.ι.app j).left ≫ ιFunctorObj f c.pt.hom ≫ m = _
      rw [← ιFunctorObj_naturality_assoc]
      rw [stage, hcL.fac]
      rfl
    · intro i w
      obtain ⟨j, w', hw⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hc w
      change w' ≫ c.ι.app j = w at hw
      rw [descCell, ← hw, ← relativeCell_naturality_assoc, stage, cellFac]

/-- One round of cell attachment preserves filtered colimits of arrows, including
when the codomain varies. Only the generating domains and codomains must be
finitely presentable; no target of a lifting problem is assumed finite. -/
theorem preservesColimitsOfShape_relativeCellAttachment :
    PreservesColimitsOfShape J (SmallObject.functor f) := by
  have := attachmentLeft_preservesColimitsOfShape (J := J) f
  constructor
  intro F
  constructor
  intro c hc
  exact ⟨Comma.fstSndJointlyReflectColimit
    (isColimitOfPreserves (SmallObject.functor f ⋙ Arrow.leftFunc) hc)
    (show IsColimit (Arrow.rightFunc.mapCocone c) from isColimitOfPreserves Arrow.rightFunc hc)⟩

end

end LeanFormalizations.CategoryTheory
