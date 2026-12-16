module

public import Mathlib.CategoryTheory.Presentable.Finite
public import Mathlib.CategoryTheory.SmallObject.Construction

/-!
# Cell attachment to a terminal arrow preserves filtered colimits

For a fixed family of cells with finitely presentable domains, the small object
argument at a terminal arrow attaches one cell for each map from its domain.
The hom functor for that domain preserves filtered colimits, so the compatible
maps from the attached cells at all stages descend to the attached cells at the
colimit. In simplicial sets this applies to simultaneous horn attachment,
a prerequisite for the Kan replacement approach to HTT Lemma 5.3.1.20.
-/

public section

open CategoryTheory Limits Opposite
open CategoryTheory.SmallObject

universe u v

namespace LeanFormalizations.CategoryTheory

noncomputable section

variable {C : Type v} [Category.{u} C] [HasTerminal C] [HasColimitsOfSize.{u, u} C]
  {I : Type u} {A B : I → C} (f : ∀ i, A i ⟶ B i)

private abbrev terminalArrow : C ⥤ Arrow C where
  obj X := Arrow.mk (terminal.from X)
  map g := Arrow.homMk g (𝟙 _) (terminal.hom_ext _ _)
  map_id _ := Arrow.hom_ext _ _ rfl rfl
  map_comp _ _ := Arrow.hom_ext _ _ rfl (Category.id_comp _).symm

/-- The domain of the actual small-object attachment at the arrow to the terminal object. -/
@[implicit_reducible] def terminalCellAttachment : C ⥤ C :=
  terminalArrow ⋙ SmallObject.functor f ⋙ Arrow.leftFunc

/-- The inclusion of the original object in its cell attachment. -/
@[implicit_reducible] def terminalCellAttachmentUnit : 𝟭 C ⟶ terminalCellAttachment f where
  app X := ιFunctorObj f (terminal.from X)
  naturality _ _ g := (ιFunctorObj_naturality f (terminalArrow.map g)).symm

/-- The unit component is the pushout of the coproduct of cells chosen by
the terminal attachment construction. -/
def terminalCellAttachmentUnitCells (X : C) :
    HomotopicalAlgebra.AttachCells.{u} f ((terminalCellAttachmentUnit f).app X) :=
  attachCellsιFunctorObj f (terminal.from X)

@[reassoc]
private theorem terminalCellAttachmentUnit_naturality {X Y : C} (g : X ⟶ Y) :
    (terminalCellAttachmentUnit f).app X ≫ (terminalCellAttachment f).map g =
      g ≫ (terminalCellAttachmentUnit f).app Y :=
  ((terminalCellAttachmentUnit f).naturality g).symm

private abbrev terminalCellIndex {X : C} (i : I) (t : A i ⟶ X) :
    FunctorObjIndex f (terminal.from X) :=
  ⟨i, t, terminal.from _, terminal.hom_ext _ _⟩

private def terminalCell {X : C} (i : I) (t : A i ⟶ X) :
    B i ⟶ (terminalCellAttachment f).obj X :=
  Sigma.ι (functorObjTgtFamily f (terminal.from X)) (terminalCellIndex f i t) ≫
    ρFunctorObj f (terminal.from X)

@[reassoc]
private theorem terminalCell_boundary {X : C} (i : I) (t : A i ⟶ X) :
    f i ≫ terminalCell f i t = t ≫ (terminalCellAttachmentUnit f).app X :=
  (terminalCellIndex f i t).comm

/-- Each attaching map has a tautological extension after one round of cell attachment. -/
theorem exists_extension_terminalCellAttachment {X : C} {i : I} (t : A i ⟶ X) :
    ∃ g : B i ⟶ (terminalCellAttachment f).obj X,
      f i ≫ g = t ≫ (terminalCellAttachmentUnit f).app X :=
  ⟨terminalCell f i t, terminalCell_boundary f i t⟩

@[reassoc]
private theorem terminalCell_naturality {X Y : C} (g : X ⟶ Y) (i : I) (t : A i ⟶ X) :
    terminalCell f i t ≫ (terminalCellAttachment f).map g = terminalCell f i (t ≫ g) := by
  change (_ ≫ ρFunctorObj f _) ≫ functorMap f (terminalArrow.map g) = _
  simp only [terminalCell, functorMap, Category.assoc, ρFunctorObj, pushout.map,
    pushout.inr_desc]
  rw [ι_functorMapTgt_assoc f (terminalArrow.map g) i t (terminal.from _) _
    (terminal.from _) (terminal.hom_ext _ _) (t ≫ g) rfl]
  rfl

private theorem terminalCellAttachment_hom_ext {X Z : C}
    {g h : (terminalCellAttachment f).obj X ⟶ Z}
    (old : (terminalCellAttachmentUnit f).app X ≫ g = (terminalCellAttachmentUnit f).app X ≫ h)
    (cells : ∀ (i : I) (t : A i ⟶ X), terminalCell f i t ≫ g = terminalCell f i t ≫ h) :
    g = h := by
  apply pushout.hom_ext old
  ext k
  obtain ⟨i, t, b, hb⟩ := k
  obtain rfl : b = terminal.from _ := terminal.hom_ext _ _
  exact (Category.assoc _ _ _).symm.trans ((cells i t).trans (Category.assoc _ _ _))

variable [∀ i, IsFinitelyPresentable.{u} (A i)]
variable {J : Type u} [SmallCategory J] [IsFiltered J]

/-- For arrows to the terminal object, attachment of cells with finitely presentable domains
preserves filtered colimits of the original objects. -/
theorem preservesColimitsOfShape_terminalCellAttachment :
    PreservesColimitsOfShape J (terminalCellAttachment f) := by
  constructor
  intro F
  constructor
  intro c hc
  constructor
  let oldCocone (s : Cocone (F ⋙ terminalCellAttachment f)) : Cocone F :=
    ⟨s.pt, Functor.whiskerLeft F (terminalCellAttachmentUnit f) ≫ s.ι⟩
  let cellCocone (s : Cocone (F ⋙ terminalCellAttachment f)) (i : I) :
      Cocone (F ⋙ coyoneda.obj (op (A i))) := {
    pt := B i ⟶ s.pt
    ι := {
      app j := TypeCat.ofHom (fun t ↦ terminalCell f i t ≫ s.ι.app j)
      naturality j k g := by
        ext t
        change terminalCell f i (t ≫ F.map g) ≫ s.ι.app k =
          terminalCell f i t ≫ s.ι.app j
        rw [← terminalCell_naturality_assoc]
        change terminalCell f i t ≫ (F ⋙ terminalCellAttachment f).map g ≫ s.ι.app k = _
        rw [s.w g] } }
  let cellDesc (s : Cocone (F ⋙ terminalCellAttachment f)) (i : I) (t : A i ⟶ c.pt) :
      B i ⟶ s.pt :=
    (isColimitOfPreserves (coyoneda.obj (op (A i))) hc).desc (cellCocone s i) t
  have cellDesc_fac (s : Cocone (F ⋙ terminalCellAttachment f)) (i : I) (j : J)
      (t : A i ⟶ F.obj j) :
      cellDesc s i (t ≫ c.ι.app j) = terminalCell f i t ≫ s.ι.app j := by
    exact congr($((isColimitOfPreserves (coyoneda.obj (op (A i))) hc).fac
      (cellCocone s i) j) t)
  let desc (s : Cocone (F ⋙ terminalCellAttachment f)) :
      (terminalCellAttachment f).obj c.pt ⟶ s.pt :=
    pushout.desc (hc.desc (oldCocone s)) (Sigma.desc (fun k ↦ cellDesc s k.i k.t)) (by
      ext k
      obtain ⟨j, t, ht⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hc k.t
      change t ≫ c.ι.app j = k.t at ht
      simp only [functorObjTop, functorObjLeft, functorObjLeftFamily, Sigma.ι_comp_desc_assoc,
        Sigma.ι_map_assoc, Sigma.ι_comp_desc]
      rw [← ht, cellDesc_fac, terminalCell_boundary_assoc, Category.assoc, hc.fac]
      change _ = t ≫ (terminalCellAttachmentUnit f).app (F.obj j) ≫ s.ι.app j
      rfl)
  have desc_old (s : Cocone (F ⋙ terminalCellAttachment f)) :
      (terminalCellAttachmentUnit f).app c.pt ≫ desc s = hc.desc (oldCocone s) :=
    pushout.inl_desc _ _ _
  have desc_cells (s : Cocone (F ⋙ terminalCellAttachment f)) :
      ρFunctorObj f (terminal.from c.pt) ≫ desc s =
        Sigma.desc (f := functorObjTgtFamily f (terminal.from c.pt)) (fun k ↦ cellDesc s k.i k.t) :=
    pushout.inr_desc _ _ _
  have desc_cell (s : Cocone (F ⋙ terminalCellAttachment f)) (i : I) (t : A i ⟶ c.pt) :
      terminalCell f i t ≫ desc s = cellDesc s i t := calc
    _ = Sigma.ι _ (terminalCellIndex f i t) ≫ (ρFunctorObj f (terminal.from c.pt) ≫ desc s) :=
      Category.assoc _ _ _
    _ = _ := by rw [desc_cells, Sigma.ι_comp_desc]
  refine ⟨desc, ?_, ?_⟩
  · intro s j
    change (terminalCellAttachment f).map (c.ι.app j) ≫ desc s = s.ι.app j
    apply terminalCellAttachment_hom_ext f
    · rw [terminalCellAttachmentUnit_naturality_assoc f (c.ι.app j)]
      change c.ι.app j ≫ (terminalCellAttachmentUnit f).app c.pt ≫ desc s = _
      rw [desc_old, hc.fac]
      rfl
    · intro i t
      rw [terminalCell_naturality_assoc f (c.ι.app j) i t,
        desc_cell, cellDesc_fac]
  · intro s m hm
    have stage (j : J) : (terminalCellAttachment f).map (c.ι.app j) ≫ m = s.ι.app j := hm j
    apply terminalCellAttachment_hom_ext f
    · rw [desc_old]
      apply hc.hom_ext
      intro j
      calc
        _ = (c.ι.app j ≫ (terminalCellAttachmentUnit f).app c.pt) ≫ m :=
          (Category.assoc _ _ _).symm
        _ = ((terminalCellAttachmentUnit f).app (F.obj j) ≫
            (terminalCellAttachment f).map (c.ι.app j)) ≫ m :=
          congrArg (· ≫ m) (terminalCellAttachmentUnit_naturality f (c.ι.app j)).symm
        _ = (terminalCellAttachmentUnit f).app (F.obj j) ≫ s.ι.app j := by
          rw [Category.assoc, stage]
        _ = _ := (hc.fac (oldCocone s) j).symm
    · intro i t
      obtain ⟨j, t', ht⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hc t
      change t' ≫ c.ι.app j = t at ht
      rw [desc_cell, ← ht, ← terminalCell_naturality_assoc f (c.ι.app j) i t',
        stage, cellDesc_fac]

end

end LeanFormalizations.CategoryTheory
