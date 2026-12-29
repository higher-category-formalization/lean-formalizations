module

public import LeanFormalizations.CategoryTheory.ProjectiveChartCells
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Pullbacks

/-!
# Projective cofibrations of simultaneous chart attachments

At each chart the square attaches the indicated copies of the interval along its actual
marks. The squares assemble to a pushout of diagrams. Projective lifting for the copowers
therefore gives projective lifting for the old-to-attached map, without assuming a
model structure on the functor category or cofibrancy of its output.
-/

@[expose] public section
open CategoryTheory Limits HomotopicalAlgebra

namespace LeanFormalizations.ProjectiveChartCells
noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v t w z
variable {J : Type u} [Category.{v} J] {C : Type w} [Category.{z} C]
    {I : J ⥤ Type t} [∀ a, HasCoproductsOfShape (I.obj a) C] {B E : C} {j : B ⟶ E}
    {D T : J ⥤ C}

/-- Assemble an original compatible family of local marked maps on the indicated copowers. -/
def markMap (m : ∀ a, I.obj a → (B ⟶ D.obj a))
    (hm : ∀ {a b} (f : a ⟶ b) i, m a i ≫ D.map f = m b (I.map f i)) : copies I B ⟶ D where
  app a := Sigma.desc (m a)
  naturality {a b} f := by
    apply Sigma.hom_ext; intro i
    change ι I B a i ≫ (copies I B).map f ≫ _ = _
    rw [ι_map_assoc, Sigma.ι_comp_desc, Sigma.ι_comp_desc_assoc, hm]

@[reassoc] theorem ι_markMap (m : ∀ a, I.obj a → (B ⟶ D.obj a)) (hm) (a) (i : I.obj a) :
    ι I B a i ≫ (markMap m hm).app a = m a i := Sigma.ι_comp_desc _ _

/-- Independently chosen stage pushouts give a pushout of diagrams if the original old
and interval legs are natural. The result does not require separate ambient colimits. -/
theorem chartPushout (f : copies I B ⟶ D) (old : D ⟶ T) (slots : copies I E ⟶ T)
    (hs : ∀ a, IsPushout (f.app a) ((cell I j).app a) (old.app a) (slots.app a)) :
    IsPushout f (cell I j) old slots := by
  let sq : CommSq f (cell I j) old slots := ⟨NatTrans.ext (funext fun a ↦ (hs a).w)⟩
  apply IsPushout.of_isColimit' sq
  apply evaluationJointlyReflectsColimits
  intro a
  exact (isColimitMapCoconePushoutCoconeEquiv ((evaluation J C).obj a) sq.w).symm (hs a).isColimit

/-- The actual old-to-attached map lifts coherently, not only componentwise. -/
theorem attachment_llp {P : MorphismProperty C} (anchors : Anchors I) (hj : P.llp j)
    (f : copies I B ⟶ D) (old : D ⟶ T) (slots : copies I E ⟶ T)
    (hs : ∀ a, IsPushout (f.app a) ((cell I j).app a) (old.app a) (slots.app a)) :
    (P.functorCategory J).llp old :=
  (P.functorCategory J).llp.of_isPushout (chartPushout f old slots hs) (cell_llp anchors hj)

section Diagonal
variable (f : copies I B ⟶ D) (old : D ⟶ T) (slots : copies I E ⟶ T)
    (hs : ∀ a, IsPushout (f.app a) ((cell I j).app a) (old.app a) (slots.app a))
    {X Y : J ⥤ C} {x : D ⟶ X} {p : X ⟶ Y} {y : T ⟶ Y} (sq : CommSq x old p y)

include sq hs in
/-- The given lifting square restricted to all the original cells. -/
theorem restrictedSquare : CommSq (f ≫ x) (cell I j) p (slots ≫ y) := by
  constructor
  rw [Category.assoc, sq.w, ← Category.assoc, (chartPushout f old slots hs).w, Category.assoc]

variable (anchors : Anchors I) (hp : ∀ a, HasLiftingProperty j (p.app a))

/-- A specific natural diagonal on the attachments with the given old part and the
transported cell diagonals; not just existence of some extension. -/
def attachmentDiagonal : T ⟶ X :=
  (chartPushout f old slots hs).desc x (diagonal anchors (restrictedSquare f old slots hs sq) hp)
    (cell_diagonal anchors (restrictedSquare f old slots hs sq) hp).symm

@[reassoc] theorem on_old : old ≫ attachmentDiagonal f old slots hs sq anchors hp = x :=
  (chartPushout f old slots hs).inl_desc ..

@[reassoc] theorem on_slots : slots ≫ attachmentDiagonal f old slots hs sq anchors hp =
    diagonal anchors (restrictedSquare f old slots hs sq) hp := (chartPushout f old slots hs).inr_desc ..

@[reassoc] theorem attachmentDiagonal_right : attachmentDiagonal f old slots hs sq anchors hp ≫ p = y := by
  apply (chartPushout f old slots hs).hom_ext
  · rw [on_old_assoc, sq.w]
  · rw [on_slots_assoc, diagonal_right]

/-- On each actual interval leg the diagonal is its chosen source lift followed by transport. -/
theorem on_occurrence (a : J) (i : I.obj a) :
    (ι I E a i ≫ slots.app a) ≫ (attachmentDiagonal f old slots hs sq anchors hp).app a =
      seedLift (restrictedSquare f old slots hs sq) hp (anchors.pick a i) := by
  rw [Category.assoc, show slots.app a ≫ _ = _ from NatTrans.congr_app (on_slots f old slots hs sq anchors hp) a]
  exact Sigma.ι_comp_desc _ _

end Diagonal

section Model
variable [ModelCategory C] [Cofibration j]

/-- The A.2.8.1 projective class is defined by lifting against the maps which are both
objectwise fibrations and objectwise weak equivalences. -/
theorem projective_attachment (anchors : Anchors I) (f : copies I B ⟶ D) (old : D ⟶ T)
    (slots : copies I E ⟶ T)
    (hs : ∀ a, IsPushout (f.app a) ((cell I j).app a) (old.app a) (slots.app a)) :
    ((fibrations C).functorCategory J ⊓ (weakEquivalences C).functorCategory J).llp old := by
  have hj : (trivialFibrations C).llp j := by
    rw [trivialFibrations_llp]; exact (cofibration_iff j).1 inferInstance
  intro X Y p hp
  exact attachment_llp anchors hj f old slots hs p (fun a ↦ ⟨hp.1 a, hp.2 a⟩)

/-- In particular a projectively cofibrant original diagram remains so after attachment. -/
theorem projectively_cofibrant (anchors : Anchors I) (f : copies I B ⟶ D) (old : D ⟶ T)
    (slots : copies I E ⟶ T)
    (hs : ∀ a, IsPushout (f.app a) ((cell I j).app a) (old.app a) (slots.app a))
    (hD : ((fibrations C).functorCategory J ⊓ (weakEquivalences C).functorCategory J).llp (initial.to D)) :
    ((fibrations C).functorCategory J ⊓ (weakEquivalences C).functorCategory J).llp (initial.to T) := by
  rw [← initial.to_comp old]
  exact MorphismProperty.comp_mem _ _ _ hD (projective_attachment anchors f old slots hs)

end Model

section Chosen
variable [HasPushouts C] (f : copies I B ⟶ D) (j : B ⟶ E)

/-- The functor-category pushout at `a` is the existing concrete batch inversion at `a`. -/
def batchIso (a : J) : (pushout f (cell I j)).obj a ≅ BatchInversion.obj j (f.app a) :=
  pushoutObjIso f (cell I j) a

@[reassoc] theorem original_batchIso (a : J) :
    (pushout.inl f (cell I j)).app a ≫ (batchIso f j a).hom = BatchInversion.unit j (f.app a) :=
  inl_comp_pushoutObjIso_hom f (cell I j) a

/-- Every original occurrence has its own interval leg, even when old marked maps coincide. -/
@[reassoc] theorem slot_batchIso (a : J) (i : I.obj a) :
    (ι I E a i ≫ (pushout.inr f (cell I j)).app a) ≫ (batchIso f j a).hom =
      BatchInversion.leg j (f.app a) i := by
  rw [Category.assoc, batchIso, inr_comp_pushoutObjIso_hom]; rfl

/-- The standard attachment is covered without supplying pushout squares as assumptions. -/
theorem standard_llp {P : MorphismProperty C} (anchors : Anchors I) (hj : P.llp j) :
    (P.functorCategory J).llp (pushout.inl f (cell I j)) :=
  (P.functorCategory J).llp.of_isPushout (IsPushout.of_hasPushout f (cell I j)) (cell_llp anchors hj)

end Chosen
end
end LeanFormalizations.ProjectiveChartCells
