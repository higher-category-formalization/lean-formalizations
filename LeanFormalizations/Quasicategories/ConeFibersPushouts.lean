module

public import LeanFormalizations.Quasicategories.SimplicialJoinPushouts
public import LeanFormalizations.Quasicategories.OvercategoryRestriction
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Comma.Over.Pullback
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected

/-!
# Cone fibers over a pushout of diagrams

Actual overcategory restrictions send a pushout of diagram shapes to a
pullback. Joining on the left with the free simplex preserves the shape
pushout, so the pointwise pullback is given by the joined universal property.
The same pullback holds after fixing the source by base change.
See HTT Definition 1.2.8.1 and Proposition 1.2.9.2.
-/

public section

open CategoryTheory Limits
open scoped CategoryTheory.Prod Simplicial

universe u

namespace LeanFormalizations.Quasicategories

noncomputable section

variable {K L M P X : SSet.{u}}

/-- Restriction with an explicit identification of the restricted diagram. -/
@[expose]
def leftJoinExtensionsRestrictTo {q : L ⟶ X} {p : K ⟶ X} (k : K ⟶ L) (h : k ≫ q = p) :
    leftJoinExtensions q ⟶ leftJoinExtensions p :=
  leftJoinExtensionsRestrict k q ≫ eqToHom (congrArg leftJoinExtensions h)

/-- On each simplex the restriction is the actual join map in the fixed factor. -/
theorem leftJoinExtensionsRestrictTo_app_right {q : L ⟶ X} {p : K ⟶ X} (k : K ⟶ L) (h : k ≫ q = p)
    (d : SimplexCategoryᵒᵖ) (f : (leftJoinExtensions q).obj d) :
    ((leftJoinExtensionsRestrictTo k h).app d f).right =
      simplicialJoinBifunctor.map (𝟙 (SSet.stdSimplex.obj d.unop) ×ₘ k) ≫ f.right := by
  subst p
  simp only [leftJoinExtensionsRestrictTo, eqToHom_refl, Category.comp_id]
  rfl

/-- Restriction with the diagram identification keeps the ambient source projection. -/
theorem leftJoinExtensionsRestrictTo_projection {q : L ⟶ X} {p : K ⟶ X} (k : K ⟶ L) (h : k ≫ q = p) :
    leftJoinExtensionsRestrictTo k h ≫ leftJoinExtensionsProjection p = leftJoinExtensionsProjection q := by
  subst p
  simpa only [leftJoinExtensionsRestrictTo, eqToHom_refl, Category.comp_id] using
    leftJoinExtensionsRestrict_projection k q

/-- Actual left-join extensions send a pushout of diagram shapes to a pullback. -/
theorem isPullback_leftJoinExtensionsRestrictTo_of_isPushout
    {i : K ⟶ L} {j : K ⟶ M} {a : L ⟶ P} {b : M ⟶ P} (h : IsPushout i j a b)
    {p : P ⟶ X} {pL : L ⟶ X} {pM : M ⟶ X} {pK : K ⟶ X}
    (ha : a ≫ p = pL) (hb : b ≫ p = pM) (hi : i ≫ pL = pK) (hj : j ≫ pM = pK) :
    IsPullback (leftJoinExtensionsRestrictTo a ha) (leftJoinExtensionsRestrictTo b hb)
      (leftJoinExtensionsRestrictTo i hi) (leftJoinExtensionsRestrictTo j hj) := by
  apply IsPullback.of_forall_isPullback_app
  intro d
  let T := SSet.stdSimplex.obj d.unop
  let J := simplicialJoinUnderLeft T ⋙ Under.forget T
  let : PreservesColimitsOfShape WalkingSpan J := simplicialJoinLeft_preservesPushouts T
  let joined := fun {U V : SSet.{u}} (k : U ⟶ V) ↦ simplicialJoinBifunctor.map (𝟙 T ×ₘ k)
  have H : IsPushout (joined i) (joined j) (joined a) (joined b) := h.map J
  rw [Types.isPullback_iff]
  refine ⟨?_, ?_, ?_⟩
  · apply ConcreteCategory.hom_ext
    intro f
    apply Under.UnderMorphism.ext
    simp only [ConcreteCategory.comp_apply, leftJoinExtensionsRestrictTo_app_right]
    change (joined i ≫ joined a) ≫ f.right = (joined j ≫ joined b) ≫ f.right
    rw [H.w]
  · rintro f g ⟨ha', hb'⟩
    apply Under.UnderMorphism.ext
    apply H.hom_ext
    · have same := congrArg (fun (t : (leftJoinExtensions pL).obj d) ↦
          (t.right : simplicialJoin T L ⟶ X)) ha'
      rw [leftJoinExtensionsRestrictTo_app_right, leftJoinExtensionsRestrictTo_app_right] at same
      exact same
    · have same := congrArg (fun (t : (leftJoinExtensions pM).obj d) ↦
          (t.right : simplicialJoin T M ⟶ X)) hb'
      rw [leftJoinExtensionsRestrictTo_app_right, leftJoinExtensionsRestrictTo_app_right] at same
      exact same
  · intro f g hf
    have agree : joined i ≫ f.right = joined j ≫ g.right := by
      have same := congrArg (fun (t : (leftJoinExtensions pK).obj d) ↦
        (t.right : simplicialJoin T K ⟶ X)) hf
      rw [leftJoinExtensionsRestrictTo_app_right, leftJoinExtensionsRestrictTo_app_right] at same
      exact same
    let lift : simplicialJoin T P ⟶ X := H.desc f.right g.right agree
    have lift_a : joined a ≫ lift = f.right := H.inl_desc _ _ _
    have lift_b : joined b ≫ lift = g.right := H.inr_desc _ _ _
    have hLift : simplicialJoinInr T P ≫ lift = p := by
      apply h.hom_ext
      · calc
          a ≫ simplicialJoinInr T P ≫ lift = simplicialJoinInr T L ≫ joined a ≫ lift := by
            simpa only [Category.assoc] using
              congrArg (fun w ↦ w ≫ lift) (simplicialJoinInr_naturality (𝟙 T) a).symm
          _ = pL := by rw [lift_a]; exact Under.w f
          _ = a ≫ p := ha.symm
      · calc
          b ≫ simplicialJoinInr T P ≫ lift = simplicialJoinInr T M ≫ joined b ≫ lift := by
            simpa only [Category.assoc] using
              congrArg (fun w ↦ w ≫ lift) (simplicialJoinInr_naturality (𝟙 T) b).symm
          _ = pM := by rw [lift_b]; exact Under.w g
          _ = b ≫ p := hb.symm
    let v : (leftJoinExtensions p).obj d := Under.homMk lift hLift
    refine ⟨v, Under.UnderMorphism.ext ?_, Under.UnderMorphism.ext ?_⟩
    · rw [leftJoinExtensionsRestrictTo_app_right]
      exact lift_a
    · rw [leftJoinExtensionsRestrictTo_app_right]
      exact lift_b

private def leftJoinExtensionsOverRestrictTo {q : L ⟶ X} {p : K ⟶ X} (k : K ⟶ L) (h : k ≫ q = p) :
    Over.mk (leftJoinExtensionsProjection q) ⟶ Over.mk (leftJoinExtensionsProjection p) :=
  Over.homMk (leftJoinExtensionsRestrictTo k h) (leftJoinExtensionsRestrictTo_projection k h)

/-- The actual restriction of cones with a fixed source vertex. -/
def coneFiberRestrictTo {q : L ⟶ X} {p : K ⟶ X} (k : K ⟶ L) (h : k ≫ q = p) (x : X _⦋0⦌) :
    pullback (leftJoinExtensionsProjection q) (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) ⟶
      pullback (leftJoinExtensionsProjection p) (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) :=
  ((Over.pullback (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)).map (leftJoinExtensionsOverRestrictTo k h)).left

/-- The first strict-fiber projection recovers the actual cone restriction. -/
theorem coneFiberRestrictTo_fst {q : L ⟶ X} {p : K ⟶ X} (k : K ⟶ L) (h : k ≫ q = p)
    (x : X _⦋0⦌) :
    coneFiberRestrictTo k h x ≫ pullback.fst (leftJoinExtensionsProjection p)
      (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) =
      pullback.fst (leftJoinExtensionsProjection q) (SSet.const x) ≫ leftJoinExtensionsRestrictTo k h :=
  pullback.lift_fst _ _ _

/-- The second strict-fiber projection keeps the specified source point. -/
theorem coneFiberRestrictTo_snd {q : L ⟶ X} {p : K ⟶ X} (k : K ⟶ L) (h : k ≫ q = p)
    (x : X _⦋0⦌) :
    coneFiberRestrictTo k h x ≫ pullback.snd (leftJoinExtensionsProjection p)
      (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) =
      pullback.snd (leftJoinExtensionsProjection q) (SSet.const x) :=
  pullback.lift_snd _ _ _

/-- Actual restrictions on the strict cone fibers at any fixed source vertex send
pushouts of diagram shapes to pullbacks. -/
theorem isPullback_coneFiberRestrictTo_of_isPushout
    {i : K ⟶ L} {j : K ⟶ M} {a : L ⟶ P} {b : M ⟶ P} (h : IsPushout i j a b)
    {p : P ⟶ X} {pL : L ⟶ X} {pM : M ⟶ X} {pK : K ⟶ X}
    (ha : a ≫ p = pL) (hb : b ≫ p = pM) (hi : i ≫ pL = pK) (hj : j ≫ pM = pK)
    (x : X _⦋0⦌) :
    IsPullback (coneFiberRestrictTo a ha x) (coneFiberRestrictTo b hb x)
      (coneFiberRestrictTo i hi x) (coneFiberRestrictTo j hj x) := by
  have square : IsPullback (leftJoinExtensionsOverRestrictTo a ha) (leftJoinExtensionsOverRestrictTo b hb)
      (leftJoinExtensionsOverRestrictTo i hi) (leftJoinExtensionsOverRestrictTo j hj) := by
    apply IsPullback.of_map_of_faithful (Over.forget X)
    exact isPullback_leftJoinExtensionsRestrictTo_of_isPushout h ha hb hi hj
  let F := Over.pullback (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) ⋙ Over.forget _
  exact square.map F

end

end LeanFormalizations.Quasicategories
