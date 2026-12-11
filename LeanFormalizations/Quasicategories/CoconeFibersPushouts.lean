module

public import LeanFormalizations.Quasicategories.SimplicialJoinPushouts
public import LeanFormalizations.Quasicategories.UndercategoryRestriction
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.CategoryTheory.Comma.Over.Pullback
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected

/-!
# Cocone fibers over a pushout of diagrams

The actual restriction maps send a pushout of diagram shapes to a
pullback of join-defined undercategories. At each simplex this uses
preservation of the shape pushout by joining with the free simplex.
The same pullback holds after fixing the target by base change.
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
def joinExtensionsRestrictTo {q : L ⟶ X} {p : K ⟶ X} (k : K ⟶ L) (h : k ≫ q = p) :
    joinExtensions q ⟶ joinExtensions p :=
  joinExtensionsRestrict k q ≫ eqToHom (congrArg joinExtensions h)

/-- On each simplex the restriction is the actual join map in the fixed factor. -/
theorem joinExtensionsRestrictTo_app_right {q : L ⟶ X} {p : K ⟶ X} (k : K ⟶ L) (h : k ≫ q = p)
    (d : SimplexCategoryᵒᵖ) (f : (joinExtensions q).obj d) :
    ((joinExtensionsRestrictTo k h).app d f).right =
      simplicialJoinBifunctor.map (k ×ₘ 𝟙 (SSet.stdSimplex.obj d.unop)) ≫ f.right := by
  subst p
  simp only [joinExtensionsRestrictTo, eqToHom_refl, Category.comp_id]
  rfl

/-- Restriction with the diagram identification keeps the ambient target projection. -/
theorem joinExtensionsRestrictTo_projection {q : L ⟶ X} {p : K ⟶ X} (k : K ⟶ L) (h : k ≫ q = p) :
    joinExtensionsRestrictTo k h ≫ joinExtensionsProjection p = joinExtensionsProjection q := by
  subst p
  simpa only [joinExtensionsRestrictTo, eqToHom_refl, Category.comp_id] using
    joinExtensionsRestrict_projection k q

/-- Actual right-join extensions send a pushout of diagram shapes to a pullback. -/
theorem isPullback_joinExtensionsRestrictTo_of_isPushout
    {i : K ⟶ L} {j : K ⟶ M} {a : L ⟶ P} {b : M ⟶ P} (h : IsPushout i j a b)
    {p : P ⟶ X} {pL : L ⟶ X} {pM : M ⟶ X} {pK : K ⟶ X}
    (ha : a ≫ p = pL) (hb : b ≫ p = pM) (hi : i ≫ pL = pK) (hj : j ≫ pM = pK) :
    IsPullback (joinExtensionsRestrictTo a ha) (joinExtensionsRestrictTo b hb)
      (joinExtensionsRestrictTo i hi) (joinExtensionsRestrictTo j hj) := by
  apply IsPullback.of_forall_isPullback_app
  intro d
  let T := SSet.stdSimplex.obj d.unop
  let J := simplicialJoinUnderRight T ⋙ Under.forget T
  let : PreservesColimitsOfShape WalkingSpan J := simplicialJoinRight_preservesPushouts T
  let joined := fun {U V : SSet.{u}} (k : U ⟶ V) ↦ simplicialJoinBifunctor.map (k ×ₘ 𝟙 T)
  have H : IsPushout (joined i) (joined j) (joined a) (joined b) := h.map J
  rw [Types.isPullback_iff]
  refine ⟨?_, ?_, ?_⟩
  · apply ConcreteCategory.hom_ext
    intro f
    apply Under.UnderMorphism.ext
    simp only [ConcreteCategory.comp_apply, joinExtensionsRestrictTo_app_right]
    change (joined i ≫ joined a) ≫ f.right = (joined j ≫ joined b) ≫ f.right
    rw [H.w]
  · rintro f g ⟨ha', hb'⟩
    apply Under.UnderMorphism.ext
    apply H.hom_ext
    · have same := congrArg (fun (t : (joinExtensions pL).obj d) ↦
          (t.right : simplicialJoin L T ⟶ X)) ha'
      rw [joinExtensionsRestrictTo_app_right, joinExtensionsRestrictTo_app_right] at same
      exact same
    · have same := congrArg (fun (t : (joinExtensions pM).obj d) ↦
          (t.right : simplicialJoin M T ⟶ X)) hb'
      rw [joinExtensionsRestrictTo_app_right, joinExtensionsRestrictTo_app_right] at same
      exact same
  · intro f g hf
    have agree : joined i ≫ f.right = joined j ≫ g.right := by
      have same := congrArg (fun (t : (joinExtensions pK).obj d) ↦
        (t.right : simplicialJoin K T ⟶ X)) hf
      rw [joinExtensionsRestrictTo_app_right, joinExtensionsRestrictTo_app_right] at same
      exact same
    let lift : simplicialJoin P T ⟶ X := H.desc f.right g.right agree
    have lift_a : joined a ≫ lift = f.right := H.inl_desc _ _ _
    have lift_b : joined b ≫ lift = g.right := H.inr_desc _ _ _
    have hLift : simplicialJoinInl P T ≫ lift = p := by
      apply h.hom_ext
      · calc
          a ≫ simplicialJoinInl P T ≫ lift = simplicialJoinInl L T ≫ joined a ≫ lift := by
            simpa only [Category.assoc] using
              congrArg (fun w ↦ w ≫ lift) (simplicialJoinInl_naturality a (𝟙 T)).symm
          _ = pL := by rw [lift_a]; exact Under.w f
          _ = a ≫ p := ha.symm
      · calc
          b ≫ simplicialJoinInl P T ≫ lift = simplicialJoinInl M T ≫ joined b ≫ lift := by
            simpa only [Category.assoc] using
              congrArg (fun w ↦ w ≫ lift) (simplicialJoinInl_naturality b (𝟙 T)).symm
          _ = pM := by rw [lift_b]; exact Under.w g
          _ = b ≫ p := hb.symm
    let v : (joinExtensions p).obj d := Under.homMk lift hLift
    refine ⟨v, Under.UnderMorphism.ext ?_, Under.UnderMorphism.ext ?_⟩
    · rw [joinExtensionsRestrictTo_app_right]
      exact lift_a
    · rw [joinExtensionsRestrictTo_app_right]
      exact lift_b

private def joinExtensionsOverRestrictTo {q : L ⟶ X} {p : K ⟶ X} (k : K ⟶ L) (h : k ≫ q = p) :
    Over.mk (joinExtensionsProjection q) ⟶ Over.mk (joinExtensionsProjection p) :=
  Over.homMk (joinExtensionsRestrictTo k h) (joinExtensionsRestrictTo_projection k h)

/-- The actual restriction of cocones with a fixed target vertex. -/
def coconeFiberRestrictTo {q : L ⟶ X} {p : K ⟶ X} (k : K ⟶ L) (h : k ≫ q = p) (x : X _⦋0⦌) :
    pullback (joinExtensionsProjection q) (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) ⟶
      pullback (joinExtensionsProjection p) (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) :=
  ((Over.pullback (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X)).map (joinExtensionsOverRestrictTo k h)).left

/-- The first strict-fiber projection recovers the actual cocone restriction. -/
theorem coconeFiberRestrictTo_fst {q : L ⟶ X} {p : K ⟶ X} (k : K ⟶ L) (h : k ≫ q = p)
    (x : X _⦋0⦌) :
    coconeFiberRestrictTo k h x ≫ pullback.fst (joinExtensionsProjection p)
      (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) =
      pullback.fst (joinExtensionsProjection q) (SSet.const x) ≫ joinExtensionsRestrictTo k h :=
  pullback.lift_fst _ _ _

/-- The second strict-fiber projection keeps the specified target point. -/
theorem coconeFiberRestrictTo_snd {q : L ⟶ X} {p : K ⟶ X} (k : K ⟶ L) (h : k ≫ q = p)
    (x : X _⦋0⦌) :
    coconeFiberRestrictTo k h x ≫ pullback.snd (joinExtensionsProjection p)
      (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) =
      pullback.snd (joinExtensionsProjection q) (SSet.const x) :=
  pullback.lift_snd _ _ _

/-- Actual restrictions on the strict cocone fibers over any fixed vertex send
pushouts of diagram shapes to pullbacks. -/
theorem isPullback_coconeFiberRestrictTo_of_isPushout
    {i : K ⟶ L} {j : K ⟶ M} {a : L ⟶ P} {b : M ⟶ P} (h : IsPushout i j a b)
    {p : P ⟶ X} {pL : L ⟶ X} {pM : M ⟶ X} {pK : K ⟶ X}
    (ha : a ≫ p = pL) (hb : b ≫ p = pM) (hi : i ≫ pL = pK) (hj : j ≫ pM = pK)
    (x : X _⦋0⦌) :
    IsPullback (coconeFiberRestrictTo a ha x) (coconeFiberRestrictTo b hb x)
      (coconeFiberRestrictTo i hi x) (coconeFiberRestrictTo j hj x) := by
  have square : IsPullback (joinExtensionsOverRestrictTo a ha) (joinExtensionsOverRestrictTo b hb)
      (joinExtensionsOverRestrictTo i hi) (joinExtensionsOverRestrictTo j hj) := by
    apply IsPullback.of_map_of_faithful (Over.forget X)
    exact isPullback_joinExtensionsRestrictTo_of_isPushout h ha hb hi hj
  let F := Over.pullback (SSet.const x : (Δ[0] : SSet.{u}) ⟶ X) ⋙ Over.forget _
  exact square.map F

end

end LeanFormalizations.Quasicategories
