module

public import LeanFormalizations.Quasicategories.OvercategoryRestriction
public import LeanFormalizations.Quasicategories.UndercategoryRestriction
public import Mathlib.CategoryTheory.LiftingProperties.Basic

/-!
# Transfer of lifts between the two joined restrictions

A square for an overcategory restriction supplies two compatible maps out
of joined simplicial sets. Transposing their free faces gives a square for
the undercategory restriction with the two shape maps interchanged.
Transposing a diagonal back gives a lift of the original square.

See Lurie, *Higher Topos Theory*, Definition 1.2.8.1 and Proposition 1.2.9.2.
The transfer applies to Proposition 2.1.2.1 and the representable limit
comparison of Cnossen, *Stable Homotopy Theory and Higher Algebra*,
Definition 1.7.1.
-/

public section

open CategoryTheory
open scoped CategoryTheory.Prod

universe u

namespace LeanFormalizations.Quasicategories

/-- Lifting the right shape map against every corresponding undercategory
restriction supplies left-shape lifts against the overcategory restriction. -/
theorem hasLiftingProperty_leftJoinExtensionsRestrict_of_joinExtensionsRestrict
    {A B K L X : SSet.{u}} (j : A ⟶ B) (i : K ⟶ L) (p : L ⟶ X)
    (h : ∀ q : B ⟶ X, HasLiftingProperty i (joinExtensionsRestrict j q)) :
    HasLiftingProperty j (leftJoinExtensionsRestrict i p) := by
  refine ⟨fun {f g} sq ↦ ?_⟩
  let rL := simplicialJoinUnderRightAdjunction L
  let rK := simplicialJoinUnderRightAdjunction K
  let a := (rL.homEquiv A (Under.mk p)).symm f
  let b := (rK.homEquiv B (Under.mk (i ≫ p))).symm g
  have ha : rL.homEquiv A (Under.mk p) a = f :=
    (rL.homEquiv A (Under.mk p)).apply_symm_apply f
  have hb : rK.homEquiv B (Under.mk (i ≫ p)) b = g :=
    (rK.homEquiv B (Under.mk (i ≫ p))).apply_symm_apply g
  have agree : restrictJoinUnderRight i p a = (simplicialJoinUnderRight K).map j ≫ b := by
    apply (rK.homEquiv A (Under.mk (i ≫ p))).injective
    rw [← leftJoinExtensionsRestrict_homEquiv, rK.homEquiv_naturality_left, ha, hb]
    exact sq.w
  have joinAgreement :
      simplicialJoinBifunctor.map (𝟙 A ×ₘ i) ≫ a.right =
        simplicialJoinBifunctor.map (j ×ₘ 𝟙 K) ≫ b.right :=
    congrArg Under.Hom.right agree
  let q : B ⟶ X := simplicialJoinInl B K ≫ b.right
  have faceAgreement : simplicialJoinInl A L ≫ a.right = j ≫ q := by
    have hleft : simplicialJoinInl A K ≫ simplicialJoinBifunctor.map (𝟙 A ×ₘ i) =
        simplicialJoinInl A L := by simpa using simplicialJoinInl_naturality (𝟙 A) i
    have hright := simplicialJoinInl_naturality j (𝟙 K)
    calc
      simplicialJoinInl A L ≫ a.right =
          simplicialJoinInl A K ≫ (simplicialJoinBifunctor.map (𝟙 A ×ₘ i) ≫ a.right) :=
        (congrArg (· ≫ a.right) hleft.symm).trans (Category.assoc _ _ _)
      _ = simplicialJoinInl A K ≫ (simplicialJoinBifunctor.map (j ×ₘ 𝟙 K) ≫ b.right) :=
        congrArg (simplicialJoinInl A K ≫ ·) joinAgreement
      _ = j ≫ q := (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ b.right) hright).trans (Category.assoc _ _ _))
  let lA := simplicialJoinUnderLeftAdjunction A
  let lB := simplicialJoinUnderLeftAdjunction B
  let a' : (simplicialJoinUnderLeft A).obj L ⟶ Under.mk (j ≫ q) :=
    Under.homMk a.right faceAgreement
  let b' : (simplicialJoinUnderLeft B).obj K ⟶ Under.mk q :=
    Under.homMk b.right rfl
  let top := lB.homEquiv K (Under.mk q) b'
  let bottom := lA.homEquiv L (Under.mk (j ≫ q)) a'
  let sq' : CommSq top i (joinExtensionsRestrict j q) bottom := ⟨by
    change lB.homEquiv K (Under.mk q) b' ≫ joinExtensionsRestrict j q =
      i ≫ lA.homEquiv L (Under.mk (j ≫ q)) a'
    rw [joinExtensionsRestrict_homEquiv, ← lA.homEquiv_naturality_left]
    exact congrArg (lA.homEquiv K (Under.mk (j ≫ q)))
      (Under.UnderMorphism.ext joinAgreement.symm)⟩
  let : sq'.HasLift := (h q).sq_hasLift sq'
  let d := (lB.homEquiv L (Under.mk q)).symm sq'.lift
  have hd : lB.homEquiv L (Under.mk q) d = sq'.lift :=
    (lB.homEquiv L (Under.mk q)).apply_symm_apply sq'.lift
  have dk : (simplicialJoinUnderLeft B).map i ≫ d = b' := by
    apply (lB.homEquiv K (Under.mk q)).injective
    rw [lB.homEquiv_naturality_left, hd]
    exact sq'.fac_left
  have da : restrictJoinUnderLeft j q d = a' := by
    apply (lA.homEquiv L (Under.mk (j ≫ q))).injective
    rw [← joinExtensionsRestrict_homEquiv, hd]
    exact sq'.fac_right
  have hL : simplicialJoinInr B L ≫ d.right = p := by
    have hface : simplicialJoinInr A L ≫ simplicialJoinBifunctor.map (j ×ₘ 𝟙 L) =
        simplicialJoinInr B L := by simpa using simplicialJoinInr_naturality j (𝟙 L)
    calc
      simplicialJoinInr B L ≫ d.right =
          simplicialJoinInr A L ≫ (simplicialJoinBifunctor.map (j ×ₘ 𝟙 L) ≫ d.right) :=
        (congrArg (· ≫ d.right) hface.symm).trans (Category.assoc _ _ _)
      _ = simplicialJoinInr A L ≫ a.right :=
        congrArg (simplicialJoinInr A L ≫ ·) (congrArg Under.Hom.right da)
      _ = p := Under.w a
  let out : (simplicialJoinUnderRight L).obj B ⟶ Under.mk p := Under.homMk d.right hL
  let lift := rL.homEquiv B (Under.mk p) out
  refine CommSq.HasLift.mk' ⟨lift, ?_, ?_⟩
  · have eq : (simplicialJoinUnderRight L).map j ≫ out = a := by
      apply Under.UnderMorphism.ext
      change simplicialJoinBifunctor.map (j ×ₘ 𝟙 L) ≫ d.right = a.right
      exact congrArg Under.Hom.right da
    exact (rL.homEquiv_naturality_left j out).symm.trans
      ((congrArg (rL.homEquiv A (Under.mk p)) eq).trans ha)
  · have eq : restrictJoinUnderRight i p out = b := by
      apply Under.UnderMorphism.ext
      change simplicialJoinBifunctor.map (𝟙 B ×ₘ i) ≫ d.right = b.right
      exact congrArg Under.Hom.right dk
    exact (leftJoinExtensionsRestrict_homEquiv i p out).trans
      ((congrArg (rK.homEquiv B (Under.mk (i ≫ p))) eq).trans hb)

end LeanFormalizations.Quasicategories
