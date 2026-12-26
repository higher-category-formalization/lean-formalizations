module

public import LeanFormalizations.Quasicategories.TwoPointShapes
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback

/-!
# Maps out of an end-to-end wedge

The joint of two beads is not an external endpoint of their wedge. A map under
`∂Δ[1]` fixes the two external endpoints; its value at the joint is free and is
shared by the two restrictions ([HHR §6.1](https://arxiv.org/pdf/2111.00069v2#page=34)).
-/

@[expose] public section
open CategoryTheory Limits Opposite SSet
open scoped Simplicial
universe u
namespace LeanFormalizations.Quasicategories.TwoPoint
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable (A B Z : Obj.{u})

/-- Glue the target of `A` to the source of `B`; retain the other two marked points. -/
abbrev wedge : Obj.{u} := mark (src A ≫ pushout.inl (tgt A) (src B)) (tgt B ≫ pushout.inr (tgt A) (src B))

abbrev first : A.right ⟶ (wedge A B).right := pushout.inl (tgt A) (src B)
abbrev second : B.right ⟶ (wedge A B).right := pushout.inr (tgt A) (src B)

theorem joint_eq : tgt A ≫ first A B = src B ≫ second A B := pushout.condition

/-- The two marked restrictions, including their common middle vertex (as a point map). -/
structure Pieces where
  middle : (Δ[0] : SSet.{u}) ⟶ Z.right
  left : A.right ⟶ Z.right
  right : B.right ⟶ Z.right
  start : src A ≫ left = src Z
  meetLeft : tgt A ≫ left = middle
  meetRight : src B ≫ right = middle
  stop : tgt B ≫ right = tgt Z

variable {A B Z}

@[ext] theorem Pieces.ext {a b : Pieces A B Z} (hl : a.left = b.left) (hr : a.right = b.right) : a = b := by
  have hm := a.meetLeft.symm.trans ((congrArg (tgt A ≫ ·) hl).trans b.meetLeft)
  cases a; cases b; congr

/-- The first restriction as a morphism preserving both ends, with the new target mark. -/
def Pieces.leftPointed (a : Pieces A B Z) : A ⟶ mark (src Z) a.middle :=
  (homEquiv _ _).symm ⟨a.left, by simpa only [src_mark] using a.start, by simpa only [tgt_mark] using a.meetLeft⟩
/-- The second restriction starts at exactly the same middle vertex. -/
def Pieces.rightPointed (a : Pieces A B Z) : B ⟶ mark a.middle (tgt Z) :=
  (homEquiv _ _).symm ⟨a.right, by simpa only [src_mark] using a.meetRight, by simpa only [tgt_mark] using a.stop⟩

variable (A B Z)

/-- All (not just invertible) maps from the wedge are recovered from their two old legs. -/
def wedgeEquiv : (wedge A B ⟶ Z) ≃ Pieces A B Z where
  toFun f :=
    { middle := (tgt A ≫ first A B) ≫ f.right
      left := first A B ≫ f.right
      right := second A B ≫ f.right
      start := by simpa only [wedge, src_mark, first, Category.assoc] using src_map f
      meetLeft := (Category.assoc ..).symm
      meetRight := by rw [← Category.assoc, joint_eq]
      stop := by simpa only [wedge, tgt_mark, second, Category.assoc] using tgt_map f }
  invFun a :=
    let m := pushout.desc a.left a.right (a.meetLeft.trans a.meetRight.symm)
    (homEquiv _ _).symm ⟨m, by
      change src (mark _ _) ≫ m = _
      rw [src_mark, Category.assoc, pushout.inl_desc]; exact a.start, by
      change tgt (mark _ _) ≫ m = _
      rw [tgt_mark, Category.assoc, pushout.inr_desc]; exact a.stop⟩
  left_inv f := by apply Under.UnderMorphism.ext; apply pushout.hom_ext <;> simp [homEquiv, first, second]
  right_inv a := by apply Pieces.ext <;> simp [homEquiv, first, second]

@[simp] theorem wedgeEquiv_left (f : wedge A B ⟶ Z) : (wedgeEquiv A B Z f).left = first A B ≫ f.right := rfl
@[simp] theorem wedgeEquiv_right (f : wedge A B ⟶ Z) : (wedgeEquiv A B Z f).right = second A B ≫ f.right := rfl

theorem wedgeEquiv_middle_post {Z' : Obj.{u}} (f : wedge A B ⟶ Z) (h : Z ⟶ Z') :
    (wedgeEquiv A B Z' (f ≫ h)).middle = (wedgeEquiv A B Z f).middle ≫ h.right := (Category.assoc ..).symm

end
end LeanFormalizations.Quasicategories.TwoPoint
