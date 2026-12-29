module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Cospan
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Cat
public import Mathlib.CategoryTheory.Bicategory.Opposites

/-!
# The cospan adjunctions under the point

[Elements B.5.i](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=449), using the diagrams of
[Exercise 2.3.iv](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=71). The distinguished arm
survives. All the other arms map to the identity of the terminal vertex.
Work in the 1-opposite of Cat, the variance used to act on cotensors.

Mathlib's [wide pullback shapes](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/WidePullbacks.lean#L43-L136)
are by Bhavik Mehta and Jakob von Raumer (copyright 2020 Bhavik Mehta),
[walking cospans](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/Cospan.lean#L38-L98)
by Kim Morrison, Markus Himmel and Bhavik Mehta (copyright 2018 Kim Morrison),
[opposite bicategories](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Opposites.lean#L42-L166)
by Calle Sönne, and [adjunctions in Cat](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Adjunction/Cat.lean#L32-L42)
by Joël Riou. Mathlib is licensed under Apache-2.0 (see
`LICENSES/Mathlib-Apache-2.0.txt`).
-/

@[expose] public section

open CategoryTheory Limits Bicategory Opposite

universe v

namespace LeanFormalizations.InfinityCosmos.CospanCollapses

open WidePullbackShape

noncomputable section

/-- The category with one generating arrow, in the same universe as the arms. -/
abbrev Interval := WidePullbackShape PUnit.{v+1}

variable {J : Type v} (j : J)

/-- Image of the outer vertex of the i-th arm. -/
def tip (i : J) : Interval.{v} := by
  classical
  exact if i = j then some PUnit.unit else none

/-- Image of the generating morphism on the i-th arm. -/
def leg (i : J) : tip j i ⟶ (none : Interval.{v}) := by
  unfold tip
  split
  · exact Hom.term _
  · exact 𝟙 _

/-- Collapse every arm other than j. -/
def collapse : WidePullbackShape J ⥤ Interval.{v} :=
  wideCospan none (tip j) (leg j)

/-- Include the arrow as the distinguished arm. -/
def arm : Interval.{v} ⥤ WidePullbackShape J :=
  wideCospan none (fun _ ↦ some j) (fun _ ↦ Hom.term j)

/-- Include the initial vertex of the interval. -/
def zero : PUnit.{v+1} ⥤ Interval.{v} :=
  (Functor.const _).obj (some PUnit.unit)

/-- Unique functor to the point. -/
def point (D : Type v) [SmallCategory D] : D ⥤ PUnit.{v+1} :=
  (Functor.const _).obj PUnit.unit

theorem tip_self : tip j j = some PUnit.unit := by simp [tip]

theorem tip_other {i : J} (h : i ≠ j) : tip j i = none := by simp [tip, h]

/-- On the distinguished arm the map is the generating arrow. -/
theorem keeps :
    (collapse j).map (Hom.term j) = eqToHom (tip_self j) ≫ Hom.term PUnit.unit := by
  exact Subsingleton.elim _ _

/-- Each other generating arrow becomes the identity up to endpoint equality. -/
theorem collapses {i : J} (h : i ≠ j) :
    (collapse j).map (Hom.term i) = eqToHom (tip_other j h) := by
  exact Subsingleton.elim _ _

/-- In particular this collapse is a split surjection of categories. -/
theorem section_collapse : arm j ⋙ collapse j = 𝟭 Interval.{v} := by
  refine Functor.ext ?_ ?_
  · rintro (_ | ⟨⟩)
    · rfl
    · exact tip_self j
  · intros; exact Subsingleton.elim _ _

/-- Unit at every vertex, using the arm to the tip at collapsed vertices. -/
def incl : 𝟭 (WidePullbackShape J) ⟶ collapse j ⋙ arm j where
  app x := by
    cases x with
    | none => exact 𝟙 _
    | some i =>
      change (show WidePullbackShape J from some i) ⟶ (arm j).obj (tip j i)
      by_cases h : i = j
      · subst i
        rw [tip_self]
        exact 𝟙 _
      · rw [tip_other j h]
        exact Hom.term i
  naturality _ _ _ := Subsingleton.elim _ _


private theorem thin {S T : Type v} [SmallCategory S] [SmallCategory T] [Quiver.IsThin T]
    {f g : (Opposite.op (Cat.of T)) ⟶ (Opposite.op (Cat.of S))} (x y : f ⟶ g) : x = y := by
  cases x with
  | op2' x =>
    cases y with
    | op2' y =>
      congr 1
      apply Cat.Hom₂.ext
      ext i
      exact Subsingleton.elim _ _

/-- In the 1-opposite the section is left adjoint to the collapse. -/
def collapseAdjunction :
    Bicategory.Adjunction (arm j).toCatHom.op (collapse j).toCatHom.op where
  unit := ⟨⟨incl j⟩⟩
  counit := ⟨⟨eqToHom (section_collapse j)⟩⟩
  left_triangle := by apply thin
  right_triangle := by apply thin

/-- The unique arrow out of the initial vertex to each interval object. -/
def fromZero : point Interval.{v} ⋙ zero ⟶ 𝟭 _ where
  app x := by
    cases x with
    | none => exact Hom.term PUnit.unit
    | some t => cases t; exact 𝟙 _
  naturality _ _ _ := Subsingleton.elim _ _

/-- The second adjunction in B.5.1, induced by the initial interval vertex. -/
def pointAdjunction :
    Bicategory.Adjunction (point Interval.{v}).toCatHom.op (zero.{v}).toCatHom.op where
  unit := ⟨⟨𝟙 _⟩⟩
  counit := ⟨⟨fromZero⟩⟩
  left_triangle := by apply thin
  right_triangle := by apply thin

/-- Both triangles commute strictly. -/
theorem triangles :
    (point (WidePullbackShape J)).toCatHom.op ≫ (arm j).toCatHom.op =
        (point Interval.{v}).toCatHom.op ∧
      (point Interval.{v}).toCatHom.op ≫ (collapse j).toCatHom.op =
        (point (WidePullbackShape J)).toCatHom.op :=
  ⟨rfl, rfl⟩

/-- The unit restricts to the identity under the point. -/
theorem unit_under :
    (point (WidePullbackShape J)).toCatHom.op ◁ (collapseAdjunction j).unit =
      𝟙 (point (WidePullbackShape J)).toCatHom.op := by
  apply thin

/-- The counit restricts to the identity under the point. -/
theorem counit_under :
    (point Interval.{v}).toCatHom.op ◁ (collapseAdjunction j).counit =
      𝟙 (point Interval.{v}).toCatHom.op := by
  apply thin

end

end LeanFormalizations.InfinityCosmos.CospanCollapses
