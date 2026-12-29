module

public import Mathlib.AlgebraicTopology.Quasicategory.TwoTruncatedQuasicategory
public import Mathlib.AlgebraicTopology.SimplicialSet.CompStruct

/-!
# Literal horn conditions and separate inverse triangles

Cisinski 1.5.1: the two backward edges in the printed inverse condition
need not be the same edge. In a quasicategory they have equal classes in
the category of edge-homotopy classes, and a specified left inverse can
be equipped with the other triangle while retaining its original left
triangle. The horn restriction properties below use the actual inclusions.
-/

@[expose] public section

open CategoryTheory SSet
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

/-- Surjectivity of the actual inner-horn restriction functions.
The printed dimension n ≥ 2 is written as n + 2. -/
def innerHornRestrictionSurjective (X : SSet.{u}) : Prop :=
  ∀ (n : ℕ) (i : Fin (n + 3)), 0 < i → i < Fin.last (n + 2) →
    Function.Surjective (fun f : (Δ[n + 2] : SSet.{u}) ⟶ X ↦
      (horn (n + 2) i).ι ≫ f)

/-- The original horn-filling definition of an ∞-category. -/
theorem quasicategory_iff_innerHornRestrictionSurjective (X : SSet.{u}) :
    X.Quasicategory ↔ innerHornRestrictionSurjective X := by
  constructor
  · intro hX n i h0 hi s
    let : X.Quasicategory := hX
    obtain ⟨f, hf⟩ := Quasicategory.hornFilling h0 hi s
    exact ⟨f, hf.symm⟩
  · intro h
    constructor
    intro n i s h0 hi
    obtain ⟨f, hf⟩ := h n i h0 hi s
    exact ⟨f, hf.symm⟩

/-- The printed inverse condition, with two possibly different backward edges. -/
def hasSeparateInverseTriangles {X : SSet.{u}} {x y : X _⦋0⦌} (e : Edge x y) : Prop :=
  ∃ g h : Edge y x,
    Nonempty (Edge.CompStruct e g (Edge.id x)) ∧
    Nonempty (Edge.CompStruct h e (Edge.id y))

open Truncated.HomotopyCategory₂ in
/-- Given the two original inverse triangles, retain the supplied left inverse
and its actual triangle. The other triangle is recovered on the same edge,
using equality of edge-homotopy classes, not equality of raw edges. -/
noncomputable def invStructOfSeparateTriangles {X : SSet.{u}} [X.Quasicategory]
    {x y : X _⦋0⦌} {e : Edge x y} {g h : Edge y x}
    (a : Edge.CompStruct e g (Edge.id x))
    (b : Edge.CompStruct h e (Edge.id y)) : e.InvStruct := by
  have left : homMk e.toTruncated ≫ homMk g.toTruncated = 𝟙 _ :=
    a.toTruncated.homotopyCategory₂_fac.trans (homMk_id _)
  have right : homMk h.toTruncated ≫ homMk e.toTruncated = 𝟙 _ :=
    b.toTruncated.homotopyCategory₂_fac.trans (homMk_id _)
  have hg : homMk g.toTruncated = homMk h.toTruncated := by
    calc
      _ = 𝟙 _ ≫ homMk g.toTruncated := (Category.id_comp _).symm
      _ = (homMk h.toTruncated ≫ homMk e.toTruncated) ≫ homMk g.toTruncated := by rw [right]
      _ = homMk h.toTruncated ≫ (homMk e.toTruncated ≫ homMk g.toTruncated) :=
        Category.assoc _ _ _
      _ = _ := by rw [left, Category.comp_id]
  refine ⟨g, a, Edge.CompStruct.ofTruncated (.ofHomotopyCategory₂Fac ?_)⟩
  rw [hg]
  exact b.toTruncated.homotopyCategory₂_fac

/-- The actual supplied inverse edge is retained. -/
theorem invStructOfSeparateTriangles_inv {X : SSet.{u}} [X.Quasicategory]
    {x y : X _⦋0⦌} {e : Edge x y} {g h : Edge y x}
    (a : Edge.CompStruct e g (Edge.id x))
    (b : Edge.CompStruct h e (Edge.id y)) :
    (invStructOfSeparateTriangles a b).inv = g := rfl

/-- The actual supplied first inverse triangle is retained. -/
theorem invStructOfSeparateTriangles_homInvId {X : SSet.{u}} [X.Quasicategory]
    {x y : X _⦋0⦌} {e : Edge x y} {g h : Edge y x}
    (a : Edge.CompStruct e g (Edge.id x))
    (b : Edge.CompStruct h e (Edge.id y)) :
    (invStructOfSeparateTriangles a b).homInvId = a := rfl

/-- Separate inverses in Cisinski and Mathlib's common-inverse structure
represent the same invertibility predicate in a quasicategory. -/
theorem separateInverseTriangles_iff_invStruct {X : SSet.{u}} [X.Quasicategory]
    {x y : X _⦋0⦌} (e : Edge x y) :
    hasSeparateInverseTriangles e ↔ Nonempty e.InvStruct := by
  constructor
  · rintro ⟨g, h, ⟨a⟩, ⟨b⟩⟩
    exact ⟨invStructOfSeparateTriangles a b⟩
  · rintro ⟨I⟩
    exact ⟨I.inv, I.inv, ⟨I.homInvId⟩, ⟨I.invHomId⟩⟩

/-- The printed ∞-groupoid condition: inner-horn filling and the separate
inverse condition for every typed edge. -/
def infinityGroupoidSeparateInverseCondition (X : SSet.{u}) : Prop :=
  innerHornRestrictionSurjective X ∧
    ∀ (x y : X _⦋0⦌) (e : Edge x y), hasSeparateInverseTriangles e

/-- Read the printed ∞-groupoid condition using existing quasicategories and
common inverse witnesses on every 1-simplex. This is a definition
comparison, not the later theorem that ∞-groupoids are Kan. -/
theorem infinityGroupoidSeparateInverseCondition_iff (X : SSet.{u}) :
    infinityGroupoidSeparateInverseCondition X ↔
      X.Quasicategory ∧ ∀ s : X _⦋1⦌, Nonempty (Edge.mk' s).InvStruct := by
  constructor
  · rintro ⟨h, hInv⟩
    have hX : X.Quasicategory := (quasicategory_iff_innerHornRestrictionSurjective X).mpr h
    let : X.Quasicategory := hX
    exact ⟨hX, fun s ↦ (separateInverseTriangles_iff_invStruct (Edge.mk' s)).mp
      (hInv _ _ (Edge.mk' s))⟩
  · rintro ⟨hX, hInv⟩
    let : X.Quasicategory := hX
    refine ⟨(quasicategory_iff_innerHornRestrictionSurjective X).mp hX, ?_⟩
    intro x y e
    apply (separateInverseTriangles_iff_invStruct e).mpr
    obtain ⟨I⟩ := hInv e.edge
    exact ⟨I.ofEq rfl⟩

/-- Surjectivity of every horn restriction in all positive dimensions. -/
def allHornRestrictionSurjective (X : SSet.{u}) : Prop :=
  ∀ (n : ℕ) (i : Fin (n + 2)),
    Function.Surjective (fun f : (Δ[n + 1] : SSet.{u}) ⟶ X ↦
      (horn (n + 1) i).ι ≫ f)

/-- The actual all-horn formulation of the printed Kan-complex definition. -/
theorem kanComplex_iff_allHornRestrictionSurjective (X : SSet.{u}) :
    X.KanComplex ↔ allHornRestrictionSurjective X := by
  constructor
  · intro hX n i s
    let : X.KanComplex := hX
    obtain ⟨f, hf⟩ := KanComplex.hornFilling s
    exact ⟨f, hf.symm⟩
  · intro h
    apply KanComplex.iff.mpr
    intro n i faces compatible
    obtain ⟨s, hs⟩ := compatible.exists_desc
    obtain ⟨f, hf⟩ := h n i s
    change (horn (n + 1) i).ι ≫ f = s at hf
    refine ⟨f, fun j hj ↦ ?_⟩
    rw [← horn.ι_ι i j hj, Category.assoc, hf]
    exact hs j hj

end LeanFormalizations.Quasicategories
