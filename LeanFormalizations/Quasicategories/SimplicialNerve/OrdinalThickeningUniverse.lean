/-
Copyright (c) 2026 The Lean Formalizations contributors. All rights reserved.
Copyright (c) 2024 Dagur Asgeirsson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Lean Formalizations contributors

The path image functor adapts `SimplicialThickening.functorMap` by Dagur Asgeirsson
to separate source and target universes and retains the upstream Apache-2.0 license.
Source: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialNerve.lean
-/
module

public import LeanFormalizations.Quasicategories.SimplicialNerve.OrdinalThickening

/-!
# Lifting the mapping simplicial sets of an ordinal thickening

The hom simplicial sets of the thickening are nerves of posets of paths. Relabeling the
underlying ordinals across a universe lift gives a degreewise equivalence of chains of
paths. The resulting simplicial isomorphism is natural in every simplex operator.
-/

public section

universe u v

open CategoryTheory EnrichedCategory Opposite Simplicial

namespace CategoryTheory.SimplicialThickening

/-- Relabel paths by a monotone map between linear orders in possibly distinct universes.
In the same universe this is the path functor underlying `SimplicialThickening.functor`. -/
private def relabelPath {J K : Type*} [LinearOrder J] [LinearOrder K]
    (f : J →o K) (i j : J) : Path i j ⥤ Path (f i) (f j) where
  obj p := ⟨f '' p.I, Set.mem_image_of_mem f p.left, Set.mem_image_of_mem f p.right,
    by rintro _ ⟨k, hk, rfl⟩; exact f.monotone (p.left_le k hk),
    by rintro _ ⟨k, hk, rfl⟩; exact f.monotone (p.le_right k hk)⟩
  map a := ⟨⟨⟨Set.image_mono a.1.1.1⟩⟩⟩

private def relabelOrdinal (n : ℕ) : ULift.{u} (Fin (n + 1)) →o ULift.{v} (Fin (n + 1)) :=
  ⟨fun a ↦ ⟨a.down⟩, fun _ _ h ↦ h⟩

private def ordinalPaths (n : ℕ) (i j : Fin (n + 1)) :
    Path (ULift.up.{u} i) (ULift.up.{u} j) ⥤ Path (ULift.up.{v} i) (ULift.up.{v} j) :=
  relabelPath (relabelOrdinal.{u, v} n) ⟨i⟩ ⟨j⟩

private theorem ordinalPaths_roundtrip (n : ℕ) (i j : Fin (n + 1)) :
    ordinalPaths.{u, v} n i j ⋙ ordinalPaths.{v, u} n i j = 𝟭 _ := by
  refine Functor.ext (fun p ↦ Path.ext ?_) (by intros; apply Subsingleton.elim)
  change relabelOrdinal.{v, u} n '' (relabelOrdinal.{u, v} n '' p.I) = p.I
  rw [Set.image_image]
  exact Set.image_id _

/-- The lifted hom of the small-universe ordinal thickening is the hom of the
large-universe ordinal thickening at the same endpoints. -/
def uliftOrdinalHomIso (n : ℕ) (i j : Fin (n + 1)) :
    (SSet.uliftFunctor.{v, u}).obj
      ((⟨ULift.up.{u} i⟩ : SimplicialThickening _) ⟶[SSet.{u}] ⟨ULift.up.{u} j⟩) ≅
      ((⟨ULift.up.{max u v} i⟩ : SimplicialThickening _) ⟶[SSet.{max u v}]
        ⟨ULift.up.{max u v} j⟩) :=
  NatIso.ofComponents (fun d ↦
    let lowToHigh := ordinalPaths.{u, max u v} n i j
    let highToLow := ordinalPaths.{max u v, u} n i j
    let e : ULift.{v} (ComposableArrows (Path (ULift.up.{u} i) (ULift.up.{u} j)) d.unop.len) ≃
        ComposableArrows (Path (ULift.up.{max u v} i) (ULift.up.{max u v} j)) d.unop.len := {
      toFun a := a.down ⋙ lowToHigh
      invFun a := ⟨a ⋙ highToLow⟩
      left_inv a := ULift.ext (by
        change a.down ⋙ (lowToHigh ⋙ highToLow) = a.down
        rw [ordinalPaths_roundtrip, Functor.comp_id])
      right_inv a := by
        change a ⋙ (highToLow ⋙ lowToHigh) = a
        rw [ordinalPaths_roundtrip, Functor.comp_id] }
    e.toIso) (fun _ ↦ rfl)

/-- Each path of a lifted chain is sent to its image under the canonical ordinal relabeling. -/
theorem uliftOrdinalHomIso_hom_app_obj_I (n : ℕ) (i j : Fin (n + 1))
    (d : SimplexCategoryᵒᵖ)
    (a : ULift.{v} (ComposableArrows (Path (ULift.up.{u} i) (ULift.up.{u} j)) d.unop.len))
    (k : Fin (d.unop.len + 1)) :
    (((uliftOrdinalHomIso.{u, v} n i j).hom.app d a).obj k).I =
      (fun x : ULift.{u} (Fin (n + 1)) ↦ ULift.up.{max u v} x.down) '' (a.down.obj k).I := by
  change relabelOrdinal.{u, max u v} n '' (a.down.obj k).I = _
  rfl

/-- The hom comparison commutes with every simplex operator, acting by image on paths. -/
theorem uliftOrdinalHomIso_naturality {n m : ℕ} (f : ⦋n⦌ ⟶ ⦋m⦌)
    (i j : Fin (n + 1)) :
    (SSet.uliftFunctor.{v, u}).map
      ((functor f.toOrderHom.uliftMap).map ⟨ULift.up.{u} i⟩ ⟨ULift.up.{u} j⟩) ≫
        (uliftOrdinalHomIso.{u, v} m (f.toOrderHom i) (f.toOrderHom j)).hom =
      (uliftOrdinalHomIso.{u, v} n i j).hom ≫
        (functor f.toOrderHom.uliftMap).map ⟨ULift.up.{max u v} i⟩ ⟨ULift.up.{max u v} j⟩ := by
  apply NatTrans.ext
  funext d
  apply ConcreteCategory.hom_ext
  intro a
  change (a.down ⋙ functorMap f.toOrderHom.uliftMap ⟨ULift.up.{u} i⟩ ⟨ULift.up.{u} j⟩) ⋙
      ordinalPaths.{u, max u v} m (f.toOrderHom i) (f.toOrderHom j) =
    (a.down ⋙ ordinalPaths.{u, max u v} n i j) ⋙
      functorMap f.toOrderHom.uliftMap ⟨ULift.up.{max u v} i⟩ ⟨ULift.up.{max u v} j⟩
  refine Functor.ext (fun k ↦ Path.ext ?_) (by intros; apply Subsingleton.elim)
  change relabelOrdinal.{u, max u v} m '' (f.toOrderHom.uliftMap '' (a.down.obj k).I) =
    f.toOrderHom.uliftMap '' (relabelOrdinal.{u, max u v} n '' (a.down.obj k).I)
  rw [Set.image_image, Set.image_image]
  rfl

end CategoryTheory.SimplicialThickening

end
