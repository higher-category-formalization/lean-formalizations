module

public import LeanFormalizations.Quasicategories.HomotopyPullbackFullness
public import LeanFormalizations.Quasicategories.HomotopyPullbackConservativity
public import Mathlib.CategoryTheory.Category.Cat.Limit
public import Mathlib.CategoryTheory.Functor.ReflectsIso.Basic

import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
import Mathlib.CategoryTheory.Limits.Types.Pullbacks

/-!
# The homotopy-category comparison for a simplicial pullback

Riehl–Verity, *Elements of ∞-Category Theory*, Definition 3.1.2 and
Lemma 3.1.5. The canonical comparison to the strict pullback in Cat
is bijective on objects, full and conservative for a pullback of
quasicategories along an isofibration. We first work with supplied
pullback squares so that the same argument applies to the fibers in
Proposition 3.6.2.

Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679` supplies
the following constructions and APIs.

- [The canonical pullback comparison](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/HasPullback.lean#L395-L416)
  by Kim Morrison, Markus Himmel, Bhavik Mehta, Andrew Yang, Emily Riehl and
  Calle Sönne (copyright (c) 2018 Kim Morrison).
- [Limits in Cat](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Category/Cat/Limit.lean#L160-L170)
  by Kim Morrison, and [pullbacks of types](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Types/Pullbacks.lean#L200-L214)
  by Kim Morrison and Christian Merten (copyright (c) 2020 Kim Morrison).
- [The nerve](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/Nerve.lean#L164-L205)
  by Joël Riou (copyright (c) 2022 Joël Riou), its
  [adjunction](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/NerveAdjunction.lean#L387-L415)
  and the [homotopy category](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/HomotopyCat.lean#L539-L611)
  by Mario Carneiro, Emily Riehl and Joël Riou (copyright (c) 2024 Mario
  Carneiro and Emily Riehl).
- [Transport along functor equality](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/EqToHom.lean#L281-L286)
  by Reid Barton and Kim Morrison (copyright (c) 2018 Reid Barton).

All rights reserved. Mathlib is licensed under Apache-2.0
(see `LICENSES/Mathlib-Apache-2.0.txt`). Original contributions
are licensed under MIT OR Apache-2.0.
-/

public section

open CategoryTheory Limits Opposite SSet
open scoped Simplicial

universe u v

namespace LeanFormalizations.Quasicategories

/-- The two projections of a strict categorical pullback jointly detect
equality of parallel arrows. -/
theorem hom_ext_of_isPullback_cat {Q A E B : Cat.{u, u}}
    {l : Q ⟶ A} {r : Q ⟶ E} {f : A ⟶ B} {p : E ⟶ B}
    (sq : IsPullback l r f p) {x y : Q} {s t : x ⟶ y}
    (hl : l.toFunctor.map s = l.toFunctor.map t)
    (hr : r.toFunctor.map s = r.toFunctor.map t) : s = t := by
  have he : nerve.edgeMk s = nerve.edgeMk t := by
    apply Edge.ext
    apply Types.ext_of_isPullback ((sq.map nerveFunctor).app (op ⦋1⦌))
    · exact (nerveMap_app_mk₁ l.toFunctor s).trans
        ((congrArg ComposableArrows.mk₁ hl).trans (nerveMap_app_mk₁ l.toFunctor t).symm)
    · exact (nerveMap_app_mk₁ r.toFunctor s).trans
        ((congrArg ComposableArrows.mk₁ hr).trans (nerveMap_app_mk₁ r.toFunctor t).symm)
  exact (nerve.homEquiv_edgeMk s).symm.trans
    ((congrArg nerve.homEquiv he).trans (nerve.homEquiv_edgeMk t))

/-- Surjective on objects, full and conservative (Elements 3.1.2). -/
structure IsSmothering {C : Type u} {D : Type v} [Category C] [Category D] (F : C ⥤ D) : Prop where
  /-- Every object has a strict preimage. -/
  surjective : Function.Surjective F.obj
  /-- Every arrow between image objects lifts. -/
  full : F.Full
  /-- An arrow is invertible if its image is. -/
  reflectsIsomorphisms : F.ReflectsIsomorphisms

namespace HomotopyPullback

variable {P A E B : SSet.{u}} {a : P ⟶ A} {b : P ⟶ E} {f : A ⟶ B} {p : E ⟶ B}
  (sq : IsPullback a b f p) {Q : Cat.{u, u}}
  {l : Q ⟶ hoFunctor.obj A} {r : Q ⟶ hoFunctor.obj E}
  (sc : IsPullback l r (hoFunctor.map f) (hoFunctor.map p))
  (T : hoFunctor.obj P ⟶ Q)
  (hl : T ≫ l = hoFunctor.map a) (hr : T ≫ r = hoFunctor.map b)

include sq sc hl hr in
/-- The object map compares two pullbacks of the sets of vertices.
No fibration or quasicategory assumptions are needed here. -/
theorem bijective_obj : Function.Bijective T.toFunctor.obj := by
  have h₁ (x : P.HomotopyCategory) :
      l.toFunctor.obj (T.toFunctor.obj x) = (mapHomotopyCategory a).obj x :=
    Functor.congr_obj (congrArg Cat.Hom.toFunctor hl) x
  have h₂ (x : P.HomotopyCategory) :
      r.toFunctor.obj (T.toFunctor.obj x) = (mapHomotopyCategory b).obj x :=
    Functor.congr_obj (congrArg Cat.Hom.toFunctor hr) x
  constructor
  · intro x y h
    apply HomotopyCategory.objEquiv.injective
    apply Types.ext_of_isPullback (sq.app (op ⦋0⦌))
    · exact congrArg HomotopyCategory.objEquiv
        ((h₁ x).symm.trans ((congrArg l.toFunctor.obj h).trans (h₁ y)))
    · exact congrArg HomotopyCategory.objEquiv
        ((h₂ x).symm.trans ((congrArg r.toFunctor.obj h).trans (h₂ y)))
  · intro z
    have hw := Functor.congr_obj (congrArg Cat.Hom.toFunctor sc.w) z
    obtain ⟨x, hx, hy⟩ := Types.exists_of_isPullback (sq.app (op ⦋0⦌))
      (HomotopyCategory.objEquiv (l.toFunctor.obj z))
      (HomotopyCategory.objEquiv (r.toFunctor.obj z))
      (congrArg HomotopyCategory.objEquiv hw)
    refine ⟨HomotopyCategory.mk x, Types.ext_of_isPullback (sc.map Cat.objects) ?_ ?_⟩
    · exact (h₁ _).trans (congrArg HomotopyCategory.mk hx)
    · exact (h₂ _).trans (congrArg HomotopyCategory.mk hy)

/-- The comparison to the chosen categorical pullback from the homotopy
category of a supplied simplicial pullback. -/
@[expose] noncomputable def comparison :
    hoFunctor.obj P ⟶ pullback (hoFunctor.map f) (hoFunctor.map p) :=
  pullback.lift (hoFunctor.map a) (hoFunctor.map b)
    (by rw [← hoFunctor.map_comp, ← hoFunctor.map_comp, sq.w])

@[reassoc (attr := simp)]
theorem comparison_fst :
    comparison sq ≫ pullback.fst _ _ = hoFunctor.map a :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem comparison_snd :
    comparison sq ≫ pullback.snd _ _ = hoFunctor.map b :=
  pullback.lift_snd _ _ _

-- State the lifting property for a pair of functors so that the two
-- comparison equations can rewrite the entire pair before choosing arrows.
private def LiftPair (L : P.HomotopyCategory ⥤ A.HomotopyCategory)
    (R : P.HomotopyCategory ⥤ E.HomotopyCategory) (f : A ⟶ B) (p : E ⟶ B) : Prop :=
  ∀ {x y : P.HomotopyCategory} (α : L.obj x ⟶ L.obj y) (ε : R.obj x ⟶ R.obj y)
    (hx : (mapHomotopyCategory f).obj (L.obj x) = (mapHomotopyCategory p).obj (R.obj x))
    (hy : (mapHomotopyCategory f).obj (L.obj y) = (mapHomotopyCategory p).obj (R.obj y)),
    (mapHomotopyCategory f).map α ≫ eqToHom hy =
      eqToHom hx ≫ (mapHomotopyCategory p).map ε →
    ∃ t : x ⟶ y, L.map t = α ∧ R.map t = ε

variable [A.Quasicategory] [B.Quasicategory]

include sq sc hl hr in
/-- An inner fibration suffices for fullness of the comparison. -/
theorem full [InnerFibration p] : T.toFunctor.Full := by
  let : E.Quasicategory := quasicategory_of_innerFibration p
  have lift : LiftPair (P := P) (T.toFunctor ⋙ l.toFunctor) (T.toFunctor ⋙ r.toFunctor) f p := by
    rw [← Cat.Hom.comp_toFunctor, ← Cat.Hom.comp_toFunctor, hl, hr]
    intro x y α ε hx hy h
    exact exists_hom_of_isPullback_of_innerFibration sq
      (x := HomotopyCategory.objEquiv x) (y := HomotopyCategory.objEquiv y) α ε h
  constructor
  intro x y k
  have w := congrArg Cat.Hom.toFunctor sc.w
  have hw := Functor.congr_hom w k
  obtain ⟨t, ha, hb⟩ := lift (x := x) (y := y) (l.toFunctor.map k) (r.toFunctor.map k)
    (Functor.congr_obj w _) (Functor.congr_obj w _) (by
      change (l ≫ hoFunctor.map f).toFunctor.map k ≫ _ =
        _ ≫ (r ≫ hoFunctor.map p).toFunctor.map k
      rw [hw]
      simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id])
  exact ⟨t, hom_ext_of_isPullback_cat sc ha hb⟩

include sq hl hr in
/-- Joint detection by the projections implies conservativity for any
factorization through two functors. -/
theorem reflectsIsomorphisms (hp : quasicategoryIsofibrations p) :
    T.toFunctor.ReflectsIsomorphisms := by
  constructor
  intro x y t h
  apply (isIso_iff_of_isPullback_of_quasicategoryIsofibrations sq hp t).mpr
  constructor
  · change IsIso ((hoFunctor.map a).toFunctor.map t)
    rw [← hl]
    exact l.toFunctor.map_isIso _
  · change IsIso ((hoFunctor.map b).toFunctor.map t)
    rw [← hr]
    exact r.toFunctor.map_isIso _

include sq sc hl hr in
/-- A comparison with the specified projections into any strict categorical
pullback is bijective on objects and smothering. -/
theorem bijective_and_isSmothering (hp : quasicategoryIsofibrations p) :
    Function.Bijective T.toFunctor.obj ∧ IsSmothering T.toFunctor := by
  let : InnerFibration p := ((quasicategoryIsofibrations_iff _).mp hp).1
  have hb := bijective_obj sq sc T hl hr
  exact ⟨hb, hb.2, full sq sc T hl hr, reflectsIsomorphisms sq T hl hr hp⟩

/-- The supplied pullback comparison is bijective on objects and smothering. -/
theorem comparison_isSmothering (hp : quasicategoryIsofibrations p) :
    Function.Bijective (comparison sq).toFunctor.obj ∧ IsSmothering (comparison sq).toFunctor :=
  bijective_and_isSmothering sq (IsPullback.of_hasPullback _ _) _
    (comparison_fst sq) (comparison_snd sq) hp

end HomotopyPullback

/-- Elements 3.1.5. The canonical comparison for a pullback along an
isofibration of quasicategories is bijective on objects and smothering. -/
theorem pullbackComparison_hoFunctor_isSmothering {A E B : SSet.{u}}
    [A.Quasicategory] [B.Quasicategory] (f : A ⟶ B) (p : E ⟶ B)
    (hp : quasicategoryIsofibrations p) :
    Function.Bijective (pullbackComparison hoFunctor f p).toFunctor.obj ∧
      IsSmothering (pullbackComparison hoFunctor f p).toFunctor :=
  HomotopyPullback.comparison_isSmothering (IsPullback.of_hasPullback f p) hp

end LeanFormalizations.Quasicategories
