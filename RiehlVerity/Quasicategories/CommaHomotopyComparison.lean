module

public import LeanFormalizations.Quasicategories.ArrowHomotopySmothering
public import LeanFormalizations.Quasicategories.CylinderEndpointInnerFibration
public import Mathlib.CategoryTheory.Comma.Basic

/-!
# Homotopy categories of comma quasicategories

[Riehl–Verity, *Elements of ∞-Category Theory*, Lemma 3.1.7, pp.67–68](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=81).

Use source then target, swapping both products in the displayed pullback
to agree with `arrowEndpoints`. A vertex gives an arrow from f(b) to g(c).
An ordinary comma morphism gives two base maps and a square between the
represented edges. Lift the square with its endpoints fixed, then lift
the compatible pair through the simplicial pullback.

Mathlib [homotopy category of a product](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/HoFunctorMonoidal.lean#L126-L135)
and [its equivalence](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/HoFunctorMonoidal.lean#L217-L242)
by Joël Riou (copyright 2025),
[comma categories](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Comma/Basic.lean#L50-L180)
by Kim Morrison, Johan Commelin and Bhavik Mehta (copyright 2018 Kim Morrison)
and [arrows](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Comma/Arrow.lean#L74-L143)
by Markus Himmel (copyright 2020). Apache-2.0, see
`LICENSES/Mathlib-Apache-2.0.txt`.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory Opposite SSet
open CartesianMonoidalCategory (fst snd)
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories.CommaHomotopyComparison

noncomputable section

variable {A B C : SSet.{u}}

private def pair (B C : SSet.{u}) :
    (B ⊗ C).HomotopyCategory ⥤ B.HomotopyCategory × C.HomotopyCategory :=
  (mapHomotopyCategory (fst B C)).prod' (mapHomotopyCategory (snd B C))

private theorem pair_equiv (B C : SSet.{u}) : (pair B C).IsEquivalence :=
  (Truncated.HomotopyCategory.BinaryProduct.equivalence
    ((truncation 2).obj B) ((truncation 2).obj C)).isEquivalence_functor

variable (f : B ⟶ A) (g : C ⟶ A)

local notation "H" => ArrowHomotopyComparison.comparison A

/-- The simplicial set of triples (b,c,e) with e from f(b) to g(c). -/
abbrev comma := pullback (f ⊗ₘ g) (arrowEndpoints A)

local notation "P" => comma f g
local notation "π" => pullback.fst (f ⊗ₘ g) (arrowEndpoints A)
local notation "ev" => pullback.snd (f ⊗ₘ g) (arrowEndpoints A)
local notation "sq" => IsPullback.of_hasPullback (f ⊗ₘ g) (arrowEndpoints A)

local notation "base" => mapHomotopyCategory π
local notation "path" => mapHomotopyCategory ev
local notation "L" => mapHomotopyCategory (fst B C)
local notation "R" => mapHomotopyCategory (snd B C)
local notation "F" => mapHomotopyCategory f
local notation "G" => mapHomotopyCategory g

private theorem natural {W X Y Z : SSet.{u}} {a : W ⟶ X} {b : X ⟶ Z}
    {c : W ⟶ Y} {d : Y ⟶ Z} (h : a ≫ b = c ≫ d)
    {x y : W.HomotopyCategory} (m : x ⟶ y)
    (e : (mapHomotopyCategory b).obj ((mapHomotopyCategory a).obj x) =
      (mapHomotopyCategory d).obj ((mapHomotopyCategory c).obj x))
    (e' : (mapHomotopyCategory b).obj ((mapHomotopyCategory a).obj y) =
      (mapHomotopyCategory d).obj ((mapHomotopyCategory c).obj y)) :
    (mapHomotopyCategory b).map ((mapHomotopyCategory a).map m) =
      eqToHom e ≫ (mapHomotopyCategory d).map ((mapHomotopyCategory c).map m) ≫
        eqToHom e'.symm := by
  have w := (hoFunctor.map_comp a b).symm.trans
    ((congrArg hoFunctor.map h).trans (hoFunctor.map_comp c d))
  exact Functor.congr_hom (congrArg Cat.Hom.toFunctor w) m

/-- Identify the source of the evaluated edge by the first pullback equation. -/
theorem src (x : (P).HomotopyCategory) :
    (F).obj ((L).obj ((base).obj x)) = ((H).obj ((path).obj x)).left :=
  congrArg (fun v : A _⦋0⦌ × A _⦋0⦌ ↦ HomotopyCategory.mk (X := A) v.1)
    (pullback_vertex_eq sq (HomotopyCategory.objEquiv x))

/-- Identify the target of the evaluated edge by the second pullback equation. -/
theorem tgt (x : (P).HomotopyCategory) :
    (G).obj ((R).obj ((base).obj x)) = ((H).obj ((path).obj x)).right :=
  congrArg (fun v : A _⦋0⦌ × A _⦋0⦌ ↦ HomotopyCategory.mk (X := A) v.2)
    (pullback_vertex_eq sq (HomotopyCategory.objEquiv x))

private theorem left_square {x y : (P).HomotopyCategory} (m : x ⟶ y) :
    (F).map ((L).map ((base).map m)) =
      eqToHom (src f g x) ≫ ((H).map ((path).map m)).left ≫ eqToHom (src f g y).symm := by
  have h : π ≫ fst B C ≫ f = ev ≫ arrowEndpoint A 0 := by
    simpa [arrowEndpoints] using congrArg (· ≫ fst A A) (sq).w
  have w := (congrArg (hoFunctor.map π ≫ ·) (hoFunctor.map_comp (fst B C) f).symm).trans
    ((hoFunctor.map_comp _ _).symm.trans ((congrArg hoFunctor.map h).trans
      (hoFunctor.map_comp _ _)))
  exact Functor.congr_hom (congrArg Cat.Hom.toFunctor w) m

private theorem right_square {x y : (P).HomotopyCategory} (m : x ⟶ y) :
    (G).map ((R).map ((base).map m)) =
      eqToHom (tgt f g x) ≫ ((H).map ((path).map m)).right ≫ eqToHom (tgt f g y).symm := by
  have h : π ≫ snd B C ≫ g = ev ≫ arrowEndpoint A 1 := by
    simpa [arrowEndpoints] using congrArg (· ≫ snd A A) (sq).w
  have w := (congrArg (hoFunctor.map π ≫ ·) (hoFunctor.map_comp (snd B C) g).symm).trans
    ((hoFunctor.map_comp _ _).symm.trans ((congrArg hoFunctor.map h).trans
      (hoFunctor.map_comp _ _)))
  exact Functor.congr_hom (congrArg Cat.Hom.toFunctor w) m

/-- The comparison sends an edge to its homotopy class with both vertices
identified along the pullback square. -/
def comparison : (P).HomotopyCategory ⥤ Comma F G where
  obj x := ⟨(L).obj ((base).obj x), (R).obj ((base).obj x),
    eqToHom (src f g x) ≫ ((H).obj ((path).obj x)).hom ≫ eqToHom (tgt f g x).symm⟩
  map {x y} m :=
    { left := (L).map ((base).map m)
      right := (R).map ((base).map m)
      w := by
        dsimp only
        rw [left_square, right_square]
        have h := ((H).map ((path).map m)).w
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp,
          reassoc_of% h] }
  map_id x := by apply Comma.hom_ext <;> simp
  map_comp {x y z} m n := by apply Comma.hom_ext <;> simp

theorem comparison_fst : comparison f g ⋙ Comma.fst _ _ = base ⋙ L := rfl

theorem comparison_snd : comparison f g ⋙ Comma.snd _ _ = base ⋙ R := rfl

theorem comparison_hom (x : (P).HomotopyCategory) :
    Arrow.mk ((comparison f g).obj x).hom = (H).obj ((path).obj x) := by
  change Arrow.mk (eqToHom (src f g x) ≫ _ ≫ eqToHom (tgt f g x).symm) = _
  rw [Arrow.arrow_mk_eqToHom_comp, Arrow.arrow_mk_comp_eqToHom]
  rfl

private theorem obj_ext {x y : Comma F G} (l : x.left = y.left) (r : x.right = y.right)
    (h : Arrow.mk x.hom = Arrow.mk y.hom) : x = y := by
  cases x
  cases y
  dsimp only at l r h
  subst_vars
  rw [Arrow.mk_inj] at h
  subst_vars
  rfl

theorem comparison_surjective [A.Quasicategory] :
    Function.Surjective (comparison f g).obj := by
  intro y
  obtain ⟨e, he⟩ := ArrowHomotopyComparison.comparison_obj_surjective A (Arrow.mk y.hom)
  let b := HomotopyCategory.objEquiv y.left
  let c := HomotopyCategory.objEquiv y.right
  let v := HomotopyCategory.objEquiv e
  have h : (f ⊗ₘ g).app (op ⦋0⦌) (b, c) = (arrowEndpoints A).app (op ⦋0⦌) v :=
    Prod.ext (congrArg HomotopyCategory.objEquiv (congrArg Arrow.left he).symm)
      (congrArg HomotopyCategory.objEquiv (congrArg Arrow.right he).symm)
  obtain ⟨z, hz, ht⟩ := Types.exists_of_isPullback ((sq).app (op ⦋0⦌)) (b, c) v h
  refine ⟨HomotopyCategory.mk z, obj_ext f g ?_ ?_ ?_⟩
  · exact congrArg (fun w : B _⦋0⦌ × C _⦋0⦌ ↦ HomotopyCategory.mk (X := B) w.1) hz
  · exact congrArg (fun w : B _⦋0⦌ × C _⦋0⦌ ↦ HomotopyCategory.mk (X := C) w.2) hz
  · exact (comparison_hom f g _).trans
      ((congrArg (H).obj (congrArg HomotopyCategory.mk ht)).trans he)

private theorem base_lift {x y : (P).HomotopyCategory}
    (m : (comparison f g).obj x ⟶ (comparison f g).obj y) :
    ∃ a : (base).obj x ⟶ (base).obj y, (L).map a = m.left ∧ (R).map a = m.right := by
  let := pair_equiv B C
  obtain ⟨a, ha⟩ := (pair B C).map_surjective
    (X := (base).obj x) (Y := (base).obj y) (CategoryTheory.Prod.mkHom m.left m.right)
  exact ⟨a, congrArg (·.1) ha, congrArg (·.2) ha⟩

private theorem untransport {D : Type*} [Category D] {a b c d a' b' c' d' : D}
    (s : a = a') (t : b = b') (s' : c = c') (t' : d = d')
    (l : a ⟶ c) (r : b ⟶ d) (u : a' ⟶ b') (v : c' ⟶ d')
    (h : l ≫ (eqToHom s' ≫ v ≫ eqToHom t'.symm) = (eqToHom s ≫ u ≫ eqToHom t.symm) ≫ r) :
    (eqToHom s.symm ≫ l ≫ eqToHom s') ≫ v = u ≫ eqToHom t.symm ≫ r ≫ eqToHom t' := by
  subst_vars
  simpa using h

private theorem cancel_cast {D : Type*} [Category D] {x y z : D} (h : x = y) (m : x ⟶ z) :
    m = eqToHom h ≫ eqToHom h.symm ≫ m := by subst_vars; simp

private theorem path_lift [A.Quasicategory] {x y : (P).HomotopyCategory}
    (m : (comparison f g).obj x ⟶ (comparison f g).obj y) :
    ∃ e : (path).obj x ⟶ (path).obj y,
      (F).map m.left ≫ eqToHom (src f g y) =
        eqToHom (src f g x) ≫ (mapHomotopyCategory (arrowEndpoint A 0)).map e ∧
      (G).map m.right ≫ eqToHom (tgt f g y) =
        eqToHom (tgt f g x) ≫ (mapHomotopyCategory (arrowEndpoint A 1)).map e := by
  let l := eqToHom (src f g x).symm ≫ (F).map m.left ≫ eqToHom (src f g y)
  let r := eqToHom (tgt f g x).symm ≫ (G).map m.right ≫ eqToHom (tgt f g y)
  have w : l ≫ ((H).obj ((path).obj y)).hom = ((H).obj ((path).obj x)).hom ≫ r := by
    exact untransport (src f g x) (tgt f g x) (src f g y) (tgt f g y)
      ((F).map m.left) ((G).map m.right) _ _ m.w
  let := ArrowHomotopyComparison.comparison_full A
  obtain ⟨e, he⟩ := (H).map_surjective (X := (path).obj x) (Y := (path).obj y)
    (Arrow.homMk l r w)
  have hl : (mapHomotopyCategory (arrowEndpoint A 0)).map e = l :=
    congrArg (·.left) he
  have hr : (mapHomotopyCategory (arrowEndpoint A 1)).map e = r :=
    congrArg (·.right) he
  exact ⟨e, by rw [hl]; exact cancel_cast _ _, by rw [hr]; exact cancel_cast _ _⟩

private theorem evaluate {W X Y : SSet.{u}} {a : W ⟶ X} {b : X ⟶ Y} {c : W ⟶ Y}
    (h : a ≫ b = c) {x y : W.HomotopyCategory} (m : x ⟶ y)
    (e : (mapHomotopyCategory b).obj ((mapHomotopyCategory a).obj x) =
      (mapHomotopyCategory c).obj x)
    (e' : (mapHomotopyCategory b).obj ((mapHomotopyCategory a).obj y) =
      (mapHomotopyCategory c).obj y) :
    (mapHomotopyCategory b).map ((mapHomotopyCategory a).map m) =
      eqToHom e ≫ (mapHomotopyCategory c).map m ≫ eqToHom e'.symm :=
  Functor.congr_hom (congrArg Cat.Hom.toFunctor
    ((hoFunctor.map_comp a b).symm.trans (congrArg hoFunctor.map h))) m

private theorem base_fst {x y : (B ⊗ C).HomotopyCategory} (m : x ⟶ y) :
    (mapHomotopyCategory (fst A A)).map ((mapHomotopyCategory (f ⊗ₘ g)).map m) =
      (F).map ((L).map m) := by
  have h : (f ⊗ₘ g) ≫ fst A A = fst B C ≫ f := by simp
  exact (natural h m rfl rfl).trans ((Category.id_comp _).trans (Category.comp_id _))

private theorem path_fst {x y : ((ihom (Δ[1] : SSet.{u})).obj A).HomotopyCategory} (m : x ⟶ y) :
    (mapHomotopyCategory (fst A A)).map ((mapHomotopyCategory (arrowEndpoints A)).map m) =
      (mapHomotopyCategory (arrowEndpoint A 0)).map m := by
  have h : arrowEndpoints A ≫ fst A A = arrowEndpoint A 0 := by simp [arrowEndpoints]
  exact (evaluate h m rfl rfl).trans ((Category.id_comp _).trans (Category.comp_id _))

private theorem base_snd {x y : (B ⊗ C).HomotopyCategory} (m : x ⟶ y) :
    (mapHomotopyCategory (snd A A)).map ((mapHomotopyCategory (f ⊗ₘ g)).map m) =
      (G).map ((R).map m) := by
  have h : (f ⊗ₘ g) ≫ snd A A = snd B C ≫ g := by simp
  exact (natural h m rfl rfl).trans ((Category.id_comp _).trans (Category.comp_id _))

private theorem path_snd {x y : ((ihom (Δ[1] : SSet.{u})).obj A).HomotopyCategory} (m : x ⟶ y) :
    (mapHomotopyCategory (snd A A)).map ((mapHomotopyCategory (arrowEndpoints A)).map m) =
      (mapHomotopyCategory (arrowEndpoint A 1)).map m := by
  have h : arrowEndpoints A ≫ snd A A = arrowEndpoint A 1 := by simp [arrowEndpoints]
  exact (evaluate h m rfl rfl).trans ((Category.id_comp _).trans (Category.comp_id _))

private theorem vertex (x : (P).HomotopyCategory) :
    (mapHomotopyCategory (f ⊗ₘ g)).obj ((base).obj x) =
      (mapHomotopyCategory (arrowEndpoints A)).obj ((path).obj x) :=
  congrArg (HomotopyCategory.mk (X := A ⊗ A)) (pullback_vertex_eq sq (HomotopyCategory.objEquiv x))

private theorem joint {x y : (A ⊗ A).HomotopyCategory} (a b : x ⟶ y)
    (hl : (mapHomotopyCategory (fst A A)).map a = (mapHomotopyCategory (fst A A)).map b)
    (hr : (mapHomotopyCategory (snd A A)).map a = (mapHomotopyCategory (snd A A)).map b) :
    a = b := by
  let := pair_equiv A A
  exact (pair A A).map_injective (CategoryTheory.Prod.hom_ext hl hr)

private theorem compatible {x y : (P).HomotopyCategory}
    (a : (base).obj x ⟶ (base).obj y) (e : (path).obj x ⟶ (path).obj y)
    (hl : (F).map ((L).map a) ≫ eqToHom (src f g y) =
      eqToHom (src f g x) ≫ (mapHomotopyCategory (arrowEndpoint A 0)).map e)
    (hr : (G).map ((R).map a) ≫ eqToHom (tgt f g y) =
      eqToHom (tgt f g x) ≫ (mapHomotopyCategory (arrowEndpoint A 1)).map e) :
    (mapHomotopyCategory (f ⊗ₘ g)).map a ≫
        eqToHom (vertex f g y) =
      eqToHom (vertex f g x) ≫
        (mapHomotopyCategory (arrowEndpoints A)).map e := by
  apply joint
  · rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map, base_fst, path_fst]
    exact hl
  · rw [Functor.map_comp, Functor.map_comp, eqToHom_map, eqToHom_map, base_snd, path_snd]
    exact hr

-- The two-factor version of the componentwise horn proof in quasicategory_tensorSquare.
private theorem product_qcat (X Y : SSet.{u}) [X.Quasicategory] [Y.Quasicategory] :
    (X ⊗ Y).Quasicategory := by
  refine ⟨fun _ _ k h₀ hₙ ↦ ?_⟩
  obtain ⟨a, ha⟩ := Quasicategory.hornFilling h₀ hₙ (k ≫ fst X Y)
  obtain ⟨b, hb⟩ := Quasicategory.hornFilling h₀ hₙ (k ≫ snd X Y)
  refine ⟨CartesianMonoidalCategory.lift a b, ?_⟩
  apply CartesianMonoidalCategory.hom_ext
  · simpa only [Category.assoc, CartesianMonoidalCategory.lift_fst] using ha
  · simpa only [Category.assoc, CartesianMonoidalCategory.lift_snd] using hb

variable [A.Quasicategory] [B.Quasicategory] [C.Quasicategory]

theorem comparison_full : (comparison f g).Full where
  map_surjective {x y} m := by
    let := product_qcat A A
    let := product_qcat B C
    let : InnerFibration (arrowEndpoints A) :=
      ((quasicategoryIsofibrations_iff _).mp (quasicategoryIsofibrations_arrowEndpoints A)).1
    let : ((ihom (Δ[1] : SSet.{u})).obj A).Quasicategory :=
      quasicategory_of_innerFibration (arrowEndpoints A)
    obtain ⟨a, ha, hb⟩ := base_lift f g m
    obtain ⟨e, hl, hr⟩ := path_lift f g m
    obtain ⟨t, ht, _⟩ := exists_hom_of_isPullback_of_innerFibration sq
      (x := HomotopyCategory.objEquiv x) (y := HomotopyCategory.objEquiv y) a e
      (compatible f g (x := x) (y := y) a e (by rw [ha]; exact hl) (by rw [hb]; exact hr))
    exact ⟨t, Comma.hom_ext _ _ ((congrArg (L).map ht).trans ha)
      ((congrArg (R).map ht).trans hb)⟩

private theorem iso_middle {D : Type*} [Category D] {x y z w : D}
    {a : x ⟶ y} (l : x = z) (r : y = w) {b : z ⟶ w}
    (h : a = eqToHom l ≫ b ≫ eqToHom r.symm) [IsIso a] : IsIso b := by
  subst z w
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h
  rw [← h]
  infer_instance

theorem comparison_reflectsIsomorphisms : (comparison f g).ReflectsIsomorphisms where
  reflects {x y} m hm := by
    let := product_qcat A A
    let := product_qcat B C
    have hl : IsIso ((L).map ((base).map m)) := (Comma.fst F G).map_isIso ((comparison f g).map m)
    have hr : IsIso ((R).map ((base).map m)) := (Comma.snd F G).map_isIso ((comparison f g).map m)
    apply (isIso_iff_of_isPullback_of_quasicategoryIsofibrations sq
      (quasicategoryIsofibrations_arrowEndpoints A) m).mpr
    constructor
    · let := pair_equiv B C
      have : IsIso ((pair B C).map ((base).map m)) :=
        (isIso_prod_iff B.HomotopyCategory C.HomotopyCategory).mpr ⟨hl, hr⟩
      exact isIso_of_reflects_iso _ (pair B C)
    · let := ArrowHomotopyComparison.comparison_reflectsIsomorphisms A
      have : IsIso ((H).map ((path).map m)).left :=
        iso_middle (src f g x) (src f g y) (left_square f g m)
      have : IsIso ((H).map ((path).map m)).right :=
        iso_middle (tgt f g x) (tgt f g y) (right_square f g m)
      have := Arrow.isIso_of_isIso_left_of_isIso_right ((H).map ((path).map m))
      exact isIso_of_reflects_iso _ H

/-- The comparison has the homotopy category of a quasicategory as its source. -/
theorem comma_quasicategory : (P).Quasicategory := by
  let := product_qcat B C
  have hp := quasicategoryIsofibrations.of_isPullback (sq).flip
    (quasicategoryIsofibrations_arrowEndpoints A)
  let : InnerFibration π := ((quasicategoryIsofibrations_iff _).mp hp).1
  exact quasicategory_of_innerFibration π

/-- Elements 3.1.7. The canonical comparison is surjective on objects,
full and conservative for every cospan of quasicategories. -/
theorem comparison_isSmothering : IsSmothering (comparison f g) :=
  ⟨comparison_surjective f g, comparison_full f g, comparison_reflectsIsomorphisms f g⟩

end

end LeanFormalizations.Quasicategories.CommaHomotopyComparison
