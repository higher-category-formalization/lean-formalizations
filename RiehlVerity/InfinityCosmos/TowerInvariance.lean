module

public import RiehlVerity.InfinityCosmos.TowerWeakUniversalProperty
import RiehlVerity.InfinityCosmos.HomotopyTwoCategoryIsofibration
import RiehlVerity.InfinityCosmos.RepresentableEquivalenceOfInverse
import all RiehlVerity.InfinityCosmos.CommaWeakUniversalProperty

/-!
# Invariance of limits of towers of isofibrations

[Riehl–Verity, *Elements*, Exercise 3.3.iii, p. 76](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=90).
Choose preimages from the bottom up. At each step lift a correction through the
source isofibration so that the maps agree strictly and their comparison isomorphisms
agree after transport. Exercise 3.3.ii then assembles both inverse constraints.

Mathlib [maps of limits](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/IsLimit.lean#L84-L92)
by Reid Barton, Mario Carneiro, Kim Morrison and Floris van Doorn (copyright 2018 Kim Morrison),
[arrows](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Comma/Arrow.lean#L134-L143)
by Markus Himmel (copyright 2020),
[whiskering](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Basic.lean#L225-L244)
and [postcomposition](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Basic.lean#L476-L480)
by Yuma Mizuno (copyright 2021),
[object preimages](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/EssentialImage.lean#L122-L131)
by Bhavik Mehta (copyright 2020),
[preimages of isomorphisms](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Functor/FullyFaithful.lean#L85-L124)
by Kim Morrison (copyright 2018), and [transport](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/EqToHom.lean#L205-L215)
by Reid Barton and Kim Morrison (copyright 2018 Reid Barton). Apache-2.0, see `LICENSES/Mathlib-Apache-2.0.txt`.
-/

public section

open CategoryTheory Limits SimplicialCategory Opposite
open scoped Bicategory

universe v u

namespace LeanFormalizations.InfinityCosmos.TowerInvariance

open HomotopyTwoCategory TowerWeakUniversalProperty

private theorem cancel {D : Type*} [Category D] {a b c d e f : D}
    (i : a ≅ b) (k : d ≅ e) (m : a ⟶ c) (l : e ⟶ f)
    (h : Arrow.mk i.hom = Arrow.mk k.hom)
    (w : Arrow.mk m = Arrow.mk (k.hom ≫ l)) :
    Arrow.mk (i.inv ≫ m) = Arrow.mk l := by
  obtain ⟨rfl, rfl, h⟩ := (Arrow.mk_eq_mk_iff _ _).mp h
  obtain ⟨_, rfl, w⟩ := (Arrow.mk_eq_mk_iff _ _).mp w
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at h w
  rw [w, ← h, Iso.inv_hom_id_assoc]

-- Faithfulness suffices once the cone equations identify both endpoints.
private theorem reflectArrow {D E : Type*} [Category D] [Category E]
    (G : D ⥤ E) [G.Faithful] {x y x' y' : D} (u : x ⟶ y) (v : x' ⟶ y')
    (hx : x = x') (hy : y = y')
    (w : Arrow.mk (G.map u) = Arrow.mk (G.map v)) : Arrow.mk u = Arrow.mk v := by
  subst x' y'
  rw [G.map_injective ((Arrow.mk_inj _ _).mp w)]

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
  (K : InfinityCosmos C) {X : C}

private theorem square {A B A' B' : C} {x y : of X ⟶ of A'}
    {p : A' ⟶ A} {q : B' ⟶ B} {f : A ⟶ B} {g : A' ⟶ B'}
    (w : p ≫ f = g ≫ q) (τ : x ⟶ y) :
    Arrow.mk (τ ▷ ofHom p ▷ ofHom f) = Arrow.mk (τ ▷ ofHom g ▷ ofHom q) := by
  rw [← arrow_whiskerRight_comp, ← arrow_whiskerRight_comp, w]

include K in
private theorem step {A B A' B' : C} {p : A' ⟶ A} {q : B' ⟶ B}
    {f : A ⟶ B} {g : A' ⟶ B'} (w : p ≫ f = g ≫ q) (hp : K.isofibrations p)
    (hf : IsRepresentableEquivalence f) (hg : IsRepresentableEquivalence g)
    {a : of X ⟶ of A} {b : of X ⟶ of B} (b' : of X ⟶ of B')
    (hb : b' ≫ ofHom q = b) (e : a ≫ ofHom f ≅ b) :
    ∃ (a' : of X ⟶ of A') (e' : a' ≫ ofHom g ≅ b'),
      a' ≫ ofHom p = a ∧ Arrow.mk (e'.hom ▷ ofHom q) = Arrow.mk e.hom := by
  let H := Bicategory.postcomp (of X) (ofHom f)
  let G := Bicategory.postcomp (of X) (ofHom g)
  let : H.IsEquivalence := isEquivalence_postcomp K hf X
  let : G.IsEquivalence := isEquivalence_postcomp K hg X
  let z := G.objPreimage b'
  let γ : z ≫ ofHom g ≅ b' := G.objObjPreimageIso b'
  have hw : (z ≫ ofHom p) ≫ ofHom f = (z ≫ ofHom g) ≫ ofHom q := by
    change ((show X ⟶ A' from z) ≫ p) ≫ f = ((show X ⟶ A' from z) ≫ g) ≫ q
    rw [Category.assoc, w, Category.assoc]
  let t : H.obj (z ≫ ofHom p) ≅ H.obj a :=
    eqToIso hw ≪≫ Bicategory.whiskerRightIso γ (ofHom q) ≪≫ eqToIso hb ≪≫ e.symm
  -- Lift the correction of the projected preimage, keeping the previous stage fixed.
  let δ : z ≫ ofHom p ≅ a := H.preimageIso t
  obtain ⟨a', ha, β, hβ⟩ := exists_liftIso_of_isofibration K hp δ
  -- The prescribed image of β ensures compatibility of the corrected comparison.
  let i := Bicategory.whiskerRightIso β (ofHom g)
  refine ⟨a', i.symm ≪≫ γ, ha, ?_⟩
  change Arrow.mk ((i.inv ≫ γ.hom) ▷ ofHom q) = _
  rw [Bicategory.comp_whiskerRight]
  refine cancel (Bicategory.whiskerRightIso i (ofHom q)) (H.mapIso δ)
    (γ.hom ▷ ofHom q) e.hom ?_ ?_
  · refine (square w β.hom).symm.trans ?_
    have h : Arrow.mk (β.hom ▷ ofHom p) = Arrow.mk δ.hom := by
      rw [← hβ]
      exact (Arrow.mk_eq_mk_iff _ _).mpr ⟨rfl, ha, by simp⟩
    exact congrArg H.mapArrow.obj h
  · change Arrow.mk _ = Arrow.mk (H.map (H.preimage t.hom) ≫ e.hom)
    rw [Functor.map_preimage]
    symm
    refine (Arrow.mk_eq_mk_iff _ _).mpr ⟨hw, hb.symm, ?_⟩
    change (eqToHom hw ≫ (γ.hom ▷ ofHom q) ≫ eqToHom hb ≫ e.inv) ≫ e.hom = _
    rw [Category.assoc (eqToHom hw), Category.assoc (γ.hom ▷ ofHom q),
      Category.assoc (eqToHom hb), Iso.inv_hom_id, Category.comp_id]
    rfl

variable {F G : ℕᵒᵖ ⥤ C} (α : F ⟶ G)
    (hF : ∀ n, K.isofibrations (F.map (homOfLE (Nat.le_succ n)).op))
    (hG : ∀ n, K.isofibrations (G.map (homOfLE (Nat.le_succ n)).op))
    (ha : ∀ n : ℕ, IsRepresentableEquivalence (α.app (op n)))
    {c : Cone F} {d : Cone G} (hc : IsLimit c) (hd : IsLimit d)

local notation "p" n:max => F.map (Quiver.Hom.op (homOfLE (Nat.le_succ n)))
local notation "q" n:max => G.map (Quiver.Hom.op (homOfLE (Nat.le_succ n)))
local notation "r" n:max => c.π.app (op n)
local notation "s" n:max => d.π.app (op n)
local notation "f" n:max => α.app (op n)

include K hF ha in
private theorem inverseFamily :
    ∃ (a : ∀ n : ℕ, of d.pt ⟶ of (F.obj (op n)))
      (e : ∀ n : ℕ, a n ≫ ofHom (f n) ≅ ofHom (s n)),
      (∀ n, a (n + 1) ≫ ofHom (p n) = a n) ∧
      ∀ n, Arrow.mk ((e (n + 1)).hom ▷ ofHom (q n)) = Arrow.mk (e n).hom := by
  let D (n : ℕ) := Σ a : of d.pt ⟶ of (F.obj (op n)), a ≫ ofHom (f n) ≅ ofHom (s n)
  let H := Bicategory.postcomp (of d.pt) (ofHom (f 0))
  let : H.IsEquivalence := isEquivalence_postcomp K (ha 0) d.pt
  let start : D 0 := ⟨H.objPreimage (ofHom (s 0)), H.objObjPreimageIso (ofHom (s 0))⟩
  have nextStage (n : ℕ) (z : D n) : ∃ y : D (n + 1),
      y.1 ≫ ofHom (p n) = z.1 ∧ Arrow.mk (y.2.hom ▷ ofHom (q n)) = Arrow.mk z.2.hom := by
    obtain ⟨a, e, w⟩ := step K (α.naturality (homOfLE (Nat.le_succ n)).op)
      (hF n) (ha n) (ha (n + 1)) (ofHom (s (n + 1))) (d.w _) z.2
    exact ⟨⟨a, e⟩, w⟩
  let z : ∀ n, D n := Nat.rec start (fun n a ↦ (nextStage n a).choose)
  exact ⟨fun n ↦ (z n).1, fun n ↦ (z n).2, fun n ↦ (nextStage n (z n)).choose_spec.1,
    fun n ↦ (nextStage n (z n)).choose_spec.2⟩

include K hF hc in
private theorem assemble {x y : of X ⟶ of c.pt}
    {a b : ∀ n : ℕ, of X ⟶ of (F.obj (op n))}
    (e : ∀ n, a n ≅ b n)
    (u : ∀ n : ℕ, x ≫ ofHom (r n) = a n)
    (v : ∀ n : ℕ, y ≫ ofHom (r n) = b n)
    (w : ∀ n, Arrow.mk ((e (n + 1)).hom ▷ ofHom (p n)) = Arrow.mk (e n).hom) :
    Nonempty (x ≅ y) := by
  let t (n : ℕ) := eqToIso (u n) ≪≫ e n ≪≫ (eqToIso (v n)).symm
  have ht (n : ℕ) : Arrow.mk (t n).hom = Arrow.mk (e n).hom :=
    arrow_mk_transport _ (u n) (v n)
  have wt (n : ℕ) : Arrow.mk ((t (n + 1)).hom ▷ ofHom (p n)) = Arrow.mk (t n).hom :=
    (congrArg (Bicategory.postcomp (of X) (ofHom (p n))).mapArrow.obj
      (ht (n + 1))).trans ((w n).trans (ht n).symm)
  obtain ⟨τ, hτ⟩ := twoCellInduction K hF hc (fun n ↦ (t n).hom) wt
  let : IsIso τ := twoCellConservativity K hF hc τ (fun n ↦ by rw [hτ n]; infer_instance)
  exact ⟨asIso τ⟩

include K hF hG ha hc in
private theorem sectionIso :
    ∃ h : of d.pt ⟶ of c.pt, Nonempty (h ≫ ofHom (hd.map c α) ≅ 𝟙 (of d.pt)) := by
  obtain ⟨a, e, hw, he⟩ := inverseFamily K α hF ha (d := d)
  obtain ⟨h, wh, _⟩ := oneCellInduction hc a hw
  refine ⟨h, assemble K hG hd (a := fun n ↦ a n ≫ ofHom (f n))
    (b := fun n ↦ ofHom (s n)) e ?_ ?_ he⟩
  · intro n
    have eq := congrArg (fun l ↦ l ≫ ofHom (f n)) (wh n)
    refine Eq.trans ?_ eq
    change ((show d.pt ⟶ c.pt from h) ≫ hd.map c α) ≫ s n =
      ((show d.pt ⟶ c.pt from h) ≫ r n) ≫ f n
    rw [Category.assoc, IsLimit.map_π, Category.assoc]
  · intro n
    exact Category.id_comp (s n)

include K hF ha hc in
private theorem reflectIso {x y : of X ⟶ of c.pt}
    (e : x ≫ ofHom (hd.map c α) ≅ y ≫ ofHom (hd.map c α)) : Nonempty (x ≅ y) := by
  let H (n : ℕ) := Bicategory.postcomp (of X) (ofHom (f n))
  let (n : ℕ) : (H n).IsEquivalence := isEquivalence_postcomp K (ha n) X
  have boundary (z : of X ⟶ of c.pt) (n : ℕ) :
      (z ≫ ofHom (r n)) ≫ ofHom (f n) = (z ≫ ofHom (hd.map c α)) ≫ ofHom (s n) := by
    change ((show X ⟶ c.pt from z) ≫ r n) ≫ f n =
      ((show X ⟶ c.pt from z) ≫ hd.map c α) ≫ s n
    rw [Category.assoc, Category.assoc, IsLimit.map_π]
  let t (n : ℕ) : (H n).obj (x ≫ ofHom (r n)) ≅ (H n).obj (y ≫ ofHom (r n)) :=
    eqToIso (boundary x n) ≪≫ Bicategory.whiskerRightIso e (ofHom (s n)) ≪≫
      (eqToIso (boundary y n)).symm
  -- Pull the projections back through the pointwise fully faithful functors.
  let b (n : ℕ) := (H n).preimageIso (t n)
  have hb (n : ℕ) : Arrow.mk ((b n).hom ▷ ofHom (f n)) =
      Arrow.mk (e.hom ▷ ofHom (s n)) := by
    change Arrow.mk ((H n).map ((H n).preimage (t n).hom)) = _
    rw [Functor.map_preimage]
    exact arrow_mk_transport _ (boundary x n) (boundary y n)
  refine assemble K hF hc (a := fun n ↦ x ≫ ofHom (r n))
    (b := fun n ↦ y ≫ ofHom (r n)) b (fun _ ↦ rfl) (fun _ ↦ rfl) ?_
  intro n
  have leg (z : of X ⟶ of c.pt) : (z ≫ ofHom (r (n + 1))) ≫ ofHom (p n) = z ≫ ofHom (r n) := by
    change ((show X ⟶ c.pt from z) ≫ r (n + 1)) ≫ p n = (show X ⟶ c.pt from z) ≫ r n
    rw [Category.assoc, c.w]
  apply reflectArrow (H n) _ _ (leg x) (leg y)
  refine (square (α.naturality (homOfLE (Nat.le_succ n)).op) (b (n + 1)).hom).trans ?_
  refine (congrArg (Bicategory.postcomp (of X) (ofHom (q n))).mapArrow.obj
    (hb (n + 1))).trans ?_
  refine Eq.trans ?_ (hb n).symm
  change Arrow.mk (e.hom ▷ ofHom (s (n + 1)) ▷ ofHom (q n)) = _
  rw [← arrow_whiskerRight_comp, d.w]

include K hF hG ha hc in
/-- A pointwise equivalence between towers of isofibrations induces an equivalence
of their limits, for arbitrary choices of limiting cones (Elements, Exercise 3.3.iii). -/
theorem isRepresentableEquivalence_map : IsRepresentableEquivalence (hd.map c α) := by
  obtain ⟨h, ⟨ε⟩⟩ := sectionIso K α hF hG ha hc hd
  let m := ofHom (hd.map c α)
  let γ : 𝟙 (of c.pt) ≫ m ≅ (m ≫ h) ≫ m :=
    (λ_ m) ≪≫ (ρ_ m).symm ≪≫ Bicategory.whiskerLeftIso m ε.symm ≪≫ (α_ m h m).symm
  obtain ⟨η⟩ := reflectIso K α hF ha hc hd γ
  exact isRepresentableEquivalence_of_inverse K (g := h) η ε

end LeanFormalizations.InfinityCosmos.TowerInvariance
