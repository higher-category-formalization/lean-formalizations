module

public import LeanFormalizations.Quasicategories.HomotopyPullbackComparison
public import LeanFormalizations.InfinityCosmos.QuasicategoryTowers
public import Mathlib.CategoryTheory.Category.ULift
public import Mathlib.CategoryTheory.LiftingProperties.Limits
public import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso

/-!
# Calculus of smothering functors

[Riehl–Verity, *Elements of ∞-Category Theory*, Exercise 3.1.ii and
footnote 2, p.68](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=82).

The three conditions are right lifting properties in Cat. Test against
the inclusion of the empty category into a point, the endpoints into the
walking arrow, and the walking arrow into the walking isomorphism.
The last test detects invertibility of a *given* arrow. The source
inclusion into the walking isomorphism asks to lift an isomorphism
with prescribed source.

Mathlib [walking isomorphism](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/CoherentIso.lean#L38-L133)
by Johns Hopkins Category Theory Seminar and Arnoud van der Leer
(copyright 2026 Johns Hopkins Category Theory Seminar),
[composable arrows](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/ComposableArrows/Basic.lean#L158-L169)
by Joël Riou (copyright 2023),
[universe changes](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Category/ULift.lean#L95-L135)
by Adam Topaz (copyright 2021),
[lifting properties](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/LiftingProperties/Limits.lean#L38-L72)
by Jack McKoen (copyright 2024),
[transfinite lifting](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/SmallObject/TransfiniteCompositionLifting.lean#L244-L250)
by Joël Riou (copyright 2024), [arrow categories](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Comma/Arrow.lean#L351-L362)
by Markus Himmel (copyright 2020).
Apache-2.0, see `LICENSES/Mathlib-Apache-2.0.txt`.
-/

public section

open CategoryTheory Limits Opposite

universe v u w v₁ u₁ v₂ u₂

namespace LeanFormalizations.Quasicategories.IsSmothering

noncomputable section

section Tests

attribute [local instance] uliftCategory

variable {A B : Type} [SmallCategory A] [SmallCategory B]

private abbrev up (A : Type) [SmallCategory A] :
    A ⥤ ULiftHom.{v} (ULift.{u} A) := ULift.upFunctor ⋙ ULiftHom.up

private abbrev down (A : Type) [SmallCategory A] :
    ULiftHom.{v} (ULift.{u} A) ⥤ A := ULiftHom.down ⋙ ULift.downFunctor

private abbrev test (i : A ⥤ B) :
    Cat.of (ULiftHom.{v} (ULift.{u} A)) ⟶ Cat.of (ULiftHom.{v} (ULift.{u} B)) :=
  (down A ⋙ i ⋙ up B).toCatHom

private theorem test_iff (i : A ⥤ B) {C D : Cat.{v,u}} (p : C ⟶ D) :
    HasLiftingProperty (test i) p ↔
    ∀ (f : A ⥤ C) (g : B ⥤ D), f ⋙ p.toFunctor = i ⋙ g →
      ∃ l : B ⥤ C, i ⋙ l = f ∧ l ⋙ p.toFunctor = g := by
  constructor
  · intro h f g w
    let sq : CommSq (down A ⋙ f).toCatHom (test i) p (down B ⋙ g).toCatHom :=
      ⟨congrArg (fun k ↦ (down A ⋙ k).toCatHom) w⟩
    exact ⟨up B ⋙ sq.lift.toFunctor,
      congrArg (fun k ↦ up A ⋙ k) (congrArg Cat.Hom.toFunctor sq.fac_left),
      congrArg (fun k ↦ up B ⋙ k) (congrArg Cat.Hom.toFunctor sq.fac_right)⟩
  · intro h
    constructor
    intro f g sq
    obtain ⟨l, hl, hr⟩ := h (up A ⋙ f.toFunctor) (up B ⋙ g.toFunctor)
      (congrArg (fun k ↦ up A ⋙ k) (congrArg Cat.Hom.toFunctor sq.w))
    exact ⟨⟨⟨(down B ⋙ l).toCatHom, congrArg (fun k ↦ (down A ⋙ k).toCatHom) hl,
      congrArg (fun k ↦ (down B ⋙ k).toCatHom) hr⟩⟩⟩

end Tests

private abbrev point := Discrete Unit
private abbrev init : Discrete Empty ⥤ point := (Functor.const _).obj ⟨()⟩
private abbrev ends : Discrete Bool ⥤ Fin 2 :=
  Discrete.functor (fun b ↦ if b then 1 else 0)
private abbrev forward : Fin 2 ⥤ WalkingIso.{0} := ComposableArrows.mk₁ WalkingIso.iso.hom

variable {C D : Cat.{v,u}} (p : C ⟶ D)

private theorem init_iff :
    HasLiftingProperty (test init) p ↔ Function.Surjective p.toFunctor.obj := by
  rw [test_iff]
  constructor
  · intro h y
    obtain ⟨l, _, hr⟩ := h (Discrete.functor Empty.elim) ((Functor.const _).obj y)
      (Discrete.functor_ext (fun i ↦ i.elim))
    exact ⟨l.obj ⟨()⟩, Functor.congr_obj hr ⟨()⟩⟩
  · intro h _ g _
    obtain ⟨x, hx⟩ := h (g.obj ⟨()⟩)
    exact ⟨(Functor.const _).obj x, Discrete.functor_ext (fun i ↦ i.elim),
      Discrete.functor_ext fun _ ↦ hx⟩

private theorem ends_iff : HasLiftingProperty (test ends) p ↔ p.toFunctor.Full := by
  rw [test_iff]
  constructor
  · intro h
    constructor
    intro x y f
    obtain ⟨l, hl, hr⟩ := h (Discrete.functor (fun b ↦ if b then y else x))
      (ComposableArrows.mk₁ f) (Discrete.functor_ext (by rintro (_|_) <;> rfl))
    have hx : l.obj 0 = x := Functor.congr_obj hl ⟨false⟩
    have hy : l.obj 1 = y := Functor.congr_obj hl ⟨true⟩
    let k := homOfLE (show (0 : Fin 2) ≤ 1 by decide)
    refine ⟨eqToHom hx.symm ≫ l.map k ≫ eqToHom hy, ?_⟩
    have w := Functor.congr_hom hr k
    rw [Functor.comp_map] at w
    rw [Functor.map_comp, Functor.map_comp, w, eqToHom_map, eqToHom_map]
    simp only [Category.assoc, eqToHom_trans, eqToHom_refl, Category.comp_id]
    erw [← Category.assoc, eqToHom_trans, eqToHom_refl, Category.id_comp]
    rfl
  · intro h f g w
    have hx : p.toFunctor.obj (f.obj ⟨false⟩) = g.obj 0 := Functor.congr_obj w ⟨false⟩
    have hy : p.toFunctor.obj (f.obj ⟨true⟩) = g.obj 1 := Functor.congr_obj w ⟨true⟩
    let k := homOfLE (show (0 : Fin 2) ≤ 1 by decide)
    obtain ⟨a, ha⟩ := p.toFunctor.map_surjective (eqToHom hx ≫ g.map k ≫ eqToHom hy.symm)
    exact ⟨ComposableArrows.mk₁ a, Discrete.functor_ext (by rintro (_|_) <;> rfl),
      ComposableArrows.ext₁ hx hy ha⟩

private theorem forward_iff :
    HasLiftingProperty (test forward) p ↔ p.toFunctor.ReflectsIsomorphisms := by
  rw [test_iff]
  constructor
  · intro h
    constructor
    intro x y a ha
    obtain ⟨l, hl, _⟩ := h (ComposableArrows.mk₁ a)
      (WalkingIso.fromIso (asIso (p.toFunctor.map a)))
      (ComposableArrows.ext₁ rfl rfl (by
        erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
        rfl))
    let k := homOfLE (show (0 : Fin 2) ≤ 1 by decide)
    change IsIso ((ComposableArrows.mk₁ a).map k)
    rw [← hl]
    exact l.map_isIso WalkingIso.iso.hom
  · intro h f g w
    let k := homOfLE (show (0 : Fin 2) ≤ 1 by decide)
    have h' : IsIso ((f ⋙ p.toFunctor).map k) := by
      rw [w]
      exact g.map_isIso WalkingIso.iso.hom
    have hi : IsIso (p.toFunctor.map (f.map k)) := h'
    let := isIso_of_reflects_iso (f.map k) p.toFunctor
    refine ⟨WalkingIso.fromIso (asIso (f.map k)), ComposableArrows.ext₁ rfl rfl ?_, ?_⟩
    · erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
      rfl
    · apply WalkingIso.equiv.injective
      have he : ∀ (a b : Fin 2 ⥤ D) (i : a.obj 0 ≅ a.obj 1) (j : b.obj 0 ≅ b.obj 1),
          i.hom = a.map k → j.hom = b.map k → a = b →
          (⟨a.obj 0, a.obj 1, i⟩ : Σ X Y : D, X ≅ Y) = ⟨b.obj 0, b.obj 1, j⟩ := by
        rintro a _ i j hi hj rfl
        rw [Iso.ext (hi.trans hj.symm)]
      exact he _ _ (WalkingIso.toIso (WalkingIso.fromIso (asIso (f.map k)) ⋙ p.toFunctor))
        (WalkingIso.toIso g) rfl rfl w

private theorem via_tests (h : ∀ {X Y : Cat.{v,u}} (i : X ⟶ Y),
    (∀ {A B : Cat.{v,u}} (q : A ⟶ B), IsSmothering q.toFunctor → HasLiftingProperty i q) →
      HasLiftingProperty i p) : IsSmothering p.toFunctor :=
  ⟨(init_iff p).mp (h _ fun q hq ↦ (init_iff q).mpr hq.surjective),
    (ends_iff p).mp (h _ fun q hq ↦ (ends_iff q).mpr hq.full),
    (forward_iff p).mp (h _ fun q hq ↦ (forward_iff q).mpr hq.reflectsIsomorphisms)⟩

variable {p}

/-- Retracts in the arrow category of Cat. -/
theorem of_retract {A B : Cat.{v,u}} {q : A ⟶ B} (r : RetractArrow p q)
    (hq : IsSmothering q.toFunctor) : IsSmothering p.toFunctor := by
  apply via_tests
  intro X Y i hi
  let := hi q hq
  exact r.rightLiftingProperty i

/-- Base change along any functor, for any strict pullback. -/
theorem of_isPullback {A B : Cat.{v,u}} {s : C ⟶ A} {q : A ⟶ B} {t : D ⟶ B}
    (sq : IsPullback s p q t) (hq : IsSmothering q.toFunctor) : IsSmothering p.toFunctor := by
  apply via_tests
  intro X Y i hi
  let := hi q hq
  exact sq.hasLiftingProperty i

/-- Products of any family for which the indicated products exist. -/
theorem pi {J : Type w} {A B : J → Cat.{v,u}} [HasProduct A] [HasProduct B]
    (q : ∀ j, A j ⟶ B j) (hq : ∀ j, IsSmothering (q j).toFunctor) :
    IsSmothering (Limits.Pi.map q).toFunctor := by
  apply via_tests
  intro X Y i hi
  have := fun j ↦ hi (q j) (hq j)
  infer_instance

/-- A continuous inverse transfinite composite. At each internal limit ordinal the stage
is the limit of the preceding stages (Elements C.2.3). -/
theorem transfinite {J : Type w} [LinearOrder J] [OrderBot J] [SuccOrder J]
    [WellFoundedLT J] {F : Jᵒᵖ ⥤ Cat.{v,u}} [F.rightOp.IsWellOrderContinuous]
    {c : Cone F} (hc : IsLimit c)
    (h : ∀ j, ¬IsMax j → IsSmothering (F.map (homOfLE (Order.le_succ j)).op).toFunctor) :
    IsSmothering (c.π.app (op ⊥)).toFunctor := by
  apply via_tests
  intro X Y i hi
  exact (HasLiftingProperty.transfiniteComposition.hasLiftingProperty_ι_app_bot
    (p := i.op) (hc := isColimitCoconeRightOpOfCone F hc) (fun j hj ↦ (hi _ (h j hj)).op)).unop

/-- The projection from the limit of a countable tower to its first stage. -/
theorem tower {F : ℕᵒᵖ ⥤ Cat.{v,u}} {c : Cone F} (hc : IsLimit c)
    (h : ∀ n, IsSmothering (F.map (homOfLE (Nat.le_succ n)).op).toFunctor) :
    IsSmothering (c.π.app (op 0)).toFunctor := by
  apply via_tests
  intro X Y i hi
  exact InfinityCosmos.towerProjection_hasLiftingProperty hc (fun n ↦ hi _ (h n))

section Functors

variable {X : Type u} {Y : Type u₁} {Z : Type u₂} [Category.{v} X]
    [Category.{v₁} Y] [Category.{v₂} Z] {F : X ⥤ Y} {G : Y ⥤ Z}

theorem comp (hF : IsSmothering F) (hG : IsSmothering G) : IsSmothering (F ⋙ G) := by
  let := hF.full
  let := hG.full
  let := hF.reflectsIsomorphisms
  let := hG.reflectsIsomorphisms
  exact ⟨hG.surjective.comp hF.surjective, inferInstance, inferInstance⟩

theorem of_surjective_equivalence (F : X ⥤ Y) [F.IsEquivalence]
    (h : Function.Surjective F.obj) : IsSmothering F :=
  ⟨h, inferInstance, inferInstance⟩

private theorem iso_eq {a b c d : Y} (i : a ≅ b) (j : c ≅ d) (h : a = c) (k : b = d)
    (w : i.hom = eqToHom h ≫ j.hom ≫ eqToHom k.symm) :
    (⟨a, b, i⟩ : Σ x y : Y, x ≅ y) = ⟨c, d, j⟩ := by
  subst c d
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id] at w
  rw [Iso.ext w]

/-- Right lifting against the source point of the walking isomorphism,
expressed as a strict diagonal in every square of functors. -/
theorem lift_walkingIso (hF : IsSmothering F) (f : Discrete Unit ⥤ X)
    (g : WalkingIso.{0} ⥤ Y)
    (w : f ⋙ F = (Functor.const (Discrete Unit)).obj WalkingIso.zero ⋙ g) :
    ∃ l : WalkingIso.{0} ⥤ X,
      (Functor.const (Discrete Unit)).obj WalkingIso.zero ⋙ l = f ∧ l ⋙ F = g := by
  let := hF.full
  let := hF.reflectsIsomorphisms
  have hx : F.obj (f.obj ⟨()⟩) = g.obj WalkingIso.zero := Functor.congr_obj w ⟨()⟩
  obtain ⟨y, hy⟩ := hF.surjective (g.obj WalkingIso.one)
  obtain ⟨a, ha⟩ := F.map_surjective
    (eqToHom hx ≫ (WalkingIso.toIso g).hom ≫ eqToHom hy.symm)
  have hi : IsIso (F.map a) := by rw [ha]; infer_instance
  let := isIso_of_reflects_iso a F
  let l := WalkingIso.fromIso.{0} (asIso a)
  exact ⟨l, Discrete.functor_ext (by rintro ⟨⟩; rfl), WalkingIso.equiv.injective
    (iso_eq (WalkingIso.toIso (l ⋙ F)) (WalkingIso.toIso g) hx hy ha)⟩

/-- Strict surjectivity on arrows, allowing both endpoints to vary. -/
theorem surjective_mapArrow (hF : IsSmothering F) : Function.Surjective F.mapArrow.obj := by
  let := hF.full
  rintro ⟨x, y, f⟩
  obtain ⟨a, rfl⟩ := hF.surjective x
  obtain ⟨b, rfl⟩ := hF.surjective y
  obtain ⟨t, rfl⟩ := F.map_surjective f
  exact ⟨Arrow.mk t, rfl⟩

/-- Exercise 3.1.ii(iv), footnote 2. Fullness of the first functor
is unnecessary: the preimages of an arrow may have arbitrary endpoints. -/
theorem cancel_of_surjective (h : IsSmothering (F ⋙ G)) (ho : Function.Surjective F.obj)
    (ha : Function.Surjective F.mapArrow.obj) : IsSmothering G := by
  let := h.full
  let := h.reflectsIsomorphisms
  refine ⟨fun z ↦ ?_, ⟨?_⟩, ⟨?_⟩⟩
  · obtain ⟨x, hx⟩ := h.surjective z
    exact ⟨F.obj x, hx⟩
  · intro x y k
    obtain ⟨a, rfl⟩ := ho x
    obtain ⟨b, rfl⟩ := ho y
    obtain ⟨t, ht⟩ := (F ⋙ G).map_surjective (X := a) (Y := b) k
    exact ⟨F.map t, ht⟩
  · intro x y k hk
    have aux (a : Arrow Y) (e : IsIso (G.map a.hom)) : IsIso a.hom := by
      obtain ⟨b, rfl⟩ := ha a
      have : IsIso ((F ⋙ G).map b.hom) := e
      let := isIso_of_reflects_iso b.hom (F ⋙ G)
      exact F.map_isIso b.hom
    exact aux (Arrow.mk k) hk

theorem cancel (h : IsSmothering (F ⋙ G)) (hF : IsSmothering F) : IsSmothering G :=
  h.cancel_of_surjective hF.surjective hF.surjective_mapArrow

end Functors

attribute [local instance] uliftCategory

/-- Bundled lifting property in Cat after strict changes of universes. -/
theorem hasLiftingProperty_source (h : IsSmothering p.toFunctor) :
    HasLiftingProperty
      ((ULiftHom.down ⋙ ULift.downFunctor ⋙
        (Functor.const (Discrete Unit)).obj WalkingIso.zero.{0} ⋙
        ULift.upFunctor ⋙ ULiftHom.up).toCatHom :
        Cat.of (ULiftHom.{v} (ULift.{u} (Discrete Unit))) ⟶
        Cat.of (ULiftHom.{v} (ULift.{u} WalkingIso.{0}))) p :=
  (test_iff ((Functor.const (Discrete Unit)).obj WalkingIso.zero.{0}) p).mpr h.lift_walkingIso

end

end LeanFormalizations.Quasicategories.IsSmothering
