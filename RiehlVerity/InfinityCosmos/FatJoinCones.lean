/-
Copyright (c) 2026 The lean-formalizations contributors.
SPDX-License-Identifier: Apache-2.0
-/
module

public import RiehlVerity.InfinityCosmos.CommaMap
public import LeanFormalizations.InfinityCosmos.SimplicialCotensorAction
public import LeanFormalizations.Quasicategories.FatJoinComparison

/-!
# Universal cones and cocones as powers by fat joins

[Riehl–Verity, Elements, Lemma 4.2.3, p. 106](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=120).

For every probe, transpose the actual interval family of a comma object.
The endpoint equations are exactly the two gluing conditions of the fat
join. This gives a bijection on each represented hom and hence an isomorphism.
The point factor is removed by the left unitor for cones and the right
unitor for cocones. Both comparisons commute with the canonical comma
maps for a simultaneous change of diagram shape and target.

Mathlib, Apache-2.0 (see LICENSES/Mathlib-Apache-2.0.txt):
* [Closed monoidal transposition](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Monoidal/Closed/Basic.lean#L137-L204)
  by Kim Morrison, Bhavik Mehta, Daniel Carranza and Joël Riou.
* [Enriched whiskering](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Enriched/Ordinary/Basic.lean#L67-L116)
  by Joël Riou.
* [Yoneda detection](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Yoneda.lean#L891-L899)
  by Kim Morrison.
-/

public section

open CategoryTheory Enriched Limits MonoidalCategory MonoidalClosed SimplicialCategory SSet
open CartesianMonoidalCategory (fst snd toUnit)
open scoped Simplicial

universe v u

namespace LeanFormalizations.InfinityCosmos

open Quasicategories SimplicialCotensor

noncomputable section

variable {D : Type u} [Category.{v} D] [SimplicialCategory D]
variable (K : InfinityCosmos D) {A B X Y : D} {I J L : SSet.{v}}

namespace FatJoinCones

variable {W : SSet.{v}}

/-- Uncurry an arrow in a cotensor and change its weight along an isomorphism. -/
def cylinder (T : SimplicialCotensor J A) (e : W ≅ J)
    (p : (Δ[1] : SSet.{v}) ⟶ sHom X T.obj) : W ⊗ Δ[1] ⟶ sHom X A :=
  e.hom ▷ _ ≫ uncurry (p ≫ (T.homIso X).hom)

theorem cylinder_bijective (T : SimplicialCotensor J A) (e : W ≅ J) (X : D) :
    Function.Bijective (cylinder (X := X) T e) := by
  constructor
  · intro p q h
    apply (cancel_mono (T.homIso X).hom).mp
    apply uncurry_injective
    exact (cancel_epi (e.hom ▷ Δ[1])).mp h
  · intro z
    refine ⟨curry (e.inv ▷ _ ≫ z) ≫ (T.homIso X).inv, ?_⟩
    rw [cylinder, Category.assoc, Iso.inv_hom_id, Category.comp_id, uncurry_curry,
      ← Category.assoc, ← comp_whiskerRight, Iso.hom_inv_id, id_whiskerRight, Category.id_comp]

theorem endpoint (T : SimplicialCotensor J A) (e : W ≅ J)
    (p : (Δ[1] : SSet.{v}) ⟶ sHom X T.obj) (i : Fin 2) (b : X ⟶ T.obj) :
    CartesianMonoidalCategory.lift (𝟙 W) (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫
        cylinder T e p = e.hom ≫ T.homEquiv X b ↔
      p.app _ (stdSimplex.obj₀Equiv.symm i) = homEquiv' X T.obj b := by
  let v : 𝟙_ SSet.{v} ⟶ Δ[1] := SSet.const (stdSimplex.obj₀Equiv.symm i)
  have hv : CartesianMonoidalCategory.lift (𝟙 W)
      (SSet.const (stdSimplex.obj₀Equiv.symm i)) ≫ e.hom ▷ Δ[1] =
      e.hom ≫ (ρ_ J).inv ≫ J ◁ v := rfl
  rw [cylinder, ← Category.assoc, hv, Category.assoc, Category.assoc,
    ← uncurry_natural_left, ← Category.assoc v, cancel_epi]
  have h (a : X ⟶ T.obj) :
      T.homEquiv X a = (ρ_ J).inv ≫ uncurry (eHomEquiv SSet.{v} a ≫ (T.homIso X).hom) := by
    change uncurry' ((𝟙 _) ≫ eHomEquiv SSet.{v} a ≫ (T.homIso X).hom) = _
    rw [Category.id_comp]
    rfl
  have k := h ((eHomEquiv SSet.{v}).symm (v ≫ p))
  rw [Equiv.apply_symm_apply] at k
  rw [← k, Equiv.apply_eq_iff_eq, Equiv.symm_apply_eq]
  exact (SSet.unitHomEquiv _).apply_eq_iff_eq.symm

theorem cylinder_pre (T : SimplicialCotensor J A) (e : W ≅ J)
    (p : (Δ[1] : SSet.{v}) ⟶ sHom X T.obj) (h : Y ⟶ X) :
    cylinder T e (p ≫ eHomWhiskerRight SSet.{v} h T.obj) =
      cylinder T e p ≫ eHomWhiskerRight SSet.{v} h A := by
  rw [cylinder, cylinder, uncurry_homIso, uncurry_homIso, Category.assoc]
  congr 1
  ext n w
  obtain ⟨j, t⟩ := w
  exact assoc_app ((eHomEquiv SSet.{v} h).app n PUnit.unit) (p.app n t) (T.eval.app n j)

section Glue

variable (U : SimplicialCotensor I A) (V : SimplicialCotensor L A)
  (T : SimplicialCotensor J A) (e : I ⊗ L ≅ J) (f : U.obj ⟶ T.obj) (g : V.obj ⟶ T.obj)
  (hf : e.hom ≫ T.eval ≫ eHomWhiskerRight SSet.{v} f A = fst I L ≫ U.eval)
  (hg : e.hom ≫ T.eval ≫ eHomWhiskerRight SSet.{v} g A = snd I L ≫ V.eval)

private theorem left_iff (p : (Δ[1] : SSet.{v}) ⟶ sHom X T.obj) (b : X ⟶ U.obj)
    (h : e.hom ≫ T.eval ≫ eHomWhiskerRight SSet.{v} f A = fst I L ≫ U.eval) :
    SSet.ι₀ ≫ cylinder T e p = fst I L ≫ U.homEquiv X b ↔
      p.app _ (stdSimplex.obj₀Equiv.symm 0) = homEquiv' X T.obj (b ≫ f) := by
  rw [← endpoint T e p 0, homEquiv_apply, homEquiv_apply, eHomWhiskerRight_comp,
    ← Category.assoc T.eval, ← Category.assoc e.hom, h, Category.assoc]
  rfl

private theorem right_iff (p : (Δ[1] : SSet.{v}) ⟶ sHom X T.obj) (c : X ⟶ V.obj)
    (h : e.hom ≫ T.eval ≫ eHomWhiskerRight SSet.{v} g A = snd I L ≫ V.eval) :
    SSet.ι₁ ≫ cylinder T e p = snd I L ≫ V.homEquiv X c ↔
      p.app _ (stdSimplex.obj₀Equiv.symm 1) = homEquiv' X T.obj (c ≫ g) := by
  rw [← endpoint T e p 1, homEquiv_apply, homEquiv_apply, eHomWhiskerRight_comp,
    ← Category.assoc T.eval, ← Category.assoc e.hom, h, Category.assoc]
  rfl

private def glue (d : CommaFamily f g X) : fatJoin I L ⟶ sHom X A :=
  fatJoin.desc (U.homEquiv X d.b) (cylinder T e d.arrow) (V.homEquiv X d.c)
    ((left_iff U T e f _ _ hf).mpr d.source) ((right_iff V T e g _ _ hg).mpr d.target)


-- Recover the three pieces independently, then use the endpoint equivalences
-- to certify the source and target of the recovered arrow.
private theorem glue_bijective (X : D) :
    Function.Bijective (glue (X := X) U V T e f g hf hg) := by
  constructor
  · intro a b h
    apply CommaFamily.ext
    · apply (U.homEquiv X).injective
      simpa only [glue, fatJoin.inl_desc] using congrArg (fatJoinInl I L ≫ ·) h
    · apply (V.homEquiv X).injective
      simpa only [glue, fatJoin.inr_desc] using congrArg (fatJoinInr I L ≫ ·) h
    · apply (cylinder_bijective T e X).injective
      simpa only [glue, fatJoin.cylinder_desc] using congrArg (fatJoinCylinder I L ≫ ·) h
  · intro z
    obtain ⟨b, hb⟩ := (U.homEquiv X).surjective (fatJoinInl I L ≫ z)
    obtain ⟨c, hc⟩ := (V.homEquiv X).surjective (fatJoinInr I L ≫ z)
    obtain ⟨p, hp⟩ := (cylinder_bijective T e X).surjective (fatJoinCylinder I L ≫ z)
    refine ⟨⟨b, c, p, (left_iff U T e f p b hf).mp ?_, (right_iff V T e g p c hg).mp ?_⟩, ?_⟩
    · rw [hb, hp, ι₀_fatJoinCylinder_assoc]
    · rw [hc, hp, ι₁_fatJoinCylinder_assoc]
    · apply fatJoin.hom_ext <;> simp only [glue, fatJoin.inl_desc, fatJoin.cylinder_desc,
        fatJoin.inr_desc, hb, hc, hp]

private def family : fatJoin I L ⟶ sHom (comma K f g) A :=
  glue U V T e f g hf hg (commaHomEquiv K f g _ (𝟙 _))

private theorem family_pre (h : X ⟶ comma K f g) :
    family K U V T e f g hf hg ≫ eHomWhiskerRight SSet.{v} h A =
      glue U V T e f g hf hg (commaHomEquiv K f g _ h) := by
  apply fatJoin.hom_ext <;>
    simp only [family, glue, fatJoin.inl_desc_assoc, fatJoin.inl_desc, fatJoin.inr_desc_assoc,
      fatJoin.inr_desc, fatJoin.cylinder_desc_assoc, fatJoin.cylinder_desc, commaHomEquiv_apply_b,
      commaHomEquiv_apply_c, commaHomEquiv_apply_arrow, Category.id_comp,
      homEquiv_apply, eHomWhiskerRight_comp, Category.assoc]
  rw [← cylinder_pre, Category.assoc]

private def comparison : comma K f g ≅ (K.cotensor (fatJoin I L) A).obj := by
  let W := K.cotensor (fatJoin I L) A
  let a := (W.homEquiv _).symm (family K U V T e f g hf hg)
  have ha : IsIso a := by
    apply isIso_of_yoneda_map_bijective
    intro X
    have eq : (fun h : X ⟶ comma K f g ↦ h ≫ a) = (W.homEquiv X).symm ∘
        glue U V T e f g hf hg ∘ (commaHomEquiv K f g X) := by
      funext h
      apply (W.homEquiv X).injective
      simp only [Function.comp_apply, Equiv.apply_symm_apply]
      rw [homEquiv_apply, eHomWhiskerRight_comp, ← Category.assoc, ← homEquiv_apply]
      exact (congrArg (· ≫ eHomWhiskerRight SSet.{v} h A) ((W.homEquiv _).apply_symm_apply
        (family K U V T e f g hf hg))).trans (family_pre K U V T e f g hf hg h)
    rw [eq]
    exact (W.homEquiv X).symm.bijective.comp
      ((glue_bijective U V T e f g hf hg X).comp (commaHomEquiv K f g X).bijective)
  exact asIso a

private theorem comparison_eval :
    (K.cotensor (fatJoin I L) A).homEquiv _ (comparison K U V T e f g hf hg).hom =
      family K U V T e f g hf hg :=
  Equiv.apply_symm_apply _ _

private theorem comparison_left :
    (comparison K U V T e f g hf hg).hom ≫
      (K.cotensor (fatJoin I L) A).restrict U (fatJoinInl I L) = commaP0 K f g := by
  apply (U.homEquiv _).injective
  rw [homEquiv_apply, eHomWhiskerRight_comp, eval_restrict_assoc,
    ← homEquiv_apply, comparison_eval]
  simp [family, glue]

private theorem comparison_right :
    (comparison K U V T e f g hf hg).hom ≫
      (K.cotensor (fatJoin I L) A).restrict V (fatJoinInr I L) = commaP1 K f g := by
  apply (V.homEquiv _).injective
  rw [homEquiv_apply, eHomWhiskerRight_comp, eval_restrict_assoc,
    ← homEquiv_apply, comparison_eval]
  simp [family, glue]

end Glue

section Naturality

variable {I' J' L' : SSet.{v}} (U : SimplicialCotensor I A)
  (V : SimplicialCotensor L A) (T : SimplicialCotensor J A)
  (U' : SimplicialCotensor I' B) (V' : SimplicialCotensor L' B)
  (T' : SimplicialCotensor J' B)
  (e : I ⊗ L ≅ J) (e' : I' ⊗ L' ≅ J')
  (a : A ⟶ B) (i : I' ⟶ I) (j : J' ⟶ J) (l : L' ⟶ L)
  (p : T.obj ⟶ T'.obj) (q : U.obj ⟶ U'.obj) (r : V.obj ⟶ V'.obj)

private theorem cylinder_post
    (he : (i ⊗ₘ l) ≫ e.hom = e'.hom ≫ j)
    (hp : T'.eval ≫ eHomWhiskerRight SSet.{v} p B =
      j ≫ T.eval ≫ eHomWhiskerLeft SSet.{v} T.obj a)
    (d : (Δ[1] : SSet.{v}) ⟶ sHom X T.obj) :
    cylinder T' e' (d ≫ eHomWhiskerLeft SSet.{v} X p) =
      (i ⊗ₘ l) ▷ Δ[1] ≫ cylinder T e d ≫ eHomWhiskerLeft SSet.{v} X a := by
  rw [cylinder, cylinder, uncurry_homIso, uncurry_homIso, Category.assoc (e.hom ▷ _),
    ← Category.assoc ((i ⊗ₘ l) ▷ _), ← comp_whiskerRight, he, comp_whiskerRight, Category.assoc (e'.hom ▷ _)]
  congr 1
  ext n w
  obtain ⟨k, t⟩ := w
  let u := (eHomEquiv SSet.{v} p).app n PUnit.unit
  let v := (eHomEquiv SSet.{v} a).app n PUnit.unit
  have hk : (sHomComp T.obj T'.obj B).app n (u, T'.eval.app n k) =
      (sHomComp T.obj A B).app n (T.eval.app n (j.app n k), v) :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hp n) k
  exact (assoc_app (d.app n t) u (T'.eval.app n k)).trans
    ((congrArg (fun z ↦ (sHomComp X T.obj B).app n (d.app n t, z)) hk).trans
      (assoc_app (d.app n t) (T.eval.app n (j.app n k)) v).symm)

private def changeMap := T.restrict (K.cotensor J' A) j ≫ (K.cotensor J' A).postcompose T' a

private theorem changeMap_eval :
    T'.eval ≫ eHomWhiskerRight SSet.{v} (changeMap K T T' a j) B =
      j ≫ T.eval ≫ eHomWhiskerLeft SSet.{v} T.obj a := by
  rw [changeMap, eHomWhiskerRight_comp, eval_postcompose_assoc, eHom_whisker_exchange,
    eval_restrict_assoc]

private theorem changeMap_family (b : X ⟶ T.obj) :
    T'.homEquiv X (b ≫ changeMap K T T' a j) =
      j ≫ T.homEquiv X b ≫ eHomWhiskerLeft SSet.{v} X a := by
  simp only [homEquiv_apply, eHomWhiskerRight_comp, ← Category.assoc,
    changeMap_eval]
  rw [Category.assoc, Category.assoc, Category.assoc, eHom_whisker_exchange, Category.assoc]

variable (f : U.obj ⟶ T.obj) (g : V.obj ⟶ T.obj) (f' : U'.obj ⟶ T'.obj) (g' : V'.obj ⟶ T'.obj)
  (hf : e.hom ≫ T.eval ≫ eHomWhiskerRight SSet.{v} f A = fst I L ≫ U.eval)
  (hg : e.hom ≫ T.eval ≫ eHomWhiskerRight SSet.{v} g A = snd I L ≫ V.eval)
  (hf' : e'.hom ≫ T'.eval ≫ eHomWhiskerRight SSet.{v} f' B = fst I' L' ≫ U'.eval)
  (hg' : e'.hom ≫ T'.eval ≫ eHomWhiskerRight SSet.{v} g' B = snd I' L' ≫ V'.eval)

private theorem naturality
    (he : (i ⊗ₘ l) ≫ e.hom = e'.hom ≫ j)
    (hq : q = changeMap K U U' a i) (hr : r = changeMap K V V' a l)
    (hg₀ : g ≫ changeMap K T T' a j = r ≫ g')
    (hf₀ : f ≫ changeMap K T T' a j = q ≫ f') :
    commaMap K f g f' g' _ _ _ hg₀ hf₀ ≫ (comparison K U' V' T' e' f' g' hf' hg').hom =
      (comparison K U V T e f g hf hg).hom ≫ changeMap K
        (K.cotensor (fatJoin I L) A) (K.cotensor (fatJoin I' L') B) a (fatJoin.map i l) := by
  subst q r
  apply ((K.cotensor (fatJoin I' L') B).homEquiv _).injective
  rw [changeMap_family, comparison_eval, homEquiv_apply, eHomWhiskerRight_comp,
    ← Category.assoc, ← homEquiv_apply, comparison_eval, family_pre]
  apply fatJoin.hom_ext <;>
    simp only [family, glue, fatJoin.inl_desc, fatJoin.inr_desc, fatJoin.cylinder_desc,
      fatJoin.inl_map_assoc, fatJoin.inr_map_assoc, fatJoin.cylinder_map_assoc,
      fatJoin.inl_desc_assoc, fatJoin.inr_desc_assoc, fatJoin.cylinder_desc_assoc,
      commaHomEquiv_apply_b, commaHomEquiv_apply_c, commaHomEquiv_apply_arrow,
      commaMap_p0, commaMap_p1, commaMap_toInterval, Category.id_comp, changeMap_family]
  rw [homEquiv_apply, eHomWhiskerRight_comp, eval_postcompose_assoc, eHom_whisker_exchange,
    ← Category.assoc, ← homEquiv_apply]
  exact cylinder_post T T' e e' a i j l _ he (changeMap_eval K T T' a j) _

end Naturality

private theorem unit_change (a : A ⟶ B) :
    changeMap K (unit A) (unit B) a (𝟙 _) = a := by
  have h : (unit A).restrict (K.cotensor (𝟙_ SSet.{v}) A) (𝟙 _) ≫
      (K.cotensor (𝟙_ SSet.{v}) A).postcompose (unit B) a =
        (unit A).postcompose (unit B) a := by
    apply ((unit B).homEquiv _).injective
    rw [homEquiv_apply, homEquiv_apply, eHomWhiskerRight_comp, eval_postcompose_assoc,
      eHom_whisker_exchange, eval_restrict_assoc, Category.id_comp, eval_postcompose]
  exact h.trans (unit_postcompose a)

/-- Diagonals commute with simultaneous change of shape and target. -/
theorem diagonal_naturality {J' : SSet.{v}} (a : A ⟶ B) (j : J' ⟶ J) :
    (K.cotensor J A).diagonal ≫
        ((K.cotensor J A).restrict (K.cotensor J' A) j ≫
          (K.cotensor J' A).postcompose (K.cotensor J' B) a) =
      a ≫ (K.cotensor J' B).diagonal := by
  rw [← Category.assoc, ← SimplicialCotensor.diagonal_naturality (K.cotensor J' A), diagonal]
  erw [← restrict_comp, diagonal, CartesianMonoidalCategory.comp_toUnit]

private theorem cone_left (T : SimplicialCotensor J A) :
    (λ_ J).hom ≫ T.eval ≫ eHomWhiskerRight SSet.{v} T.diagonal A =
      fst (𝟙_ SSet.{v}) J ≫ (unit A).eval := by
  rw [eval_diagonal, ← Category.assoc]
  exact congrArg (· ≫ (unit A).eval) (CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _)

private theorem cone_right (T : SimplicialCotensor J A) :
    (λ_ J).hom ≫ T.eval ≫ eHomWhiskerRight SSet.{v} (𝟙 T.obj) A =
      snd (𝟙_ SSet.{v}) J ≫ T.eval := by
  simp [CartesianMonoidalCategory.leftUnitor_hom]

private theorem cocone_left (T : SimplicialCotensor J A) :
    (ρ_ J).hom ≫ T.eval ≫ eHomWhiskerRight SSet.{v} (𝟙 T.obj) A =
      fst J (𝟙_ SSet.{v}) ≫ T.eval := by
  simp [CartesianMonoidalCategory.rightUnitor_hom]

private theorem cocone_right (T : SimplicialCotensor J A) :
    (ρ_ J).hom ≫ T.eval ≫ eHomWhiskerRight SSet.{v} T.diagonal A =
      snd J (𝟙_ SSet.{v}) ≫ (unit A).eval := by
  rw [eval_diagonal, ← Category.assoc]
  exact congrArg (· ≫ (unit A).eval) (CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _)


variable (J : SSet.{v}) (A : D)

/-- Elements 4.2.3. Cones over the universal diagram are families on the
fat join with a point on the left. -/
def coneIso :
    comma K (K.cotensor J A).diagonal (𝟙 _) ≅
      (K.cotensor (fatJoin (𝟙_ SSet.{v}) J) A).obj :=
  comparison K (unit A) (K.cotensor J A) (K.cotensor J A) (λ_ J) _ _
    (cone_left _) (cone_right _)

/-- Elements 4.2.3. Cocones under the universal diagram are families on
the fat join with a point on the right. -/
def coconeIso :
    comma K (𝟙 _) (K.cotensor J A).diagonal ≅
      (K.cotensor (fatJoin J (𝟙_ SSet.{v})) A).obj :=
  comparison K (K.cotensor J A) (unit A) (K.cotensor J A) (ρ_ J) _ _
    (cocone_left _) (cocone_right _)
/-- Restriction to the summit recovers the source projection. -/
theorem coneIso_left :
    (coneIso K J A).hom ≫
      (K.cotensor (fatJoin (𝟙_ SSet.{v}) J) A).restrict (unit A) (fatJoinInl (𝟙_ SSet.{v}) J) =
        commaP0 K (K.cotensor J A).diagonal (𝟙 _) :=
  comparison_left K (unit A) (K.cotensor J A) (K.cotensor J A) (λ_ J) _ _ (cone_left _) (cone_right _)

/-- Restriction to the diagram recovers the target projection. -/
theorem coneIso_right :
    (coneIso K J A).hom ≫
      (K.cotensor (fatJoin (𝟙_ SSet.{v}) J) A).restrict (K.cotensor J A) (fatJoinInr (𝟙_ SSet.{v}) J) =
        commaP1 K (K.cotensor J A).diagonal (𝟙 _) :=
  comparison_right K (unit A) (K.cotensor J A) (K.cotensor J A) (λ_ J) _ _ (cone_left _) (cone_right _)

/-- On the cylinder, the cone is the actual transposed simplicial arrow. -/
theorem coneIso_cylinder :
    fatJoinCylinder (𝟙_ SSet.{v}) J ≫
        (K.cotensor (fatJoin (𝟙_ SSet.{v}) J) A).homEquiv _ (coneIso K J A).hom =
      (λ_ J).hom ▷ Δ[1] ≫ uncurry
        ((K.cotensor Δ[1] (K.cotensor J A).obj).homEquiv _
          (commaToInterval K (K.cotensor J A).diagonal (𝟙 _)) ≫ ((K.cotensor J A).homIso _).hom) := by
  erw [coneIso, comparison_eval, family, glue, fatJoin.cylinder_desc,
    commaHomEquiv_apply_arrow, Category.id_comp]
  rfl

/-- Simultaneous naturality in the diagram shape and the target. -/
theorem coneIso_naturality {J J' : SSet.{v}} {A : D} (a : A ⟶ B) (j : J' ⟶ J) :
    let p := (K.cotensor J A).restrict (K.cotensor J' A) j ≫ (K.cotensor J' A).postcompose (K.cotensor J' B) a
    commaMap K (K.cotensor J A).diagonal (𝟙 _) (K.cotensor J' B).diagonal (𝟙 _)
        p p a (by simp) (diagonal_naturality K a j) ≫ (coneIso K J' B).hom =
      (coneIso K J A).hom ≫
        ((K.cotensor (fatJoin (𝟙_ SSet.{v}) J) A).restrict (K.cotensor (fatJoin (𝟙_ SSet.{v}) J') A)
          (fatJoin.map (𝟙 _) j) ≫ (K.cotensor (fatJoin (𝟙_ SSet.{v}) J') A).postcompose
            (K.cotensor (fatJoin (𝟙_ SSet.{v}) J') B) a) := by
  exact naturality K (unit A) (K.cotensor J A) (K.cotensor J A)
    (unit B) (K.cotensor J' B) (K.cotensor J' B) (λ_ J) (λ_ J') a (𝟙 _) j j
    a _ _ _ _ _ (cone_left _) (cone_right _) (cone_left _) (cone_right _)
    (by simp) (unit_change K a).symm rfl (by simp) (diagonal_naturality K a j)

/-- Restriction to the diagram recovers the source projection. -/
theorem coconeIso_left :
    (coconeIso K J A).hom ≫
      (K.cotensor (fatJoin J (𝟙_ SSet.{v})) A).restrict (K.cotensor J A) (fatJoinInl J (𝟙_ SSet.{v})) =
        commaP0 K (𝟙 _) (K.cotensor J A).diagonal :=
  comparison_left K (K.cotensor J A) (unit A) (K.cotensor J A) (ρ_ J) _ _ (cocone_left _) (cocone_right _)

/-- Restriction to the summit recovers the target projection. -/
theorem coconeIso_right :
    (coconeIso K J A).hom ≫
      (K.cotensor (fatJoin J (𝟙_ SSet.{v})) A).restrict (unit A) (fatJoinInr J (𝟙_ SSet.{v})) =
        commaP1 K (𝟙 _) (K.cotensor J A).diagonal :=
  comparison_right K (K.cotensor J A) (unit A) (K.cotensor J A) (ρ_ J) _ _ (cocone_left _) (cocone_right _)

/-- On the cylinder, the cocone is the actual transposed simplicial arrow. -/
theorem coconeIso_cylinder :
    fatJoinCylinder J (𝟙_ SSet.{v}) ≫
        (K.cotensor (fatJoin J (𝟙_ SSet.{v})) A).homEquiv _ (coconeIso K J A).hom =
      (ρ_ J).hom ▷ Δ[1] ≫ uncurry
        ((K.cotensor Δ[1] (K.cotensor J A).obj).homEquiv _
          (commaToInterval K (𝟙 _) (K.cotensor J A).diagonal) ≫ ((K.cotensor J A).homIso _).hom) := by
  erw [coconeIso, comparison_eval, family, glue, fatJoin.cylinder_desc,
    commaHomEquiv_apply_arrow, Category.id_comp]
  rfl

/-- Simultaneous naturality in the diagram shape and the target. -/
theorem coconeIso_naturality {J J' : SSet.{v}} {A : D} (a : A ⟶ B) (j : J' ⟶ J) :
    let p := (K.cotensor J A).restrict (K.cotensor J' A) j ≫ (K.cotensor J' A).postcompose (K.cotensor J' B) a
    commaMap K (𝟙 _) (K.cotensor J A).diagonal (𝟙 _) (K.cotensor J' B).diagonal
        a p p (diagonal_naturality K a j) (by simp) ≫ (coconeIso K J' B).hom =
      (coconeIso K J A).hom ≫
        ((K.cotensor (fatJoin J (𝟙_ SSet.{v})) A).restrict (K.cotensor (fatJoin J' (𝟙_ SSet.{v})) A)
          (fatJoin.map j (𝟙 _)) ≫ (K.cotensor (fatJoin J' (𝟙_ SSet.{v})) A).postcompose
            (K.cotensor (fatJoin J' (𝟙_ SSet.{v})) B) a) := by
  exact naturality K (K.cotensor J A) (unit A) (K.cotensor J A)
    (K.cotensor J' B) (unit B) (K.cotensor J' B) (ρ_ J) (ρ_ J') a j j (𝟙 _)
    _ a _ _ _ _ (cocone_left _) (cocone_right _) (cocone_left _) (cocone_right _)
    (by simp) rfl (unit_change K a).symm (diagonal_naturality K a j) (by simp)

end FatJoinCones

end

end LeanFormalizations.InfinityCosmos
