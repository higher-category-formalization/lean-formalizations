module

public import RiehlVerity.InfinityCosmos.SimplicialExponential

import RiehlVerity.InfinityCosmos.SimplicialCotensorAction

/-!
# Simplicial action on internal exponentials

Riehl–Verity, *Elements of ∞-Category Theory*, Definition 1.2.23.
Transposing the composite with evaluation gives the action on any two
supplied exponential objects. The exponent varies contravariantly and
the target varies covariantly, including on positive-degree simplices.

The calculation uses Mathlib's
[enriched category laws](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Enriched/Basic.lean#L72-L105)
by Kim Morrison (copyright (c) 2021 Kim Morrison),
[enriched ordinary whiskering](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Enriched/Ordinary/Basic.lean#L48-L116)
by Joël Riou (copyright (c) 2024 Joël Riou), and
[cartesian product projections and lifts](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Monoidal/Cartesian/Basic.lean#L293-L320)
by Kim Morrison, Simon Hudon, Adam Topaz and Robin Carlier
(copyright (c) 2019 Kim Morrison and Adam Topaz).
All rights reserved. Mathlib and adapted portions are licensed under
Apache-2.0 (see `LICENSES/Mathlib-Apache-2.0.txt`).
Original contributions are licensed under MIT OR Apache-2.0.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Enriched SimplicialCategory MonoidalCategory
open CartesianMonoidalCategory (lift fst snd)

universe v u

namespace LeanFormalizations.InfinityCosmos.SimplicialExponential

open SimplicialBinaryProduct
open SimplicialCotensor (assoc_app)

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] [HasBinaryProducts C]
variable {K : InfinityCosmos C} {B B' B'' D D' D'' X : C}
variable (T : SimplicialExponential K B D) (U : SimplicialExponential K B' D')
variable (V : SimplicialExponential K B'' D'')

/-- Compose the variation in the exponent with evaluation and the
variation in the target, then transpose into the selected power. -/
def actionHom : sHom B' B ⊗ sHom D D' ⟶ sHom T.obj U.obj :=
  ((fixedLeft K T.obj).map B' B ≫ eHomWhiskerLeft SSet.{v} (T.obj ⨯ B') T.eval) ▷ sHom D D' ≫
    sHomComp (T.obj ⨯ B') D D' ≫ (U.homIso T.obj).inv

/-- The defining evaluation equation as a map of simplicial sets. -/
theorem actionHom_evaluate :
    T.actionHom U ≫ (U.homIso T.obj).hom =
      ((fixedLeft K T.obj).map B' B ≫ eHomWhiskerLeft SSet.{v} (T.obj ⨯ B') T.eval) ▷ sHom D D' ≫
        sHomComp (T.obj ⨯ B') D D' := by
  simp only [actionHom, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- The evaluation equation on a pair of simplices of any common degree. -/
theorem actionHom_evaluate_app (n : SimplexCategoryᵒᵖ)
    (a : (sHom B' B).obj n) (b : (sHom D D').obj n) :
    (U.homIso T.obj).hom.app n ((T.actionHom U).app n (a, b)) =
      (sHomComp (T.obj ⨯ B') D D').app n
        ((eHomWhiskerLeft SSet.{v} (T.obj ⨯ B') T.eval).app n
          (((fixedLeft K T.obj).map B' B).app n a), b) :=
  congrArg (fun f ↦ f.app n (a, b)) (T.actionHom_evaluate U)

omit [HasBinaryProducts C] in
private theorem post_comp_app {A E F G : C} {n : SimplexCategoryᵒᵖ}
    (e : F ⟶ G) (a : (sHom A E).obj n) (b : (sHom E F).obj n) :
    (eHomWhiskerLeft SSet.{v} A e).app n ((sHomComp A E F).app n (a, b)) =
      (sHomComp A E G).app n (a, (eHomWhiskerLeft SSet.{v} E e).app n b) :=
  congrArg (fun f ↦ f.app n (a, b)) (eComp_eHomWhiskerLeft SSet.{v} A E e)

omit [HasBinaryProducts C] in
private theorem id_comp_app {A E : C} {n : SimplexCategoryᵒᵖ} (a : (sHom A E).obj n) :
    (sHomComp A A E).app n ((eId SSet.{v} A).app n PUnit.unit, a) = a :=
  congrArg (fun f ↦ f.app n a) (e_id_comp SSet.{v} A E)

omit [HasBinaryProducts C] in
private theorem comp_id_app {A E : C} {n : SimplexCategoryᵒᵖ} (a : (sHom A E).obj n) :
    (sHomComp A E E).app n (a, (eId SSet.{v} E).app n PUnit.unit) = a :=
  congrArg (fun f ↦ f.app n a) (e_comp_id SSet.{v} A E)

private theorem product_interchange_app (K : InfinityCosmos C) {A E B B' : C}
    {n : SimplexCategoryᵒᵖ} (p : (sHom A E).obj n) (a : (sHom B' B).obj n) :
    (sHomComp (A ⨯ B') (E ⨯ B') (E ⨯ B)).app n
        (((fixedRight K B').map A E).app n p, ((fixedLeft K E).map B' B).app n a) =
      (sHomComp (A ⨯ B') (A ⨯ B) (E ⨯ B)).app n
        (((fixedLeft K A).map B' B).app n a, ((fixedRight K B).map A E).app n p) := by
  have e₁ := mapHom_comp_app K n p ((eId SSet.{v} B').app n PUnit.unit)
    ((eId SSet.{v} E).app n PUnit.unit) a
  have e₂ := mapHom_comp_app K n ((eId SSet.{v} A).app n PUnit.unit) a p
    ((eId SSet.{v} B).app n PUnit.unit)
  rw [comp_id_app, id_comp_app] at e₁
  rw [id_comp_app, comp_id_app] at e₂
  exact e₁.symm.trans e₂

/-- Evaluating after the action is precomposition in the exponent and
postcomposition in the target. The parameter map and both variations
can all be simplices of the same arbitrary degree. -/
theorem actionHom_naturality_app (n : SimplexCategoryᵒᵖ)
    (p : (sHom X T.obj).obj n) (a : (sHom B' B).obj n) (b : (sHom D D').obj n) :
    (U.homIso X).hom.app n ((sHomComp X T.obj U.obj).app n (p, (T.actionHom U).app n (a, b))) =
      (sHomComp (X ⨯ B') D D').app n
        ((sHomComp (X ⨯ B') (X ⨯ B) D).app n
          (((fixedLeft K X).map B' B).app n a, (T.homIso X).hom.app n p), b) := by
  have e := congrArg (fun f ↦ f.app n (p, (T.actionHom U).app n (a, b)))
    (U.homIso_naturality (Y := X) (X := T.obj))
  change _ = (sHomComp (X ⨯ B') (T.obj ⨯ B') D').app n
    (((fixedRight K B').map X T.obj).app n p,
      (U.homIso T.obj).hom.app n ((T.actionHom U).app n (a, b))) at e
  refine e.trans ?_
  rw [actionHom_evaluate_app]
  let x : (sHom (X ⨯ B') (T.obj ⨯ B')).obj n := ((fixedRight K B').map X T.obj).app n p
  let y : (sHom (T.obj ⨯ B') (T.obj ⨯ B)).obj n := ((fixedLeft K T.obj).map B' B).app n a
  let z : (sHom (X ⨯ B') (X ⨯ B)).obj n := ((fixedLeft K X).map B' B).app n a
  let t : (sHom (X ⨯ B) (T.obj ⨯ B)).obj n := ((fixedRight K B).map X T.obj).app n p
  have swap : (sHomComp (X ⨯ B') (T.obj ⨯ B') (T.obj ⨯ B)).app n (x, y) =
      (sHomComp (X ⨯ B') (X ⨯ B) (T.obj ⨯ B)).app n (z, t) :=
    product_interchange_app K p a
  change (sHomComp (X ⨯ B') (T.obj ⨯ B') D').app n
      (x, (sHomComp (T.obj ⨯ B') D D').app n
        ((eHomWhiskerLeft SSet.{v} (T.obj ⨯ B') T.eval).app n y, b)) =
    (sHomComp (X ⨯ B') D D').app n
      ((sHomComp (X ⨯ B') (X ⨯ B) D).app n
        (z, (eHomWhiskerLeft SSet.{v} (X ⨯ B) T.eval).app n t), b)
  rw [← assoc_app, ← post_comp_app, swap, post_comp_app]

private theorem homIso_injective_app {S R : SSet.{v}} (i : S ≅ R) (n : SimplexCategoryᵒᵖ) :
    Function.Injective (i.hom.app n) := by
  intro x y h
  have inv (a : S.obj n) : i.inv.app n (i.hom.app n a) = a :=
    congrArg (fun f ↦ f.app n a) i.hom_inv_id
  exact (inv x).symm.trans ((congrArg (i.inv.app n) h).trans (inv y))

omit [HasBinaryProducts C] in
private theorem map_comp_app (F : EnrichedFunctor SSet.{v} C C) {A E G : C}
    {n : SimplexCategoryᵒᵖ} (a : (sHom A E).obj n) (b : (sHom E G).obj n) :
    (F.map A G).app n ((sHomComp A E G).app n (a, b)) =
      (sHomComp (F.obj A) (F.obj E) (F.obj G)).app n ((F.map A E).app n a, (F.map E G).app n b) :=
  congrArg (fun f ↦ f.app n (a, b)) (F.map_comp A E G)

/-- Composition on exponential homs reverses the order in the exponent
and preserves the order in the target. -/
theorem actionHom_comp_app (n : SimplexCategoryᵒᵖ)
    (a : (sHom B' B).obj n) (b : (sHom D D').obj n)
    (a' : (sHom B'' B').obj n) (b' : (sHom D' D'').obj n) :
    (T.actionHom V).app n ((sHomComp B'' B' B).app n (a', a), (sHomComp D D' D'').app n (b, b')) =
      (sHomComp T.obj U.obj V.obj).app n
        ((T.actionHom U).app n (a, b), (U.actionHom V).app n (a', b')) := by
  apply homIso_injective_app (V.homIso T.obj) n
  rw [actionHom_evaluate_app, actionHom_naturality_app, actionHom_evaluate_app, map_comp_app]
  let x : (sHom (T.obj ⨯ B'') (T.obj ⨯ B')).obj n := ((fixedLeft K T.obj).map B'' B').app n a'
  let y : (sHom (T.obj ⨯ B') (T.obj ⨯ B)).obj n := ((fixedLeft K T.obj).map B' B).app n a
  change (sHomComp (T.obj ⨯ B'') D D'').app n
      ((eHomWhiskerLeft SSet.{v} (T.obj ⨯ B'') T.eval).app n
        ((sHomComp (T.obj ⨯ B'') (T.obj ⨯ B') (T.obj ⨯ B)).app n (x, y)),
        (sHomComp D D' D'').app n (b, b')) =
    (sHomComp (T.obj ⨯ B'') D' D'').app n
      ((sHomComp (T.obj ⨯ B'') (T.obj ⨯ B') D').app n
        (x, (sHomComp (T.obj ⨯ B') D D').app n
          ((eHomWhiskerLeft SSet.{v} (T.obj ⨯ B') T.eval).app n y, b)), b')
  rw [post_comp_app]
  simp only [assoc_app]

/-- The joint composition law as an equality of simplicial maps. The
symmetry puts the two exponent homs in their composition order. -/
theorem actionHom_comp :
    lift ((β_ _ _).hom ≫ (fst _ _ ⊗ₘ fst _ _) ≫ sHomComp B'' B' B)
        ((snd _ _ ⊗ₘ snd _ _) ≫ sHomComp D D' D'') ≫ T.actionHom V =
      (T.actionHom U ⊗ₘ U.actionHom V) ≫ sHomComp T.obj U.obj V.obj := by
  ext n q
  rcases q with ⟨⟨a, b⟩, ⟨a', b'⟩⟩
  exact T.actionHom_comp_app U V n a b a' b'

/-- The ordinary exponential action is the transpose of the actual
product map followed by evaluation and the target map. -/
def action (a : B' ⟶ B) (b : D ⟶ D') : T.obj ⟶ U.obj :=
  (U.homEquiv T.obj).symm (prod.map (𝟙 T.obj) a ≫ T.eval ≫ b)

/-- The ordinary action satisfies the defining evaluation equation. -/
theorem action_evaluate (a : B' ⟶ B) (b : D ⟶ D') :
    prod.map (T.action U a b) (𝟙 B') ≫ U.eval = prod.map (𝟙 T.obj) a ≫ T.eval ≫ b :=
  (U.eq_homEquiv_symm_iff _ _).mp rfl

omit [HasBinaryProducts C] in
private theorem vertex_post {A E G : C} (f : A ⟶ E) (g : E ⟶ G) :
    eHomEquiv SSet.{v} f ≫ eHomWhiskerLeft SSet.{v} A g = eHomEquiv SSet.{v} (f ≫ g) := by
  rw [eHomWhiskerLeft, eHomEquiv_comp, unitors_inv_equal, rightUnitor_inv_comp_tensorHom_assoc]

omit [HasBinaryProducts C] in
private theorem vertex_comp {A E G : C} (f : A ⟶ E) (g : E ⟶ G) :
    lift (eHomEquiv SSet.{v} f) (eHomEquiv SSet.{v} g) ≫ sHomComp A E G =
      eHomEquiv SSet.{v} (f ≫ g) := by
  rw [eHomEquiv_comp]
  rfl

private theorem vertex_homIso (f : X ⟶ T.obj) :
    eHomEquiv SSet.{v} f ≫ (T.homIso X).hom = eHomEquiv SSet.{v} (T.homEquiv X f) := by
  change _ = eHomEquiv SSet.{v} ((eHomEquiv SSet.{v}).symm
    (𝟙 _ ≫ eHomEquiv SSet.{v} f ≫ (T.homIso X).hom))
  rw [Equiv.apply_symm_apply, Category.id_comp]

/-- On vertices the joint simplicial action agrees with ordinary transposition. -/
theorem vertex_actionHom (a : B' ⟶ B) (b : D ⟶ D') :
    lift (eHomEquiv SSet.{v} a) (eHomEquiv SSet.{v} b) ≫ T.actionHom U =
      eHomEquiv SSet.{v} (T.action U a b) := by
  apply (cancel_mono (U.homIso T.obj).hom).mp
  rw [Category.assoc, actionHom_evaluate, vertex_homIso]
  let F : sHom B' B ⟶ sHom (T.obj ⨯ B') (T.obj ⨯ B) := (fixedLeft K T.obj).map B' B
  have e : eHomEquiv SSet.{v} a ≫ F = eHomEquiv SSet.{v} (prod.map (𝟙 T.obj) a) := by
    have h := congrArg (eHomEquiv SSet.{v}) (fixedLeft_map K T.obj a)
    exact ((eHomEquiv SSet.{v}).apply_symm_apply _).symm.trans h
  change lift (eHomEquiv SSet.{v} a) (eHomEquiv SSet.{v} b) ≫
    (F ≫ eHomWhiskerLeft SSet.{v} (T.obj ⨯ B') T.eval) ▷ sHom D D' ≫
      sHomComp (T.obj ⨯ B') D D' = _
  rw [← Category.assoc, CartesianMonoidalCategory.lift_whiskerRight, ← Category.assoc,
    e, vertex_post, vertex_comp, Category.assoc, action, Equiv.apply_symm_apply]

/-- The joint action on a chosen power sends the two enriched identities
to its enriched identity. -/
theorem actionHom_id :
    lift (eId SSet.{v} B) (eId SSet.{v} D) ≫ T.actionHom T = eId SSet.{v} T.obj := by
  have h : T.action T (𝟙 B) (𝟙 D) = 𝟙 T.obj := by
    apply ((T.eq_homEquiv_symm_iff _ _).mpr ?_).symm
    simp only [prod.map_id_id, Category.id_comp, Category.comp_id]
  rw [← eHomEquiv_id, ← eHomEquiv_id, vertex_actionHom, h, eHomEquiv_id]

end

end LeanFormalizations.InfinityCosmos.SimplicialExponential
