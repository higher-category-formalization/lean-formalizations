module

public import LeanFormalizations.InfinityCosmos.SimplicialCotensorMaps
public import RiehlVerity.InfinityCosmos.CosmologicalHomotopyTwoCategory

/-!
# Cotensors as enriched and strict 2-functors

Riehl–Verity, *Elements of ∞-Category Theory*, (1.2.7), Proposition
2.1.7(iii) and the identities used in Theorem 2.4.2, diagram (2.4.3).
A choice of cotensors by a fixed weight determines an enriched functor.
The diagonal commutes with the resulting strict 2-functor on arrows
and on 2-cells, in particular on the transported unit and counit.

The 2-cell proof extends the edge calculation in this project's
[`postcomposition_map`](https://github.com/higher-category-formalization/lean-formalizations/blob/309f342ff8822edbc969eefbce264c323e645ad8/LeanFormalizations/InfinityCosmos/HomotopyTwoCategoryEquivalence.lean#L74-L99)
to arbitrary paths. Its endpoint calculation follows
[`mapHom_hComp`](https://github.com/higher-category-formalization/lean-formalizations/blob/309f342ff8822edbc969eefbce264c323e645ad8/LeanFormalizations/InfinityCosmos/CosmologicalHomotopyTwoCategory.lean#L129-L144),
which adapts Mathlib's
[horizontal composition](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/CatEnriched.lean#L247-L313)
by Mario Carneiro and Emily Riehl (copyright (c) 2025 Mario Carneiro).
We also use Mathlib's
[enriched category laws](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Enriched/Basic.lean#L72-L105)
by Kim Morrison (copyright (c) 2021 Kim Morrison),
[enriched whiskering](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Enriched/Ordinary/Basic.lean#L67-L116)
by Joël Riou (copyright (c) 2024 Joël Riou),
[homotopy category induction](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/HomotopyCat.lean#L569-L604)
by Mario Carneiro, Emily Riehl and Joël Riou (copyright (c) 2024 Mario Carneiro and Emily Riehl),
[monoidal homotopy category functor](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/HoFunctorMonoidal.lean#L143-L176)
by Joël Riou (copyright (c) 2025 Joël Riou), and
[transport of adjunctions](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Adjunction/Basic.lean#L374-L401)
by Yuma Mizuno and Fernando Chu (copyright (c) 2023 Yuma Mizuno).
All rights reserved. Mathlib and adapted portions are licensed under
Apache-2.0 (see `LICENSES/Mathlib-Apache-2.0.txt`).
Original contributions are licensed under MIT OR Apache-2.0.
-/

@[expose] public section

open CategoryTheory Enriched SimplicialCategory
open CartesianMonoidalCategory (toUnit isTerminalTensorUnit)
open scoped Simplicial

universe v u

namespace LeanFormalizations.InfinityCosmos.SimplicialCotensor

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
variable {J : SSet.{v}} {A B D X : C}

section

open MonoidalCategory MonoidalClosed

/-- Evaluate a parameter of the source cotensor, compose with a simplex of
the hom, and transpose into the target cotensor. -/
def mapHom (T : SimplicialCotensor J A) (U : SimplicialCotensor J B) :
    sHom A B ⟶ sHom T.obj U.obj :=
  curry (T.eval ▷ sHom A B ≫ sHomComp T.obj A B) ≫ (U.homIso T.obj).inv

/-- The defining evaluation equation of the enriched hom action. -/
theorem uncurry_mapHom (T : SimplicialCotensor J A) (U : SimplicialCotensor J B) :
    uncurry (T.mapHom U ≫ (U.homIso T.obj).hom) = T.eval ▷ sHom A B ≫ sHomComp T.obj A B := by
  rw [mapHom, Category.assoc, Iso.inv_hom_id, Category.comp_id, uncurry_curry]

/-- Uncurrying the cotensor comparison evaluates after composing in the simplicial hom. -/
theorem uncurry_homIso (U : SimplicialCotensor J B)
    {W : SSet.{v}} (p : W ⟶ sHom X U.obj) :
    uncurry (p ≫ (U.homIso X).hom) =
      J ◁ p ≫ (β_ J (sHom X U.obj)).hom ≫ sHom X U.obj ◁ U.eval ≫ sHomComp X U.obj B := by
  change uncurry (p ≫ cotensorComparison U.eval X) = _
  rw [uncurry_natural_left, cotensorComparison, uncurry_curry]

/-- Two maps into the cotensored hom agree if their evaluations agree in every degree. -/
theorem eval_ext (U : SimplicialCotensor J B)
    {W : SSet.{v}} {p q : W ⟶ sHom X U.obj}
    (h : ∀ (n : SimplexCategoryᵒᵖ) (w : W.obj n) (j : J.obj n),
      (sHomComp X U.obj B).app n (p.app n w, U.eval.app n j) =
        (sHomComp X U.obj B).app n (q.app n w, U.eval.app n j)) :
    p = q := by
  apply (cancel_mono (U.homIso X).hom).mp
  apply uncurry_injective
  rw [uncurry_homIso, uncurry_homIso]
  ext n x
  exact h n x.2 x.1

/-- Evaluation of a mapped simplex in any dimension. -/
theorem eval_mapHom (T : SimplicialCotensor J A) (U : SimplicialCotensor J B)
    (n : SimplexCategoryᵒᵖ) (a : (sHom A B).obj n) (j : J.obj n) :
    (sHomComp T.obj U.obj B).app n ((T.mapHom U).app n a, U.eval.app n j) =
      (sHomComp T.obj A B).app n (T.eval.app n j, a) := by
  have e := T.uncurry_mapHom U
  rw [uncurry_homIso] at e
  exact congrArg (fun p ↦ p.app n (j, a)) e

/-- Enriched composition of three simplices in the same degree is associative. -/
theorem assoc_app {n : SimplexCategoryᵒᵖ}
    (a : (sHom X A).obj n) (b : (sHom A B).obj n) (d : (sHom B D).obj n) :
    (sHomComp X B D).app n ((sHomComp X A B).app n (a, b), d) =
      (sHomComp X A D).app n (a, (sHomComp A B D).app n (b, d)) :=
  congrArg (fun p ↦ p.app n (a, b, d)) (e_assoc SSet.{v} X A B D)

/-- The enriched action on a vertex agrees with ordinary postcomposition. -/
theorem vertex_mapHom (T : SimplicialCotensor J A) (U : SimplicialCotensor J B) (f : A ⟶ B) :
    eHomEquiv SSet.{v} f ≫ T.mapHom U = eHomEquiv SSet.{v} (T.postcompose U f) := by
  apply eval_ext U
  intro n w j
  change (sHomComp T.obj U.obj B).app n ((T.mapHom U).app n _, _) = _
  rw [eval_mapHom]
  exact congrArg (fun p ↦ p.app n j) (T.eval_postcompose U f).symm

theorem mapHom_id (T : SimplicialCotensor J A) :
    eId SSet.{v} A ≫ T.mapHom T = eId SSet.{v} T.obj := by
  simpa only [eHomEquiv_id, postcompose_id] using T.vertex_mapHom T (𝟙 A)

theorem mapHom_comp (T : SimplicialCotensor J A) (U : SimplicialCotensor J B)
    (V : SimplicialCotensor J D) :
    sHomComp A B D ≫ T.mapHom V =
      (T.mapHom U ⊗ₘ U.mapHom V) ≫ sHomComp T.obj U.obj V.obj := by
  apply eval_ext V
  intro n w j
  rcases w with ⟨a, b⟩
  change (sHomComp T.obj V.obj D).app n
      ((T.mapHom V).app n ((sHomComp A B D).app n (a, b)), V.eval.app n j) =
    (sHomComp T.obj V.obj D).app n ((sHomComp T.obj U.obj V.obj).app n
      ((T.mapHom U).app n a, (U.mapHom V).app n b), V.eval.app n j)
  rw [eval_mapHom, assoc_app, eval_mapHom,
    ← assoc_app ((T.mapHom U).app n a) (U.eval.app n j) b, eval_mapHom, assoc_app]

/-- The constant family, obtained by restricting the canonical unit cotensor. -/
def diagonal (T : SimplicialCotensor J A) : A ⟶ T.obj :=
  (unit A).restrict T (toUnit J)

/-- Equivalently, restrict along the unique weight map to Δ[0] and
the canonical identification of Δ[0] with the monoidal unit. -/
theorem diagonal_eq_restrict (T : SimplicialCotensor J A) :
    T.diagonal = (unit A).restrict T (SSet.stdSimplex.isTerminalObj₀.from J ≫ toUnit _) :=
  congrArg ((unit A).restrict T) (isTerminalTensorUnit.hom_ext _ _)

@[reassoc] theorem eval_diagonal (T : SimplicialCotensor J A) :
    T.eval ≫ eHomWhiskerRight SSet.{v} T.diagonal A = toUnit J ≫ eId SSet.{v} A :=
  (unit A).eval_restrict T (toUnit J)

theorem diagonal_naturality (T : SimplicialCotensor J A) (U : SimplicialCotensor J B)
    (f : A ⟶ B) : T.diagonal ≫ T.postcompose U f = f ≫ U.diagonal := by
  apply (U.homEquiv A).injective
  rw [homEquiv_apply, homEquiv_apply, eHomWhiskerRight_comp, eHomWhiskerRight_comp,
    eval_postcompose_assoc, eHom_whisker_exchange, eval_diagonal_assoc, eval_diagonal_assoc]
  congr 1
  ext n x
  exact (congrArg (fun p ↦ p.app n ((eHomEquiv SSet.{v} f).app n x))
    (e_id_comp SSet.{v} A B)).trans (congrArg (fun p ↦ p.app n ((eHomEquiv SSet.{v} f).app n x))
      (e_comp_id SSet.{v} A B)).symm

/-- Diagonal naturality on the entire simplicial hom. -/
theorem diagonal_enriched (T : SimplicialCotensor J A) (U : SimplicialCotensor J B) :
    T.mapHom U ≫ eHomWhiskerRight SSet.{v} T.diagonal U.obj =
      eHomWhiskerLeft SSet.{v} A U.diagonal := by
  apply eval_ext U
  intro n a j
  change (sHomComp A U.obj B).app n ((sHomComp A T.obj U.obj).app n
      ((eHomEquiv SSet.{v} T.diagonal).app n PUnit.unit, (T.mapHom U).app n a), U.eval.app n j) =
    (sHomComp A U.obj B).app n ((sHomComp A B U.obj).app n
      (a, (eHomEquiv SSet.{v} U.diagonal).app n PUnit.unit), U.eval.app n j)
  have e (Z : C) (V : SimplicialCotensor J Z) :
      (sHomComp Z V.obj Z).app n
        ((eHomEquiv SSet.{v} V.diagonal).app n PUnit.unit, V.eval.app n j) =
        (eId SSet.{v} Z).app n PUnit.unit :=
    congrArg (fun p ↦ p.app n j) V.eval_diagonal
  rw [assoc_app, eval_mapHom, assoc_app a, ← assoc_app, e A T, e B U]
  exact (congrArg (fun p ↦ p.app n a) (e_id_comp SSet.{v} A B)).trans
    (congrArg (fun p ↦ p.app n a) (e_comp_id SSet.{v} A B)).symm

end

variable (T : ∀ A : C, SimplicialCotensor J A)

/-- The enriched endofunctor of cotensoring by a fixed simplicial set. -/
def enriched : EnrichedFunctor SSet.{v} C C where
  obj A := (T A).obj
  map A B := (T A).mapHom (T B)
  map_id A := (T A).mapHom_id
  map_comp A B D := (T A).mapHom_comp (T B) (T D)

theorem enriched_map (f : A ⟶ B) :
    (underlyingFunctor (enriched T)).map f = (T A).postcompose (T B) f := by
  exact (eHomEquiv SSet.{v}).symm_apply_eq.mpr ((T A).vertex_mapHom (T B) f)

open HomotopyTwoCategory

/-- The strict action on the native homotopy 2-category. -/
def action : StrictPseudofunctor (HomotopyTwoCategory C) (HomotopyTwoCategory C) :=
  mapEnriched (enriched T)

theorem action_obj (A : C) : (action T).obj (of A) = of (T A).obj := rfl

theorem action_map (f : A ⟶ B) :
    (action T).map (ofHom f) = ofHom ((T A).postcompose (T B) f) :=
  enriched_map T f

theorem action_map₂ {f g : of A ⟶ of B} (α : f ⟶ g) :
    twoCellEquiv (X := (T A).obj) (Y := (T B).obj) ((action T).map₂ α) =
      eqToHom (homFunctor_obj_map (enriched T) f) ≫
        (SSet.mapHomotopyCategory ((T A).mapHom (T B))).map (twoCellEquiv α) ≫
          eqToHom (homFunctor_obj_map (enriched T) g).symm := rfl

/-- A 2-cell represented by an edge is sent to the image of that edge
under the simplicial hom map, with the vertices identified. -/
theorem action_map₂_edge {f g : of A ⟶ of B} (α : f ⟶ g)
    (e : (sHom A B).Edge (homEquiv' A B f) (homEquiv' A B g))
    (he : SSet.HomotopyCategory.homMk e = twoCellEquiv α) :
    twoCellEquiv (X := (T A).obj) (Y := (T B).obj) ((action T).map₂ α) =
      eqToHom (homFunctor_obj_map (enriched T) f) ≫
        SSet.HomotopyCategory.homMk (e.map ((T A).mapHom (T B))) ≫
          eqToHom (homFunctor_obj_map (enriched T) g).symm := by
  rw [action_map₂, ← he]
  rfl

/-- The diagonal square on 1-cells of the homotopy 2-category. -/
theorem diagonal_map (f : of A ⟶ of B) :
    ofHom (T A).diagonal ≫ (action T).map f = f ≫ ofHom (T B).diagonal := by
  change (T A).diagonal ≫ (underlyingFunctor (enriched T)).map (show A ⟶ B from f) =
    (show A ⟶ B from f) ≫ (T B).diagonal
  rw [enriched_map]
  exact (T A).diagonal_naturality (T B) f

open scoped Bicategory

variable {f : of A ⟶ of B} {g : of B ⟶ of A}

/-- Elements 2.1.7(iii). Cotensor the given adjunction. -/
def adjunction (a : Bicategory.Adjunction f g) :
    Bicategory.Adjunction ((action T).map f) ((action T).map g) :=
  (action T).mapAdjunction a

theorem adjunction_unit (a : Bicategory.Adjunction f g) :
    (adjunction T a).unit = eqToHom ((action T).map_id (of A)).symm ≫
      (action T).map₂ a.unit ≫ eqToHom ((action T).map_comp f g) :=
  (action T).mapAdjunction_unit' a

theorem adjunction_counit (a : Bicategory.Adjunction f g) :
    (adjunction T a).counit = eqToHom ((action T).map_comp g f).symm ≫
      (action T).map₂ a.counit ≫ eqToHom ((action T).map_id (of B)) :=
  (action T).mapAdjunction_counit' a

-- Compare the two routes in the Cat-enrichment first. This avoids
-- choosing one edge for every 2-cell, which would need extra hypotheses.
private abbrev baseObj (A : C) : CatEnriched (TransportEnrichment SSet.hoFunctor.{v} C) := A

private abbrev baseDiagonal (A : C) : baseObj.{v, u} A ⟶ baseObj.{v, u} (T A).obj :=
  CatEnrichedOrdinary.homEquiv (ofHom (T A).diagonal)

private abbrev baseAction (A B : C) :
    (baseObj.{v, u} A ⟶ baseObj.{v, u} B) ⥤ (baseObj.{v, u} (T A).obj ⟶ baseObj.{v, u} (T B).obj) :=
  SSet.mapHomotopyCategory ((T A).mapHom (T B))

private theorem base_diagonal_obj (x : (sHom A B).HomotopyCategory) :
    baseDiagonal T A ≫ (baseAction T A B).obj x = (show baseObj.{v, u} A ⟶ baseObj.{v, u} B from x) ≫
      baseDiagonal T B :=
  congrArg (fun p : sHom A B ⟶ sHom A (T B).obj ↦
    SSet.HomotopyCategory.mk (X := sHom A (T B).obj)
      (p.app (Opposite.op ⦋0⦌) (SSet.HomotopyCategory.objEquiv x)))
    ((T A).diagonal_enriched (T B))

private theorem base_diagonal_map {x y : (sHom A B).HomotopyCategory} (a : x ⟶ y) :
    HEq (baseDiagonal T A ◁ (baseAction T A B).map a)
      (Bicategory.whiskerRight (a := baseObj.{v, u} A) (b := baseObj.{v, u} B) a (baseDiagonal T B)) := by
  induction a using SSet.HomotopyCategory.hom_rec with
  | homMk e =>
    -- Horizontal composition pairs the mapped edge with the degenerate
    -- edge at the diagonal. The simplicial square identifies the two pairs
    -- after composition, by naturality along the degeneracy.
    let d := (SSet.Edge.id (homEquiv' A (T A).obj (T A).diagonal)).toTruncated
    let d' := (SSet.Edge.id (homEquiv' B (T B).obj (T B).diagonal)).toTruncated
    let k := (d.tensor (e.map ((T A).mapHom (T B))).toTruncated).map
      ((SSet.truncation 2).map (sHomComp A (T A).obj (T B).obj))
    let l := (e.toTruncated.tensor d').map ((SSet.truncation 2).map (sHomComp A B (T B).obj))
    have h : k.edge = l.edge := by
      have hσ (X : C) := NatTrans.naturality_apply (eHomEquiv SSet.{v} (T X).diagonal)
        (SimplexCategory.σ (0 : Fin 1)).op PUnit.unit
      have h := congrArg (fun p ↦ p.app (Opposite.op ⦋1⦌) e.edge)
        ((T A).diagonal_enriched (T B))
      exact ((congrArg (fun p ↦ (sHomComp A (T A).obj (T B).obj).app (Opposite.op ⦋1⦌)
        (p, ((T A).mapHom (T B)).app (Opposite.op ⦋1⦌) e.edge)) (hσ A).symm).trans h).trans
          (congrArg (fun p ↦ (sHomComp A B (T B).obj).app (Opposite.op ⦋1⦌) (e.edge, p)) (hσ B))
    exact congr_arg_heq (·.hom) (SSet.Truncated.HomotopyCategory.congr_arrowMk_homMk k l h)
  | comp a b ha hb =>
    erw [Functor.map_comp, Bicategory.whiskerLeft_comp, Bicategory.comp_whiskerRight]
    exact heq_comp (base_diagonal_obj T _) (base_diagonal_obj T _) (base_diagonal_obj T _) ha hb

private theorem whisker_cast {K : Type*} [Bicategory K] {X Y Z : K}
    (k : X ⟶ Y) {p q p' q' : Y ⟶ Z} (e : p = p') (e' : q' = q) (a : p' ⟶ q') :
    HEq (k ◁ (eqToHom e ≫ a ≫ eqToHom e')) (k ◁ a) := by
  cases e
  cases e'
  simp

open CatEnrichedOrdinary in
set_option backward.isDefEq.respectTransparency false in
/-- The 2-cell square for the diagonal, with both endpoint transports. -/
theorem diagonal_map₂ {l r : of A ⟶ of B} (α : l ⟶ r) :
    ofHom (T A).diagonal ◁ (action T).map₂ α = eqToHom (diagonal_map T l) ≫
      α ▷ ofHom (T B).diagonal ≫ eqToHom (diagonal_map T r).symm := by
  change hComp (𝟙 (ofHom (T A).diagonal)) ((action T).map₂ α) = eqToHom _ ≫
    hComp α (𝟙 (ofHom (T B).diagonal)) ≫ eqToHom _
  have ha : Hom.base ((action T).map₂ α) = eqToHom (homFunctor_obj_map (enriched T) l) ≫
      (baseAction T A B).map (twoCellEquiv α) ≫
        eqToHom (homFunctor_obj_map (enriched T) r).symm := rfl
  apply Hom.ext
  simp only [Hom.base_comp, Hom.base_eqToHom, hComp, base_mk, ha, Hom.base_id,
    ← heq_eq_eq, heq_eqToHom_comp_iff, heq_comp_eqToHom_iff,
    eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  exact (whisker_cast (baseDiagonal T A) (homFunctor_obj_map (enriched T) l)
    (homFunctor_obj_map (enriched T) r).symm ((baseAction T A B).map (twoCellEquiv α))).trans
      (base_diagonal_map T (twoCellEquiv α))

/-- The counit used in Elements (2.4.3) commutes with the diagonal. -/
theorem diagonal_counit (a : Bicategory.Adjunction f g) :
    ofHom (T B).diagonal ◁ (adjunction T a).counit =
      eqToHom ((congrArg (ofHom (T B).diagonal ≫ ·) ((action T).map_comp g f).symm).trans
        (diagonal_map T (g ≫ f))) ≫
      a.counit ▷ ofHom (T B).diagonal ≫
      eqToHom ((diagonal_map T (𝟙 (of B))).symm.trans
        (congrArg (ofHom (T B).diagonal ≫ ·) ((action T).map_id (of B)))) := by
  rw [adjunction_counit]
  apply (conj_eqToHom_iff_heq' _ _ _ _).mpr
  exact (whisker_cast (ofHom (T B).diagonal) ((action T).map_comp g f).symm
    ((action T).map_id (of B)) ((action T).map₂ a.counit)).trans
      ((conj_eqToHom_iff_heq' _ _ _ _).mp (diagonal_map₂ T a.counit))

/-- The corresponding diagonal formula for the cotensored unit. -/
theorem diagonal_unit (a : Bicategory.Adjunction f g) :
    ofHom (T A).diagonal ◁ (adjunction T a).unit =
      eqToHom ((congrArg (ofHom (T A).diagonal ≫ ·) ((action T).map_id (of A)).symm).trans
        (diagonal_map T (𝟙 (of A)))) ≫
      a.unit ▷ ofHom (T A).diagonal ≫
      eqToHom ((diagonal_map T (f ≫ g)).symm.trans
        (congrArg (ofHom (T A).diagonal ≫ ·) ((action T).map_comp f g))) := by
  rw [adjunction_unit]
  apply (conj_eqToHom_iff_heq' _ _ _ _).mpr
  exact (whisker_cast (ofHom (T A).diagonal) ((action T).map_id (of A)).symm
    ((action T).map_comp f g) ((action T).map₂ a.unit)).trans
      ((conj_eqToHom_iff_heq' _ _ _ _).mp (diagonal_map₂ T a.unit))

end

end LeanFormalizations.InfinityCosmos.SimplicialCotensor
