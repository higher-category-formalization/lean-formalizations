module

public import RiehlVerity.InfinityCosmos.DiagramRestriction
public import Mathlib.CategoryTheory.Enriched.Opposite

/-!
# Cotensor restriction as an enriched and strict 2-functor

Riehl–Verity, *Elements of ∞-Category Theory*, proof of Proposition 2.4.6.
A fixed object with chosen cotensors by all simplicial sets defines an
enriched functor from the enriched opposite of simplicial sets. On the
native homotopy 2-category, its local action maps a 2-cell in the direction
of the original edge of weight maps.

The construction uses Mathlib's
[enriched ordinary opposite](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Enriched/Opposite.lean#L125-L136)
by Daniel Carranza (copyright (c) 2024 Daniel Carranza),
[currying in closed monoidal categories](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Monoidal/Closed/Basic.lean#L137-L198)
by Kim Morrison, Bhavik Mehta, Daniel Carranza and Joël Riou
(copyright (c) 2020 Kim Morrison), and the
[pointwise enriched composition of natural transformations](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Functor/FunctorHom.lean#L76-L80)
from the file by Jack McKoen and Joël Riou (copyright (c) 2024 Jack McKoen).
All rights reserved. Mathlib is licensed under Apache-2.0
(see `LICENSES/Mathlib-Apache-2.0.txt`).
Original contributions are licensed under MIT OR Apache-2.0.
-/

@[expose] public section

open CategoryTheory Enriched MonoidalCategory MonoidalClosed SimplicialCategory
open Opposite

universe u v

namespace LeanFormalizations.InfinityCosmos.SimplicialCotensor

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
variable {A : C} {I J L : SSet.{v}}

/-- Evaluate a simplex of maps from `I` to `J`, apply the `J`-cotensor evaluation,
and transpose into the `I`-cotensor. -/
def restrictHom (T : SimplicialCotensor J A) (U : SimplicialCotensor I A) :
    sHom I J ⟶ sHom T.obj U.obj :=
  curry ((ihom.ev I).app J ≫ T.eval) ≫ (U.homIso T.obj).inv

/-- The defining evaluation equation of the hom map for restriction. -/
theorem uncurry_restrictHom (T : SimplicialCotensor J A) (U : SimplicialCotensor I A) :
    uncurry (T.restrictHom U ≫ (U.homIso T.obj).hom) = (ihom.ev I).app J ≫ T.eval := by
  rw [restrictHom, Category.assoc, Iso.inv_hom_id, Category.comp_id, uncurry_curry]
  rfl

/-- Evaluation of a restricted simplex agrees with evaluating the weight map
at the given simplex and then using the original cotensor. -/
theorem eval_restrictHom (T : SimplicialCotensor J A) (U : SimplicialCotensor I A)
    (n : SimplexCategoryᵒᵖ) (a : (sHom I J).obj n) (i : I.obj n) :
    (sHomComp T.obj U.obj A).app n ((T.restrictHom U).app n a, U.eval.app n i) =
      T.eval.app n (((ihom.ev I).app J).app n (i, a)) := by
  have h := T.uncurry_restrictHom U
  rw [uncurry_homIso] at h
  exact congrArg (fun p ↦ p.app n (i, a)) h

/-- On a vertex the hom map agrees with the restriction of the chosen cotensors. -/
theorem vertex_restrictHom (T : SimplicialCotensor J A) (U : SimplicialCotensor I A)
    (k : I ⟶ J) :
    eHomEquiv SSet.{v} k ≫ T.restrictHom U = eHomEquiv SSet.{v} (T.restrict U k) := by
  apply eval_ext U
  intro n w i
  change (sHomComp T.obj U.obj A).app n ((T.restrictHom U).app n _, _) = _
  rw [eval_restrictHom]
  exact congrArg (fun p ↦ p.app n i) (T.eval_restrict U k).symm

/-- The hom map sends the enriched identity to the enriched identity. -/
theorem restrictHom_id (T : SimplicialCotensor I A) :
    eId SSet.{v} I ≫ T.restrictHom T = eId SSet.{v} T.obj := by
  simpa only [eHomEquiv_id, restrict_id] using T.vertex_restrictHom T (𝟙 I)

/-- Composition in the weight acts in reverse order, using the symmetry of
simplicial sets to exchange the two hom parameters. -/
theorem restrictHom_comp (T : SimplicialCotensor L A) (U : SimplicialCotensor J A)
    (V : SimplicialCotensor I A) :
    (β_ (sHom J L) (sHom I J)).hom ≫ sHomComp I J L ≫ T.restrictHom V =
      (T.restrictHom U ⊗ₘ U.restrictHom V) ≫ sHomComp T.obj U.obj V.obj := by
  apply eval_ext V
  intro n w i
  rcases w with ⟨b, a⟩
  change (sHomComp T.obj V.obj A).app n
      ((T.restrictHom V).app n ((sHomComp I J L).app n (a, b)), V.eval.app n i) =
    (sHomComp T.obj V.obj A).app n ((sHomComp T.obj U.obj V.obj).app n
      ((T.restrictHom U).app n b, (U.restrictHom V).app n a), V.eval.app n i)
  rw [eval_restrictHom, assoc_app, eval_restrictHom, eval_restrictHom]
  rfl

open HomotopyTwoCategory

variable (T : ∀ J : SSet.{v}, SimplicialCotensor J A)

/-- Cotensoring a fixed object is an enriched functor on the opposite of the
simplicial category of weights. -/
def weightEnriched : EnrichedFunctor SSet.{v} SSet.{v}ᵒᵖ C where
  obj J := (T J.unop).obj
  map J I := (T J.unop).restrictHom (T I.unop)
  map_id J := (T J.unop).restrictHom_id
  map_comp L J I := by
    rw [eComp_op_eq, Category.assoc]
    exact (T L.unop).restrictHom_comp (T J.unop) (T I.unop)

/-- The underlying ordinary functor acts by the chosen cotensor restriction. -/
theorem weightEnriched_map (k : I ⟶ J) :
    (underlyingFunctor (weightEnriched T)).map k.op = (T J).restrict (T I) k :=
  (eHomEquiv SSet.{v}).symm_apply_eq.mpr ((T J).vertex_restrictHom (T I) k)

/-- The strict action on the native homotopy 2-category of the enriched opposite. -/
def weightAction : StrictPseudofunctor (HomotopyTwoCategory SSet.{v}ᵒᵖ) (HomotopyTwoCategory C) :=
  mapEnriched (weightEnriched T)

/-- The strict action sends a weight to its chosen cotensor. -/
theorem weightAction_obj (J : SSet.{v}) : (weightAction T).obj (of (op J)) = of (T J).obj :=
  rfl

/-- The strict action on a 1-cell is the chosen restriction map. -/
theorem weightAction_map (k : I ⟶ J) :
    (weightAction T).map (ofHom k.op) = ofHom ((T J).restrict (T I) k) :=
  weightEnriched_map T k

/-- The action on each homotopy 2-cell is induced by the simplicial hom map,
with the endpoints identified by the ordinary action. -/
theorem weightAction_map₂ {f g : of (op J) ⟶ of (op I)} (α : f ⟶ g) :
    twoCellEquiv (X := (T J).obj) (Y := (T I).obj) ((weightAction T).map₂ α) =
      eqToHom (homFunctor_obj_map (weightEnriched T) f) ≫
        (SSet.mapHomotopyCategory ((T J).restrictHom (T I))).map (twoCellEquiv α) ≫
          eqToHom (homFunctor_obj_map (weightEnriched T) g).symm := rfl

/-- On a 2-cell represented by an edge, the strict action takes the image of
that edge under the simplicial hom map. -/
theorem weightAction_map₂_edge {f g : of (op J) ⟶ of (op I)} (α : f ⟶ g)
    (e : (sHom (op J) (op I)).Edge (homEquiv' (op J) (op I) f) (homEquiv' (op J) (op I) g))
    (he : SSet.HomotopyCategory.homMk e = twoCellEquiv α) :
    twoCellEquiv (X := (T J).obj) (Y := (T I).obj) ((weightAction T).map₂ α) =
      eqToHom (homFunctor_obj_map (weightEnriched T) f) ≫
        SSet.HomotopyCategory.homMk (e.map ((T J).restrictHom (T I))) ≫
          eqToHom (homFunctor_obj_map (weightEnriched T) g).symm := by
  rw [weightAction_map₂, ← he]
  rfl

/-- For a chosen ∞-cosmos cotensor the strict action recovers diagram restriction. -/
theorem weightAction_map_diagramRestriction (K : InfinityCosmos C) (k : I ⟶ J) :
    (weightAction (fun J ↦ K.cotensor J A)).map (ofHom k.op) = DiagramLimits.restriction K A k :=
  weightAction_map _ k

end

end LeanFormalizations.InfinityCosmos.SimplicialCotensor
