module

public import LeanFormalizations.Quasicategories.MarkedEnrichedFunctor
public import LeanFormalizations.Quasicategories.RightMappingTranspose
import LeanFormalizations.Quasicategories.EnrichedOverNerve

/-!
# Restricting the coherent realization adjunction to marked maps

In the proof of [HTT Proposition 2.2.2.13](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec2-equivalence.tex#L388-L404),
the adjoint of a map into a simplicial nerve has the same prescribed
endpoint images. Evaluation on the realized point shows that the counit
identifies vertices with objects, so this condition is also reflected.
-/

public section

open CategoryTheory EnrichedCategory Opposite
open scoped Simplicial
universe u

namespace LeanFormalizations.Quasicategories
open RightMappingComparison CoherentWeight

noncomputable section
attribute [local instance] enrichedFunctorCategory

namespace MarkedRealization

private abbrev P := ordinals.{u}.obj ⦋0⦌

private theorem point_eq (a b : P.{u}) : a = b :=
  congrArg (fun i : Fin 1 ↦ SimplicialThickening.mk (ULift.up.{u} i))
    (Subsingleton.elim (α := Fin 1) (show SimplicialThickening _ from a).as.down
      (show SimplicialThickening _ from b).as.down)

variable {C : SCat.{u}}

private theorem point_ext {F G : P.{u} ⟶ C} (a : P.{u}) (h : F.obj a = G.obj a) : F = G := by
  have ho (b : P.{u}) : F.obj b = G.obj b := by rw [point_eq b a, h]
  refine EnrichedFunctor.ext SSet.{u} ho fun b c ↦ ?_
  rw [point_eq b a, point_eq c a]
  have he : eId SSet.{u} (F.obj a) ≫ eqToHom (by rw [h]) = eId SSet.{u} (G.obj a) := by
    generalize F.obj a = x, G.obj a = y at h ⊢
    subst y
    exact Category.comp_id _
  have eq : eId SSet.{u} a ≫ F.map a a ≫ eqToHom (by rw [h]) =
      eId SSet.{u} a ≫ G.map a a := by
    rw [EnrichedFunctor.map_id_assoc, EnrichedFunctor.map_id, he]
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro f
  have hf : f = (eId SSet.{u} a).app d PUnit.unit :=
    nerve.ext_of_isThin (C := SimplicialThickening.Path
      (show SimplicialThickening _ from a).as (show SimplicialThickening _ from a).as)
      (funext fun _ ↦ Subsingleton.elim _ _)
  rw [hf]
  exact congrArg (fun k ↦ k.app d PUnit.unit) eq

private def evalPoint (C : SCat.{u}) (a : P.{u}) : (P.{u} ⟶ C) ≃ C where
  toFun F := F.obj a
  invFun X := EnrichedOver.constant SSet.{u} P (ForgetEnrichment.of SSet.{u} X)
  left_inv _ := point_ext a rfl
  right_inv _ := rfl

end MarkedRealization

open MarkedRealization

variable {R : SSet.{u} ⥤ SCat.{u}} (v : R ⋙ objects ≅ vertices)
  {N : SCat.{u} ⥤ SSet.{u}} (adj : R ⊣ N) (e : R.obj Δ[0] ≅ ordinals.obj ⦋0⦌)

include e in
/-- On vertices of the nerve, evaluation by the enriched counit is bijective. -/
theorem bijective_counit_vertex (C : SCat.{u}) :
    Function.Bijective (fun x : (N.obj C) _⦋0⦌ ↦ (adj.counit.app C).obj (vertex R v x)) := by
  let z := SSet.yonedaEquiv (𝟙 (Δ[0] : SSet.{u}))
  let a := vertex R v z
  let E : (N.obj C) _⦋0⦌ ≃ C :=
    ((SSet.yonedaEquiv.symm.trans (adj.homEquiv Δ[0] C).symm).trans
      (Iso.homCongr e (Iso.refl C))).trans (evalPoint C (e.hom.obj a))
  refine Eq.mp (congrArg (@Function.Bijective _ C) (funext ?_)) E.bijective
  intro x
  let g := SSet.yonedaEquiv.symm x
  let G := (adj.homEquiv Δ[0] C).symm g
  have hx : g.app (op ⦋0⦌) z = x := by
    unfold z
    rw [← SSet.yonedaEquiv_comp, Category.id_comp]
    exact SSet.yonedaEquiv.apply_symm_apply x
  have ha : e.inv.obj (e.hom.obj a) = a :=
    congrArg (fun F ↦ F.obj a) e.hom_inv_id
  change G.obj (e.inv.obj (e.hom.obj a)) = _
  rw [ha]
  exact rightMappingAdjoint_vertex v adj g hx

/-- The canonical identification of nerve vertices with objects uses the
actual counit at the realized vertex. -/
@[expose] def simplicialAdjunctionVertexEquiv (C : SCat.{u}) : (N.obj C) _⦋0⦌ ≃ C :=
  Equiv.ofBijective _ (bijective_counit_vertex v adj e C)

/-- The bijection evaluates the realized vertex by the actual counit. -/
theorem simplicialAdjunctionVertexEquiv_apply (C : SCat.{u}) (x : (N.obj C) _⦋0⦌) :
    simplicialAdjunctionVertexEquiv v adj e C x = (adj.counit.app C).obj (vertex R v x) := rfl

/-- The vertex identification commutes with every enriched functor. -/
theorem simplicialAdjunctionVertexEquiv_naturality {C D : SCat.{u}} (F : C ⟶ D)
    (x : (N.obj C) _⦋0⦌) :
    simplicialAdjunctionVertexEquiv v adj e D ((N.map F).app (op ⦋0⦌) x) =
      F.obj (simplicialAdjunctionVertexEquiv v adj e C x) := by
  rw [simplicialAdjunctionVertexEquiv_apply, simplicialAdjunctionVertexEquiv_apply,
    ← vertex_map R v (N.map F)]
  exact congrArg (fun G ↦ G.obj (vertex R v x)) (adj.counit.naturality F)

variable {K : SSet.{u}} {C : SCat.{u}}

/-- A map has a prescribed value at a marked point if and only if its
adjoint carries the realized point to the corresponding object. -/
theorem simplicialAdjunction_mark_iff (a : Δ[0] ⟶ K) (x : (N.obj C) _⦋0⦌)
    (g : K ⟶ N.obj C) :
    a ≫ g = SSet.const x ↔
      ((adj.homEquiv K C).symm g).obj (vertex R v (SSet.yonedaEquiv a)) =
        simplicialAdjunctionVertexEquiv v adj e C x := by
  rw [← SSet.yonedaEquiv.injective.eq_iff, SSet.yonedaEquiv_const, SSet.yonedaEquiv_comp,
    rightMappingAdjoint_vertex v adj g rfl]
  exact (simplicialAdjunctionVertexEquiv v adj e C).injective.eq_iff.symm

/-- The realization adjunction restricted to two fixed endpoint conditions.
Neither the source nor the target marks are required to be distinct. -/
@[expose] def markedRealizationAdjunctionEquiv (a b : Δ[0] ⟶ K) (x y : (N.obj C) _⦋0⦌) :
    { g : K ⟶ N.obj C // a ≫ g = SSet.const x ∧ b ≫ g = SSet.const y } ≃
      MarkedEnrichedFunctor (vertex R v (SSet.yonedaEquiv a)) (vertex R v (SSet.yonedaEquiv b))
        (simplicialAdjunctionVertexEquiv v adj e C x) (simplicialAdjunctionVertexEquiv v adj e C y) :=
  Equiv.subtypeEquiv (adj.homEquiv K C).symm fun g ↦
    and_congr (simplicialAdjunction_mark_iff v adj e a x g)
      (simplicialAdjunction_mark_iff v adj e b y g)

/-- Forgetting the endpoint proofs recovers the original adjunction map. -/
theorem markedRealizationAdjunctionEquiv_apply (a b : Δ[0] ⟶ K) (x y : (N.obj C) _⦋0⦌)
    (g : { g : K ⟶ N.obj C // a ≫ g = SSet.const x ∧ b ≫ g = SSet.const y }) :
    (markedRealizationAdjunctionEquiv v adj e a b x y g).val = (adj.homEquiv K C).symm g.val := rfl

end
end LeanFormalizations.Quasicategories
