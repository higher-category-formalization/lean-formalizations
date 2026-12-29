module

import LeanFormalizations.Quasicategories.SimplicialLocalFibration
import LeanFormalizations.CompleteSegalSpaces.DiscreteFibrations

open CategoryTheory EnrichedCategory HomotopicalAlgebra Limits MonoidalCategory SSet Opposite
open CartesianMonoidalCategory
open scoped Simplicial SSet.modelCategoryQuillen

namespace LeanFormalizations.Quasicategories.SimplicialLocalFibrationTests

open RightMappingComparison SimplicialComponents SimplicialLocalFibration SimplicialCategoryGenerators
attribute [local instance] enrichedFunctorCategory
noncomputable section

private abbrev I := (Δ[1] : SSet.{0})
private abbrev v (i : Fin 2) : I _⦋0⦌ := stdSimplex.obj₀Equiv.symm i
private theorem path : π₀.mk (v 0) = π₀.mk (v 1) :=
  π₀.sound (Edge.mk (stdSimplex.edge 1 0 1 (by decide))
    (stdSimplex.obj₀Equiv.injective rfl) (stdSimplex.obj₀Equiv.injective rfl))

private abbrev sheets := (SimplicialObject.const (Type 0)).obj Bool
private abbrev E := I ⊗ sheets
private abbrev p : E ⟶ I := fst _ _
private def readSheet : π₀ E → Bool := π₀.lift (fun z ↦ z.2) (fun _ _ e ↦ by
  have h₁ := congrArg Prod.snd e.src_eq
  have h₀ := congrArg Prod.snd e.tgt_eq
  exact h₁.symm.trans h₀)

-- The only nondegenerate base edge points from 0 to 1. Starting on the true sheet
-- at 1, correct to the vertex over 0 without switching sheets or keeping the old vertex.
example : ∃ a : E _⦋0⦌, π₀.mk a = π₀.mk (X := E) (v 1, true) ∧
    p.app _ a = v 0 ∧ a.2 = true ∧ a ≠ (v 1, true) := by
  let ht : IsTerminal ((SimplicialObject.const (Type 0)).obj PUnit) :=
    Functor.isTerminalConst _ Types.isTerminalPUnit
  have hterm : Fibration (ht.from sheets) := fibration_of_const (A := Bool) (B := PUnit) _
  let : Fibration p := (modelCategoryQuillen.fibration_iff _).2
    ((modelCategoryQuillen.J.rlp).of_isPullback
      (IsPullback.of_isLimit_binaryFan_of_isTerminal (tensorProductIsBinaryProduct I sheets)
        ht).flip ((modelCategoryQuillen.fibration_iff _).1 hterm))
  obtain ⟨a, hc, ha⟩ :=
    exists_vertex_over_of_mapπ₀_eq p (π₀.mk (X := E) (v 1, true)) (v 0) path.symm
  exact ⟨a, hc, ha, congrArg readSheet hc, fun h ↦ (by decide : (1 : Fin 2) ≠ 0)
    (congrArg stdSimplex.obj₀Equiv (h ▸ ha))⟩

-- A one-object simplicial category: endomorphism vertices are 0,1 with composition max.
-- Both are in the identity component, but adjoining 1 changes the available representatives.
private def joinMap : I ⊗ I ⟶ I where
  app _ := TypeCat.ofHom fun z ↦
    stdSimplex.objMk (stdSimplex.asOrderHom z.1 ⊔ stdSimplex.asOrderHom z.2)
  naturality _ _ _ := rfl

private def oneObj : SCat.{0} :=
  @EnrichedCat.of SSet.{0} _ _ Unit
    { Hom := fun _ _ ↦ I
      id := fun _ ↦ SSet.const (v 0)
      comp := fun _ _ _ ↦ joinMap
      id_comp := by
        intro _ _; apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro z
        apply stdSimplex.ext; intro j; exact bot_sup_eq _
      comp_id := by
        intro _ _; apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro z
        apply stdSimplex.ext; intro j; exact sup_bot_eq _
      assoc := by
        intro _ _ _ _; apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro z
        apply stdSimplex.ext; intro j; exact sup_assoc _ _ _ }

private abbrev only : oneObj := ()
private abbrev unitMap : pointShape ⟶ oneObj := atObject only
private theorem allSame (a : I _⦋0⦌) : π₀.mk a = π₀.mk (v 0) := by
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective a
  fin_cases i
  · rfl
  · exact path.symm

-- Without the local Kan fibration condition the two *enriched* tests can disagree.
example : LiftsIsomorphisms (componentFunctor unitMap) ∧ ¬ LiftsEquivalenceVertices unitMap := by
  constructor
  · intro x y e
    have hy : y = of only := Subsingleton.elim (α := Unit) _ _
    subst y
    obtain ⟨b, hb⟩ := homMk_surjective only only e.hom
    have eq : e.hom = 𝟙 (of only) := hb.symm.trans
      ((show homMk (C := oneObj) (x := only) (y := only) b = homMk (v 0) from allSame b).trans
        (homMk_id only))
    refine ⟨x, Iso.refl x, ?_⟩
    rw [eq]
    exact IsHomLift.id rfl
  · intro h
    have eq : homMk (C := oneObj) (x := only) (y := only) (v 1) = 𝟙 (of only) :=
      (show homMk (C := oneObj) (x := only) (y := only) (v 1) = homMk (v 0) from path.symm).trans (homMk_id only)
    obtain ⟨t, ht, a, _, ha⟩ := h PUnit.unit only (v 1) (eq.symm ▸ inferInstanceAs (IsIso (𝟙 (of only))))
    have ht' : ht = rfl := Subsingleton.elim _ _
    rw [ht'] at ha
    exact (by decide : (0 : Fin 2) ≠ 1) (congrArg stdSimplex.obj₀Equiv ha)

-- Even identity maps on all homs cannot lift an isomorphism to an omitted object.
private abbrev pair := unitHoms Bool
private abbrev first : pointShape ⟶ pair := atObject false
example : (∀ x t : pointShape, Fibration (first.map x t)) ∧ ¬ IsLocalFibration first := by
  refine ⟨fun _ _ ↦ inferInstanceAs (Fibration (𝟙 (𝟙_ SSet))), fun h ↦ ?_⟩
  let u : (𝟙_ SSet.{0}) _⦋0⦌ := PUnit.unit
  let e : of (C := pair) false ≅ of (C := pair) true :=
    ⟨homMk u, homMk u, by erw [homMk_comp, ← homMk_id (C := pair) false]; rfl,
      by erw [homMk_comp, ← homMk_id (C := pair) true]; rfl⟩
  obtain ⟨_, a, ha⟩ := h.2 (of (C := pointShape) PUnit.unit) (of (C := pair) true) e
  exact Bool.false_ne_true (@IsHomLift.codomain_eq _ _ _ _ (componentFunctor first) _ _ _ _ _ _ ha)

end
end LeanFormalizations.Quasicategories.SimplicialLocalFibrationTests
