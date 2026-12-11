module

public import LeanFormalizations.Quasicategories.FinalObjects
public import LeanFormalizations.Quasicategories.JoinExtensions

import LeanFormalizations.Quasicategories.JoinExtensionsAdjunction
import LeanFormalizations.Quasicategories.LastOuterHornFilling
import LeanFormalizations.Quasicategories.SuffixPointJoinBoundaryPushout

/-!
# The final identity in a point overcategory

A boundary diagram in the overcategory of a vertex is an appended boundary
in the ambient simplicial set. If the last boundary vertex is the identity,
the last edge of the corresponding outer horn is degenerate. Filling this
horn proves finality, as used in HTT Proposition 5.3.2.5.
-/

public section

open CategoryTheory Opposite SSet
open scoped CategoryTheory.Prod Simplicial

universe u

namespace LeanFormalizations.Quasicategories

/-- The identity of `y` viewed as a vertex of its actual overcategory. -/
noncomputable def pointOvercategoryIdentity {C : SSet.{u}} (y : C _⦋0⦌) :
    (leftJoinExtensions (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)) _⦋0⦌ :=
  (leftJoinExtensionsSimplexEquiv _ ⦋0⦌).symm ⟨SSet.const y, SSet.comp_const _ _⟩

/-- The joined extension representing the identity is the constant map. -/
theorem pointOvercategoryIdentity_right {C : SSet.{u}} (y : C _⦋0⦌) :
    (pointOvercategoryIdentity y).right = SSet.const y := by
  rw [pointOvercategoryIdentity]
  rfl

/-- The overcategory projection takes the identity vertex to its source `y`. -/
@[simp]
theorem leftJoinExtensionsProjection_app_identity {C : SSet.{u}} (y : C _⦋0⦌) :
    (leftJoinExtensionsProjection (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C)).app
        (op ⦋0⦌) (pointOvercategoryIdentity y) = y := by
  change SSet.yonedaEquiv (simplicialJoinInl Δ[0] Δ[0] ≫ SSet.const y) = y
  rw [SSet.comp_const, ← SSet.yonedaEquiv_symm_zero, Equiv.apply_symm_apply]

private theorem lastOuterHornFinalEdge_eq_join (n : ℕ) :
    lastOuterHornFinalEdge.{u} n =
      (simplicialJoinStdIso 0 0).inv ≫
        simplicialJoinBifunctor.map
          ((SSet.const (boundaryLastVertex (0 + n)) : (Δ[0] : SSet.{u}) ⟶ _) ×ₘ 𝟙 Δ[0]) ≫
        (suffixPointJoinBoundaryIso (0 + n)).hom := by
  have hv :
      (SSet.const (boundaryLastVertex (0 + n)) : (Δ[0] : SSet.{u}) ⟶ _) ≫
          (SSet.boundary (0 + n + 1)).ι =
        SSet.stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋0 + n + 1⦌ (Fin.last (0 + n + 1))) := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.const_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_map]
    rfl
  apply (cancel_mono (SSet.horn (0 + n + 2) (Fin.last (0 + n + 2))).ι).1
  simp only [Category.assoc, suffixPointJoinBoundaryIso_hom_ι,
    lastOuterHornFinalEdge_comp_inclusion]
  rw [← Category.assoc (simplicialJoinBifunctor.map _), ← Functor.map_comp,
    prod_comp, hv, Category.id_comp, ← SSet.stdSimplex.map_id]
  rw [simplicialJoinStdIso_naturality, Iso.inv_hom_id_assoc]
  congr 1
  ext i
  fin_cases i <;> rfl

/-- The identity is a final vertex of the actual overcategory of any
vertex of a quasicategory. -/
theorem isFinal_pointOvercategoryIdentity {C : SSet.{u}} [C.Quasicategory] (y : C _⦋0⦌) :
    IsFinal (leftJoinExtensions (SSet.const y : (Δ[0] : SSet.{u}) ⟶ C))
      (pointOvercategoryIdentity y) := by
  intro n
  -- Use the dimension expression of the last outer horn filling theorem.
  rw [← Nat.zero_add n]
  intro f hf
  let P := (Δ[0] : SSet.{u})
  let p : Under P := Under.mk (SSet.const y)
  let H := (∂Δ[0 + n + 1] : SSet.{u})
  let D := (Δ[0 + n + 1] : SSet.{u})
  let i := (SSet.boundary (0 + n + 1)).ι
  let j := (SSet.horn (0 + n + 2) (Fin.last (0 + n + 2))).ι
  let adj := simplicialJoinUnderRightAdjunction P
  let a := (adj.homEquiv H p).symm f
  let aMap : simplicialJoin H P ⟶ C := a.right
  have ha : adj.homEquiv H p a = f := (adj.homEquiv H p).apply_symm_apply f
  have hlast :
      simplicialJoinBifunctor.map ((SSet.const (boundaryLastVertex (0 + n)) :
        P ⟶ H) ×ₘ 𝟙 P) ≫ aMap = SSet.const y := by
    have h := simplicialJoinUnderRight_homEquiv_app_right a (op ⦋0⦌) (boundaryLastVertex (0 + n))
    change ((adj.homEquiv H p a).app (op ⦋0⦌) (boundaryLastVertex (0 + n))).right = _ at h
    rw [ha] at h
    erw [hf, SSet.yonedaEquiv_symm_zero] at h
    exact h.symm
  let e := suffixPointJoinBoundaryIso.{u} (0 + n)
  let hornMap : (Λ[0 + n + 2, Fin.last (0 + n + 2)] : SSet.{u}) ⟶ C := e.inv ≫ aMap
  have hfinal : lastOuterHornFinalEdge n ≫ hornMap = SSet.const y := by
    rw [lastOuterHornFinalEdge_eq_join]
    change (simplicialJoinStdIso 0 0).inv ≫
      simplicialJoinBifunctor.map (SSet.const (boundaryLastVertex (0 + n)) ×ₘ 𝟙 P) ≫
      e.hom ≫ e.inv ≫ aMap = _
    rw [Iso.hom_inv_id_assoc, hlast, SSet.comp_const]
  have hInv : Nonempty (Edge.mk' (SSet.yonedaEquiv (lastOuterHornFinalEdge n ≫ hornMap))).InvStruct := by
    rw [hfinal]
    refine ⟨(Edge.InvStruct.invStructId y).ofEq ?_⟩
    rw [Edge.mk'_edge, Edge.id_edge, ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)) y,
      stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]
  obtain ⟨b, hb⟩ := exists_lastOuterHornExtension_of_invStruct n hornMap hInv
  let fill := (simplicialJoinStdIso (0 + n + 1) 0).hom ≫ b
  have hfill : simplicialJoinBifunctor.map (i ×ₘ 𝟙 P) ≫ fill = a.right := by
    change _ ≫ (simplicialJoinStdIso (0 + n + 1) 0).hom ≫ b = _
    rw [← Category.assoc, ← suffixPointJoinBoundaryIso_hom_ι (0 + n)]
    change (e.hom ≫ j) ≫ b = a.right
    rw [Category.assoc, hb]
    exact Iso.hom_inv_id_assoc e a.right
  have hpoint : simplicialJoinInr D P ≫ fill = p.hom := by
    have h := congrArg (simplicialJoinInr H P ≫ ·) hfill
    rw [← Category.assoc, simplicialJoinInr_naturality, Category.id_comp] at h
    exact h.trans (Under.w a)
  let g : (simplicialJoinUnderRight P).obj D ⟶ p := Under.homMk fill hpoint
  have hrestrict : (simplicialJoinUnderRight P).map i ≫ g = a := by
    apply Under.UnderMorphism.ext
    exact hfill
  exact ⟨adj.homEquiv D p g, (adj.homEquiv_naturality_left i g).symm.trans
    ((congrArg (adj.homEquiv H p) hrestrict).trans ha)⟩

end LeanFormalizations.Quasicategories
