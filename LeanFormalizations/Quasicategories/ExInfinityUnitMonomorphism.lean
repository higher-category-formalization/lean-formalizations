module

public import LeanFormalizations.Quasicategories.ExInfinity
import LeanFormalizations.Quasicategories.SubdivisionQuotientDeformation
import Mathlib.CategoryTheory.Limits.Constructions.EventuallyConstant

/-!
# The monic unit of the sequential extension

Under the subdivision-extension adjunction, the unit acts on each simplex by
precomposition with the standard last-vertex map. Its initial-segment section
makes this action injective, and the last-vertex map in degree zero is an
isomorphism. The actual sequential colimit inherits both properties.

This proves [Kerodon, Proposition 3.3.6.2](https://kerodon.net/tag/00ZC).
-/

public section

open CategoryTheory Limits Opposite PartialOrder SSet
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

noncomputable section

open SubdivisionCollapseQuotient (lastVertexSection lastVertexSection_comp)

private theorem exUnit_degree_injective (X : SSet.{u}) (n : SimplexCategory) :
    Function.Injective ((exUnit.app X).app (op n)) := by
  intro x y h
  have h' : yonedaEquiv.symm x ≫ exUnit.app X = yonedaEquiv.symm y ≫ exUnit.app X := by
    apply yonedaEquiv.injective
    simpa only [yonedaEquiv_comp, Equiv.apply_symm_apply] using h
  have hm := congrArg (SSet.sdExAdjunction.homEquiv _ X).symm h'
  simp only [exUnit_adjoint_stdSimplex, ← Category.assoc] at hm
  let : Epi (subdivisionLastVertex.{u}.app n) := epi_of_epi_fac (lastVertexSection_comp n.len)
  exact yonedaEquiv.symm.injective
    ((cancel_epi (stdSimplex.sdIso.hom.app n ≫ subdivisionLastVertex.app n)).mp hm)

/-- The last-vertex unit is monic on every simplicial set. -/
theorem mono_exUnit_app (X : SSet.{u}) : Mono (exUnit.app X) := by
  apply (NatTrans.mono_iff_mono_app _).2
  intro d
  exact (mono_iff_injective _).2 (exUnit_degree_injective X d.unop)

private theorem isIso_subdivisionLastVertex_zero :
    IsIso (subdivisionLastVertex.{u}.app ⦋0⦌) := by
  refine ⟨⟨lastVertexSection 0, ?_, lastVertexSection_comp 0⟩⟩
  have h (s t : NonemptyFiniteChains (ULift.{u} (Fin 1))) : s = t := by
    have full (A : NonemptyFiniteChains (ULift.{u} (Fin 1))) : A.finset = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro i
      obtain ⟨j, hj⟩ := A.nonempty
      rwa [Subsingleton.elim i j]
    exact NonemptyFiniteChains.ext (full s |>.trans (full t).symm)
  apply SSet.hom_ext
  intro d
  apply ConcreteCategory.hom_ext
  intro x
  exact ComposableArrows.ext (fun _ => h _ _) (fun _ _ => Subsingleton.elim _ _)

/-- The last-vertex unit induces a bijection on vertices. -/
theorem isIso_exUnit_app_zero (X : SSet.{u}) : IsIso ((exUnit.app X).app (op ⦋0⦌)) := by
  apply (isIso_iff_bijective _).2
  refine ⟨exUnit_degree_injective X _, ?_⟩
  intro y
  let e := stdSimplex.sdIso.{u}.hom.app ⦋0⦌ ≫ subdivisionLastVertex.app ⦋0⦌
  let : IsIso (subdivisionLastVertex.{u}.app ⦋0⦌) := isIso_subdivisionLastVertex_zero
  let : IsIso e := by dsimp only [e]; infer_instance
  let g := yonedaEquiv.symm y
  let f : (Δ[0] : SSet.{u}) ⟶ X := inv e ≫ (SSet.sdExAdjunction.homEquiv _ X).symm g
  have h : f ≫ exUnit.app X = g := by
    apply (SSet.sdExAdjunction.homEquiv _ X).symm.injective
    rw [exUnit_adjoint_stdSimplex]
    change e ≫ inv e ≫ (SSet.sdExAdjunction.homEquiv _ X).symm g = _
    exact IsIso.hom_inv_id_assoc e _
  refine ⟨yonedaEquiv f, ?_⟩
  rw [← SSet.yonedaEquiv_comp, h]
  exact Equiv.apply_symm_apply _ _

private theorem sequence_map_mem {C : Type*} [Category C] (P : MorphismProperty C)
    [P.IsMultiplicative] (F : ℕ ⥤ C)
    (step : ∀ n : ℕ, P (F.map (homOfLE (Nat.le_succ n)))) {i j : ℕ} (f : i ⟶ j) :
    P (F.map f) := by
  have hmap (k : ℕ) (hik : i ≤ k) : P (F.map (homOfLE hik)) := by
    induction k, hik using Nat.le_induction with
    | base =>
      simpa only [show homOfLE (le_refl i) = 𝟙 i from Subsingleton.elim _ _, F.map_id] using
        P.id_mem (F.obj i)
    | succ k hik ih =>
      have hc : homOfLE (hik.trans (Nat.le_succ k)) =
          homOfLE hik ≫ homOfLE (Nat.le_succ k) := Subsingleton.elim _ _
      rw [hc, F.map_comp]
      exact P.comp_mem _ _ ih (step k)
  rw [show f = homOfLE (leOfHom f) from Subsingleton.elim _ _]
  exact hmap j (leOfHom f)

private abbrev exDegree (X : SSet.{u}) (d : SimplexCategoryᵒᵖ) : ℕ ⥤ Type u :=
  exSequence ⋙ (evaluation _ _).obj X ⋙ (evaluation _ _).obj d

private abbrev exDegreeCocone (X : SSet.{u}) (d : SimplexCategoryᵒᵖ) : Cocone (exDegree X d) :=
  ((evaluation _ _).obj d).mapCocone (exInfinityCocone X)

private def exDegreeIsColimit (X : SSet.{u}) (d : SimplexCategoryᵒᵖ) :
    IsColimit (exDegreeCocone X d) :=
  isColimitOfPreserves ((evaluation _ _).obj d) (exInfinityIsColimit X)

/-- The unit into the sequential extension is a monomorphism. -/
theorem mono_exInfinityUnit_app (X : SSet.{u}) : Mono (exInfinityUnit.app X) := by
  apply (NatTrans.mono_iff_mono_app _).2
  intro d
  apply (mono_iff_injective _).2
  intro x y h
  change (exDegreeCocone X d).ι.app 0 x = (exDegreeCocone X d).ι.app 0 y at h
  obtain ⟨j, f, hf⟩ :=
    (Types.FilteredColimit.isColimit_eq_iff' (exDegreeIsColimit X d) (i := 0) x y).1 h
  have hm : Mono ((exDegree X d).map f) := sequence_map_mem (MorphismProperty.monomorphisms _)
    (exDegree X d) (fun n => by
      change Mono (((exSequence.map (homOfLE (Nat.le_succ n))).app X).app d)
      rw [exSequence_map_succ_app]
      exact (NatTrans.mono_iff_mono_app _).1 (mono_exUnit_app _) d) f
  exact (mono_iff_injective _).1 hm hf

/-- The unit into the sequential extension induces a bijection on vertices. -/
theorem isIso_exInfinityUnit_app_zero (X : SSet.{u}) :
    IsIso ((exInfinityUnit.app X).app (op ⦋0⦌)) := by
  have h : (exDegree X (op ⦋0⦌)).IsEventuallyConstantFrom 0 := fun j f =>
    sequence_map_mem (MorphismProperty.isomorphisms _) (exDegree X (op ⦋0⦌)) (fun n => by
      change IsIso (((exSequence.map (homOfLE (Nat.le_succ n))).app X).app (op ⦋0⦌))
      rw [exSequence_map_succ_app]
      exact isIso_exUnit_app_zero _) f
  exact h.isIso_ι_of_isColimit (exDegreeIsColimit X _)

end

end LeanFormalizations.Quasicategories
