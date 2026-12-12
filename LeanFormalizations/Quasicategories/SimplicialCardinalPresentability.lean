module

public import LeanFormalizations.Quasicategories.CardinalSmallness
public import Mathlib.CategoryTheory.Presentable.Basic

import Mathlib.AlgebraicTopology.SimplicialSet.Presentable
import Mathlib.CategoryTheory.Functor.KanExtension.Dense
import Mathlib.CategoryTheory.Limits.Presheaf
import Mathlib.CategoryTheory.Presentable.Limits

/-!
# Presentability of small simplicial sets

At an uncountable regular cardinal, the nondegenerate simplices bound the
entire category of elements. Its canonical colimit of representables shows
that a small simplicial set is presentable at that cardinal. At `ℵ₀` we use
finite simplicial-set presentability. This gives the factorization of small
diagrams through a stage in HTT Proposition 5.3.1.19.
-/

public section

open CategoryTheory Limits Opposite
open scoped Simplicial

universe u v w

namespace LeanFormalizations.Quasicategories

private theorem hasCardinalLT_simplicialElements {X : SSet.{u}} {κ : Cardinal.{u}}
    [Fact κ.IsRegular] (hκ : Cardinal.aleph0 < κ) (hX : IsKappaSmall X κ) :
    HasCardinalLT X.Elements κ := by
  have hNat : HasCardinalLT ℕ κ := by simpa [HasCardinalLT] using hκ
  have hDim : HasCardinalLT SimplexCategory κ :=
    hNat.of_injective SimplexCategory.len (fun _ _ h => SimplexCategory.ext h)
  have hPresentation : HasCardinalLT (Σ (x : X.N) (d : SimplexCategory), d ⟶ ⦋x.dim⦌) κ :=
    hasCardinalLT_sigma _ κ hX fun x =>
      hasCardinalLT_sigma _ κ hDim fun d => hasCardinalLT_of_finite (d ⟶ ⦋x.dim⦌) κ hκ.le
  refine hPresentation.of_surjective
    (fun ⟨x, d, f⟩ => X.elementsMk (op d) (X.map f.op x.simplex)) ?_
  rintro @⟨⟨⟨n⟩⟩, z⟩
  obtain ⟨m, f, _, y, hy⟩ := X.exists_nonDegenerate z
  exact ⟨⟨SSet.N.mk y.1 y.2, ⦋n⦌, f⟩, congrArg (X.elementsMk (op ⦋n⦌)) hy.symm⟩

private theorem hasCardinalLT_simplicialElements_arrows {X : SSet.{u}} {κ : Cardinal.{u}}
    [Fact κ.IsRegular] (hκ : Cardinal.aleph0 < κ) (hX : IsKappaSmall X κ) :
    HasCardinalLT (Arrow X.Elementsᵒᵖ) κ := by
  have hElem := hasCardinalLT_simplicialElements hκ hX
  have (a b : X.Elements) : Finite (a ⟶ b) :=
    Finite.of_injective (fun f => f.hom.unop)
      (fun _ _ h => Functor.Elements.Hom.ext (Quiver.Hom.unop_inj h))
  rw [hasCardinalLT_arrow_op_iff, hasCardinalLT_iff_of_equiv (Arrow.equivSigma X.Elements)]
  exact hasCardinalLT_sigma _ κ hElem fun a =>
    hasCardinalLT_sigma _ κ hElem fun b => hasCardinalLT_of_finite (a ⟶ b) κ hκ.le

/-- A simplicial set with fewer than `κ` nondegenerate simplices is
`κ`-presentable at a regular cardinal in the simplicial universe. -/
theorem isCardinalPresentable_of_isKappaSmall {X : SSet.{u}} {κ : Cardinal.{u}}
    [Fact κ.IsRegular] (hX : IsKappaSmall X κ) : IsCardinalPresentable X κ := by
  obtain hκ | hκ := (Fact.out : κ.IsRegular).aleph0_le.eq_or_lt
  · subst κ
    let : X.Finite := (isKappaSmall_aleph0_iff X).1 hX
    infer_instance
  · let : Fact (Cardinal.aleph0.{u}).IsRegular := ⟨Cardinal.isRegular_aleph0⟩
    let e := Functor.Elements.costructuredArrowULiftYonedaEquivalence.{u} X
    let F := e.functor ⋙ CostructuredArrow.proj uliftYoneda X ⋙ uliftYoneda.{u}
    let (j : X.Elementsᵒᵖ) : IsCardinalPresentable (F.obj j) κ := by
      change IsCardinalPresentable (SSet.stdSimplex.{u}.obj j.unop.obj.unop) κ
      exact isCardinalPresentable_of_le _ (Fact.out : κ.IsRegular).aleph0_le
    exact isCardinalPresentable_of_isColimit' _
      (IsColimit.whiskerEquivalence (uliftYoneda.denseAt X) e) κ
      (hasCardinalLT_simplicialElements_arrows hκ hX)

/-- A map from a `κ`-small simplicial set into a `κ`-filtered colimit factors
through an actual cocone leg, as in the proof of HTT Proposition 5.3.1.19. -/
theorem exists_factor_of_isKappaSmall {J : Type v} [Category.{w} J] [EssentiallySmall.{u} J]
    {κ : Cardinal.{u}} [Fact κ.IsRegular] [IsCardinalFiltered J κ]
    {F : J ⥤ SSet.{u}} {c : Cocone F} (hc : IsColimit c) {X : SSet.{u}}
    (hX : IsKappaSmall X κ) (f : X ⟶ c.pt) :
    ∃ (j : J) (g : X ⟶ F.obj j), g ≫ c.ι.app j = f := by
  let : IsCardinalPresentable X κ := isCardinalPresentable_of_isKappaSmall hX
  exact IsCardinalPresentable.exists_hom_of_isColimit κ hc f

end LeanFormalizations.Quasicategories
