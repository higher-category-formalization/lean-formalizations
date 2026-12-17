module

public import LeanFormalizations.Quasicategories.CodiscreteNerveVertexLabels
public import LeanFormalizations.Quasicategories.FilteredDiagrams
public import LeanFormalizations.Quasicategories.RightConeSeparatedLabels
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal

import LeanFormalizations.Quasicategories.FilteredCategoricalEquivalence
import LeanFormalizations.Quasicategories.SimplicialJoinSmallness

/-!
# Right cones with fresh codiscrete labels

For the expansion step of HTT Proposition 5.3.1.18 (April 2017, printed p. 386),
keep the given diagram in a product with a codiscrete nerve and give the cone
apex a label outside the diagram's vertex labels. The resulting lift is a
monomorphism with small image when the original diagram is small.
-/

public section

open CategoryTheory CartesianMonoidalCategory MonoidalCategory Opposite SSet
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

/-- Lift a prescribed right cone to the codiscrete product by keeping its old
labels and using `d` at the apex. The given inclusion witnesses monicity. -/
theorem exists_mono_rightCone_codiscrete_of_fresh {L C : SSet.{u}} {D : Type u}
    (i : L ⟶ C ⊗ nerve (Codiscrete D)) [Mono i]
    (p : simplicialJoin L Δ[0] ⟶ C)
    (hp : simplicialJoinInl L Δ[0] ≫ p = i ≫ fst _ _)
    (d : Codiscrete D)
    (hd : d ∉ Set.range (codiscreteNerveHomEquivVertices L D (i ≫ snd _ _))) :
    ∃ q : simplicialJoin L Δ[0] ⟶ C ⊗ nerve (Codiscrete D),
      Mono q ∧ simplicialJoinInl L Δ[0] ≫ q = i ∧ q ≫ fst _ _ = p ∧
      codiscreteNerveHomEquivVertices _ D (q ≫ snd _ _) (rightConeApex L) = d := by
  let old := codiscreteNerveHomEquivVertices L D (i ≫ snd _ _)
  let inl := simplicialJoinInl L (Δ[0] : SSet.{u})
  let vertices := Function.extend (inl.app (op ⦋0⦌)) old (fun _ ↦ d)
  let s := (codiscreteNerveHomEquivVertices _ D).symm vertices
  let q := lift p s
  have hf : q ≫ fst _ _ = p := lift_fst _ _
  have hs : q ≫ snd _ _ = s := lift_snd _ _
  have hOld (x : L _⦋0⦌) : vertices (inl.app (op ⦋0⦌) x) = old x := by
    let : Mono inl := mono_rightConeInclusion L
    exact (injective_of_mono (inl.app _)).extend_apply old _ x
  have hNew (x : (Δ[0] : SSet.{u}) _⦋0⦌) :
      vertices ((simplicialJoinInr L Δ[0]).app (op ⦋0⦌) x) = d :=
    Function.extend_apply' old _ _ (rightCone_apex_not_old L x)
  have hi : inl ≫ q = i := by
    apply CartesianMonoidalCategory.hom_ext
    · rwa [Category.assoc, hf]
    · rw [Category.assoc, hs]
      apply (codiscreteNerveHomEquivVertices L D).injective
      funext x
      rw [codiscreteNerveHomEquivVertices_comp_apply, Equiv.apply_symm_apply]
      exact hOld x
  let label := codiscreteNerveHomEquivVertices _ D (snd C (nerve (Codiscrete D)))
  have hlabel (x : (simplicialJoin L Δ[0]) _⦋0⦌) : label (q.app (op ⦋0⦌) x) = vertices x := by
    dsimp only [label]
    rw [← codiscreteNerveHomEquivVertices_comp_apply, hs, Equiv.apply_symm_apply]
  refine ⟨q, rightCone_mono_of_separated_labels q (𝟙 _) i (by simpa only [Category.comp_id])
    label d ?_ ?_, hi, hf, ?_⟩
  · intro x
    rw [hlabel, hOld]
    exact fun h ↦ hd ⟨x, h⟩
  · intro x
    rw [hlabel, hNew]
  · rw [hs, Equiv.apply_symm_apply]
    exact hNew _

/-- The projected cone of a small diagram in the codiscrete product lifts to
an embedded right cone. Its apex has a fresh tag and its image is `κ`-small. -/
theorem IsKappaFiltered.exists_mono_rightCone_codiscrete {L C : SSet.{u}} {D : Type u}
    {κ : Cardinal.{u}} (hC : IsKappaFiltered C κ) (hL : IsKappaSmall L κ)
    (hD : κ ≤ Cardinal.mk D) (i : L ⟶ C ⊗ nerve (Codiscrete D)) [Mono i] :
    ∃ q : simplicialJoin L Δ[0] ⟶ C ⊗ nerve (Codiscrete D),
      Mono q ∧ simplicialJoinInl L Δ[0] ≫ q = i ∧
      IsKappaSmall (Subcomplex.range q : SSet.{u}) κ ∧
      codiscreteNerveHomEquivVertices _ D (q ≫ snd _ _) (rightConeApex L) ∉
        Set.range (codiscreteNerveHomEquivVertices L D (i ≫ snd _ _)) := by
  let old := codiscreteNerveHomEquivVertices L D (i ≫ snd _ _)
  have hfresh : ∃ d, d ∉ Set.range old := by
    by_contra! hall
    have hs : Function.Surjective (fun v ↦ (old v).as) := by
      intro x
      obtain ⟨v, hv⟩ := hall (Codiscrete.mk x)
      exact ⟨v, congrArg Codiscrete.as hv⟩
    exact (not_lt_of_ge (hD.trans (Cardinal.mk_le_of_surjective hs)))
      ((hasCardinalLT_iff_cardinal_mk_lt _ _).1 hL.vertices)
  obtain ⟨d, hd⟩ := hfresh
  obtain ⟨p, hp⟩ := hC.extend hL (i ≫ fst _ _)
  obtain ⟨q, hmono, hi, _, htag⟩ := exists_mono_rightCone_codiscrete_of_fresh i p hp d hd
  have hκ := hC.isRegular.aleph0_le
  have hpoint : IsKappaSmall (Δ[0] : SSet.{u}) Cardinal.aleph0.{u} :=
    (isKappaSmall_aleph0_iff _).2 inferInstance
  refine ⟨q, hmono, hi, hasCardinalLT_nonDegenerate_of_epi (Subcomplex.toRange q)
    (hL.join hκ (hpoint.of_le hκ)), ?_⟩
  rw [htag]
  exact hd

end LeanFormalizations.Quasicategories
