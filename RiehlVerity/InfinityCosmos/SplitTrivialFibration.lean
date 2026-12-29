module

public import RiehlVerity.InfinityCosmos.CoherentEndpointPair
public import RiehlVerity.InfinityCosmos.TrivialFibrationPullback
public import RiehlVerity.InfinityCosmos.RepresentableEquivalenceOfInverse

import LeanFormalizations.Quasicategories.TrivialFibrationIsoClasses

/-!
# Splittings of trivial fibrations

Riehl–Verity, *Elements*, [Lemma 1.2.18][rv]. Applying the representable
out of B and evaluating a simplicial section at the identity gives a
strict section of p. For any such section, lift the two endpoints in
the representable out of E over the fixed vertex p. Transposition gives
a coherent homotopy in the original cosmos, with a strict equation over B.

Conversely the forward edge of the coherent isomorphism witnesses an
invertible 2-cell. Thus the given section is an equivalence inverse.
The isofibration hypothesis enters the reverse implication only when
asserting that the resulting equivalence is a trivial fibration.

[rv]: https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=36

Uses Mathlib's [preimage of an isomorphism][pre] by Kim Morrison
and [homotopy category composition][ho] by Mario Carneiro, Emily Riehl
and Joël Riou, under Apache-2.0 (see `LICENSES/Mathlib-Apache-2.0.txt`).

[pre]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Functor/FullyFaithful.lean#L110-L117
[ho]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/HomotopyCat.lean#L573-L580
-/

@[expose] public section

open CategoryTheory Enriched SimplicialCategory MonoidalCategory CartesianMonoidalCategory SSet
open scoped Simplicial

universe v u

namespace LeanFormalizations.InfinityCosmos

open HomotopyTwoCategory SimplicialCotensor

noncomputable section

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] (K : InfinityCosmos C)
    {X E B : C} {p : E ⟶ B}

/-- A strict section with the ordered coherent homotopy from the identity to the
section after projection, constant after postcomposition with p. -/
structure SplitFiberHomotopy (p : E ⟶ B) where
  sectionMap : B ⟶ E
  section_eq : sectionMap ≫ p = 𝟙 B
  homotopy : E ⟶ (K.cotensor coherentIso E).obj
  source : homotopy ≫ K.coherentSourceEvaluation E = 𝟙 E
  target : homotopy ≫ K.coherentTargetEvaluation E = p ≫ sectionMap
  over : homotopy ≫ (K.cotensor coherentIso E).postcompose (K.cotensor coherentIso B) p =
    p ≫ (K.cotensor coherentIso B).diagonal

private theorem vertex_post (f : X ⟶ E) (p : E ⟶ B) :
    eHomEquiv SSet.{v} f ≫ (eCoyoneda SSet.{v} X).map p = eHomEquiv SSet.{v} (f ≫ p) := by
  change eHomEquiv SSet.{v} f ≫ eHomWhiskerLeft SSet.{v} X p = _
  rw [eHomWhiskerLeft, eHomEquiv_comp, unitors_inv_equal, rightUnitor_inv_comp_tensorHom_assoc]

/-- Lift the vertex of the identity of B. -/
theorem exists_section_of_trivialFibration (hp : K.isofibrations p)
    (he : IsRepresentableEquivalence p) : ∃ s : B ⟶ E, s ≫ p = 𝟙 B := by
  obtain ⟨r, _, hr, _⟩ := exists_coherentSection_of_rlp_monomorphisms
    (K.representable_rlp_monomorphisms_of_trivialFibration hp he B)
  refine ⟨(eHomEquiv SSet.{v}).symm (eHomEquiv SSet.{v} (𝟙 B) ≫ r), ?_⟩
  apply (eHomEquiv SSet.{v}).injective
  erw [← vertex_post, Equiv.apply_symm_apply, Category.assoc, hr, Category.comp_id]

/-- Every chosen strict section of a trivial fibration extends to relative splitting data. -/
theorem splitFiberHomotopy_of_section (hp : K.isofibrations p)
    (he : IsRepresentableEquivalence p) (s : B ⟶ E) (hs : s ≫ p = 𝟙 B) :
    ∃ d : SplitFiberHomotopy K p, d.sectionMap = s := by
  obtain ⟨H, h₀, h₁, hbase⟩ :=
    exists_coherentHomotopy_over_of_rlp_monomorphisms
      (K.representable_rlp_monomorphisms_of_trivialFibration hp he E)
      (f := eHomEquiv SSet.{v} (𝟙 E)) (g := eHomEquiv SSet.{v} (p ≫ s))
      (b := eHomEquiv SSet.{v} p) (by erw [vertex_post, Category.id_comp])
      (by erw [vertex_post, Category.assoc, hs, Category.comp_id])
  let T := K.cotensor coherentIso E
  let U := K.cotensor coherentIso B
  let a := (T.homEquiv E).symm ((λ_ coherentIso.{v}).inv ≫ H)
  have ha : T.homEquiv E a = (λ_ coherentIso.{v}).inv ≫ H := Equiv.apply_symm_apply _ _
  refine ⟨⟨s, hs, a, ?_, ?_, ?_⟩, rfl⟩
  · apply (homEquiv' E E).injective
    rw [← K.coherentSourceEvaluation_homEquiv, ha]
    exact congrArg (SSet.unitHomEquiv _) h₀
  · apply (homEquiv' E E).injective
    rw [← K.coherentTargetEvaluation_homEquiv, ha]
    exact congrArg (SSet.unitHomEquiv _) h₁
  · apply (U.homEquiv E).injective
    rw [homEquiv_apply, homEquiv_apply, eHomWhiskerRight_comp, eHomWhiskerRight_comp,
      eval_postcompose_assoc, eHom_whisker_exchange, eval_diagonal_assoc,
      ← Category.assoc, ← homEquiv_apply, ha]
    erw [Category.assoc]
    change (λ_ coherentIso.{v}).inv ≫ H ≫ (eCoyoneda SSet.{v} E).map p = _
    erw [hbase, ← Category.assoc,
      isTerminalTensorUnit.hom_ext ((λ_ coherentIso.{v}).inv ≫ fst _ _) (toUnit coherentIso)]
    congr 1
    ext n x
    exact (congrArg (fun q ↦ q.app n ((eHomEquiv SSet.{v} p).app n x))
      (e_comp_id SSet.{v} E B)).symm

/-- The invertible 2-cell of the splitting uses the given section and the forward edge. -/
def SplitFiberHomotopy.inverseIso (d : SplitFiberHomotopy K p) :
    𝟙 (of E) ≅ ofHom p ≫ ofHom d.sectionMap := by
  let a := (K.cotensor coherentIso E).homEquiv E d.homotopy
  have h₀ : a.app _ coherentIso.x₀ = homEquiv' E E (𝟙 E) :=
    (K.coherentSourceEvaluation_homEquiv E d.homotopy).trans (congrArg (homEquiv' E E) d.source)
  have h₁ : a.app _ coherentIso.x₁ = homEquiv' E E (p ≫ d.sectionMap) :=
    (K.coherentTargetEvaluation_homEquiv E d.homotopy).trans (congrArg (homEquiv' E E) d.target)
  apply (homFunctor E E).preimageIso
  change HomotopyCategory.mk (homEquiv' E E (𝟙 E)) ≅
    HomotopyCategory.mk (homEquiv' E E (p ≫ d.sectionMap))
  rw [← h₀, ← h₁]
  let t := coherentIso.invStructHom.map a
  exact ⟨HomotopyCategory.homMk (coherentIso.hom.map a), HomotopyCategory.homMk t.inv,
    (HomotopyCategory.homMk_comp_homMk t.homInvId).trans (HomotopyCategory.homMk_id _),
    (HomotopyCategory.homMk_comp_homMk t.invHomId).trans (HomotopyCategory.homMk_id _)⟩

/-- A split fiber homotopy equivalence is a representable equivalence. -/
theorem isRepresentableEquivalence_of_splitFiberHomotopy (d : SplitFiberHomotopy K p) :
    IsRepresentableEquivalence p :=
  isRepresentableEquivalence_of_inverse K (d.inverseIso K) (eqToIso d.section_eq)

/-- Elements 1.2.18. Among isofibrations, the trivial ones are exactly those
admitting split fiber homotopy data. -/
theorem trivialFibration_iff_splitFiberHomotopy (hp : K.isofibrations p) :
    IsRepresentableEquivalence p ↔ Nonempty (SplitFiberHomotopy K p) := by
  constructor
  · intro he
    obtain ⟨s, hs⟩ := K.exists_section_of_trivialFibration hp he
    obtain ⟨d, _⟩ := K.splitFiberHomotopy_of_section hp he s hs
    exact ⟨d⟩
  · rintro ⟨d⟩
    exact K.isRepresentableEquivalence_of_splitFiberHomotopy d

end

end LeanFormalizations.InfinityCosmos
