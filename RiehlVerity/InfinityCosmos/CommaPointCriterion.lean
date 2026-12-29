module

public import RiehlVerity.InfinityCosmos.InitialElementCriterion
public import RiehlVerity.InfinityCosmos.RightCommaClassification
public import RiehlVerity.InfinityCosmos.CommaRightSection
public import RiehlVerity.InfinityCosmos.CommaLeftSection
public import RiehlVerity.InfinityCosmos.SlicedCosmos
public import RiehlVerity.InfinityCosmos.RepresentableEquivalenceClosure
public import RiehlVerity.InfinityCosmos.CotensorRestrictionIsofibration

/-!
# Comma projections detect terminal and initial elements

Riehl–Verity, *Elements*, [Exercise 4.1.i][e] and [Proposition 4.3.13][p].
Apply the adjunction criterion in the enriched slice over the actual product.
One of the two representations has invertible projection because its comma
is taken in a terminal object. The other projection is then an equivalence
precisely when the two representations are equivalent over their base.

[e]: https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=118
[p]: https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=130

Mathlib (Apache-2.0, see `LICENSES/Mathlib-Apache-2.0.txt`):
[base change of an isomorphism](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/IsPullback/Basic.lean#L141-L145)
by Kim Morrison, Joël Riou and Calle Sönne and
[binary product projections](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/BinaryProducts/BinaryFan.lean#L196-L219)
by Kim Morrison and Bhavik Mehta.
-/

@[expose] public section

open CategoryTheory Limits SimplicialCategory
open scoped Simplicial

universe v u

namespace LeanFormalizations.InfinityCosmos.CommaPointCriterion

open HomotopyTwoCategory

noncomputable section

variable {D : Type u} [Category.{v} D] [SimplicialCategory D] {T A B : D}
    (K : InfinityCosmos D) (hT : IsTerminal T) (a : T ⟶ A)

/-- In the slice, comparison with any invertible projection tests exactly
whether the other projection is a representable equivalence. -/
private theorem compare (p q : K.Slice B) (hq : IsIso q.projection) :
    Nonempty (Bicategory.Equivalence (of p) (of q)) ↔ IsRepresentableEquivalence p.projection := by
  have test (f : p ⟶ q) : IsRepresentableEquivalence p.projection ↔
      IsRepresentableEquivalence f := by
    rw [Slice.equivalence_iff, ← Slice.triangle f]
    exact (representableEquivalences D).postcomp_iff (W' := representableEquivalences D)
      f.left q.projection (IsRepresentableEquivalence.of_isIso _)
  constructor
  · rintro ⟨e⟩
    exact (test e.hom).mpr (isRepresentableEquivalence_of_inverse (Slice.sliced K B)
      (g := e.inv) e.unit e.counit)
  · intro h
    let f : p ⟶ q := Slice.homMk (p.projection ≫ inv q.projection) (by simp)
    obtain ⟨g, ⟨η⟩, ⟨ε⟩⟩ :=
      (isRepresentableEquivalence_iff_exists_inverse (Slice.sliced K B) f).mp ((test f).mp h)
    exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit η ε⟩

include hT in
private theorem over_terminal (f : A ⟶ T) (g : B ⟶ T) :
    IsIso (commaProjection K f g) := by
  let : HasBinaryProducts D := SimplicialBinaryProduct.hasBinaryProducts K
  refine (comma_isPullback K f g).isIso_fst_of_isIso ?_
  let u := isTerminal_cotensor K hT Δ[1]
  refine ⟨⟨u.from (T ⨯ T), u.hom_ext _ _, ?_⟩⟩
  exact prod.hom_ext (hT.hom_ext _ _) (hT.hom_ext _ _)

/-- Elements 4.3.13(i). The domain projection out of A ↓ a. -/
theorem terminal_iff :
    IsTerminalElement hT (ofHom a) ↔
      K.isofibrations (commaP0 K (𝟙 A) a) ∧ IsRepresentableEquivalence (commaP0 K (𝟙 A) a) := by
  let : HasBinaryProducts D := SimplicialBinaryProduct.hasBinaryProducts K
  have hs : IsIso (prod.snd : T ⨯ A ⟶ A) :=
    (BinaryFan.isLimit_iff_isIso_snd hT (BinaryFan.mk prod.fst prod.snd)).mp ⟨prodIsProd T A⟩
  have test := compare K (rightRepresentation K a) (leftRepresentation K (hT.from A))
    (over_terminal K hT (hT.from A) (𝟙 T))
  rw [and_iff_right (CommaLeftSection.isofibration_p₀ K a (𝟙 A)), IsTerminalElement,
    adjunction_iff_commaEquivalence]
  have eq : commaProjection K (𝟙 A) a ≫ prod.snd = commaP0 K (𝟙 A) a := by
    rw [commaProjection_eq_prod_lift, prod.lift_snd]
  rw [← eq]
  refine Iff.trans ?_ (test.trans ((representableEquivalences D).postcomp_iff
    (W' := representableEquivalences D) (commaProjection K (𝟙 A) a) prod.snd
    (IsRepresentableEquivalence.of_isIso _)).symm)
  constructor <;> rintro ⟨e⟩ <;>
    exact ⟨Bicategory.Equivalence.mkOfAdjointifyCounit e.counit.symm e.unit.symm⟩

/-- Elements 4.3.13(ii). The codomain projection out of a ↓ A. -/
theorem initial_iff :
    IsInitialElement hT (ofHom a) ↔
      K.isofibrations (commaP1 K a (𝟙 A)) ∧ IsRepresentableEquivalence (commaP1 K a (𝟙 A)) := by
  let : HasBinaryProducts D := SimplicialBinaryProduct.hasBinaryProducts K
  have hf : IsIso (prod.fst : A ⨯ T ⟶ A) :=
    (BinaryFan.isLimit_iff_isIso_fst hT (BinaryFan.mk prod.fst prod.snd)).mp ⟨prodIsProd A T⟩
  rw [and_iff_right (CommaRightSection.isofibration_p₁ K a (𝟙 A)), IsInitialElement,
    adjunction_iff_commaEquivalence]
  have eq : commaProjection K a (𝟙 A) ≫ prod.fst = commaP1 K a (𝟙 A) := by
    rw [commaProjection_eq_prod_lift, prod.lift_fst]
  rw [← eq]
  exact (compare K (leftRepresentation K a) (rightRepresentation K (hT.from A))
    (over_terminal K hT (𝟙 T) (hT.from A))).trans
    ((representableEquivalences D).postcomp_iff (W' := representableEquivalences D)
      (commaProjection K a (𝟙 A)) prod.fst (IsRepresentableEquivalence.of_isIso _)).symm

end

end LeanFormalizations.InfinityCosmos.CommaPointCriterion
