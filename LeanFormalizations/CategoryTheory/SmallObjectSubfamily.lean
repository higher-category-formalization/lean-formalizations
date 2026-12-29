module

public import Mathlib.CategoryTheory.MorphismProperty.RetractArgument
public import Mathlib.CategoryTheory.SmallObject.IsCardinalForSmallObjectArgument

/-!
# Restricting a small-object cardinal to a subfamily

A relative complex on the smaller family is a complex on the larger family with
exactly the same ordinal diagram. Consequently a cardinal already verified for the
larger family works for the subfamily too. For a named family, retain its actual
indices (rather than the subtype of arrows) and the identity on the old source in
the small-object retract.
-/

@[expose] public section
open CategoryTheory Limits HomotopicalAlgebra MorphismProperty
universe w v u

namespace LeanFormalizations.SmallObjectSubfamily
variable {C : Type u} [Category.{v} C]
noncomputable section

/-- Change only the types of individual cells, retaining the same well-order, diagram,
old isomorphism and colimit inclusions. Batches, including empty ones, need not be split. -/
def changeCells {J : Type*} [LinearOrder J] [OrderBot J] [SuccOrder J] [WellFoundedLT J]
    {I K : Type*} {A B : I → C} {U V : K → C} {s : ∀ i, A i ⟶ B i} (t : ∀ k, U k ⟶ V k)
    (a : I → K) (ha : ∀ i, Arrow.mk (s i) ≅ Arrow.mk (t (a i))) {X Y : C} {f : X ⟶ Y}
    (c : RelativeCellComplex.{w} (fun _ : J ↦ s) f) : RelativeCellComplex.{w} (fun _ : J ↦ t) f where
  toTransfiniteCompositionOfShape := c.toTransfiniteCompositionOfShape
  attachCells j hj := (c.attachCells j hj).reindexCellTypes t a ha

/-- Monotonicity of the cardinal hypothesis in the generator family. In the smallness
of each domain the tested diagram is literally the same one before and after relabelling. -/
theorem cardinal_of_le {P Q : MorphismProperty C} (h : P ≤ Q) (κ : Cardinal.{w})
    [Fact κ.IsRegular] [OrderBot κ.ord.ToType] [Q.IsCardinalForSmallObjectArgument κ] :
    P.IsCardinalForSmallObjectArgument κ := by
  let a (i : P.toSet) : Q.toSet := ⟨i.val, h _ i.property⟩
  let := SmallObject.isSmall Q κ
  refine { isSmall := ⟨small_of_injective (f := a) (fun x y e ↦ Subtype.ext (congrArg (fun z : Q.toSet ↦ z.val) e))⟩
           locallySmall := SmallObject.locallySmall Q κ
           hasPushouts := SmallObject.hasPushouts Q κ
           hasCoproducts := SmallObject.hasCoproducts Q κ
           hasIterationOfShape := SmallObject.hasIterationOfShape Q κ
           preservesColimit := ?_ }
  intro A B X Y i hi f c
  exact SmallObject.preservesColimit Q κ i (h _ hi) f (changeCells Q.homFamily a (fun _ ↦ Iso.refl _) c)

/-- Realize a map of the left class as a retract of a literal cell complex on `cells`.
Both retract legs are identities on `X`, and the projection right leg is the small-object map. -/
theorem retract_literal {J : Type*} {A B : J → C} (cells : ∀ i, A i ⟶ B i) (κ : Cardinal.{w})
    [Fact κ.IsRegular] [OrderBot κ.ord.ToType] [(ofHoms cells).IsCardinalForSmallObjectArgument κ]
    {X Y : C} (f : X ⟶ Y) (hf : (ofHoms cells).rlp.llp f) :
    ∃ (c : RelativeCellComplex.{w} (fun _ : κ.ord.ToType ↦ cells) (SmallObject.ιObj (ofHoms cells) κ f))
      (r : RetractArrow f (SmallObject.ιObj (ofHoms cells) κ f)),
        r.i.left = 𝟙 X ∧ r.r.left = 𝟙 X ∧ r.r.right = SmallObject.πObj (ofHoms cells) κ f ∧
        c.F = (SmallObject.relativeCellComplexιObj (ofHoms cells) κ f).F := by
  let P := ofHoms cells
  have source (i : P.toSet) : ∃ n, Arrow.mk (P.homFamily i) = Arrow.mk (cells n) := (ofHoms_iff ..).1 i.property
  let c := changeCells cells (fun i ↦ (source i).choose) (fun i ↦ eqToIso (source i).choose_spec)
    (SmallObject.relativeCellComplexιObj P κ f)
  let := hf _ (SmallObject.rlp_πObj P κ f)
  exact ⟨c, RetractArrow.ofLeftLiftingProperty (SmallObject.ιObj_πObj P κ f), rfl, rfl, rfl, rfl⟩

end
end LeanFormalizations.SmallObjectSubfamily
