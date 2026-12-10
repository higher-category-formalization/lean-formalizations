module

public import LeanFormalizations.Quasicategories.FiberSquares
public import LeanFormalizations.Quasicategories.StableQuasicategories

/-!
# Suspension and loop squares

The span for a suspension repeats an arrow into zero, and the cospan for a
loop repeats an arrow out of zero. Their universal extensions in a stable
quasicategory are bicartesian. See Lurie, *Higher Algebra*, §1.1.2, and
Cnossen, *Stable Homotopy Theory and Higher Algebra*, Definition 4.1.6 and
Lemma 4.1.7.
-/

@[expose] public section

open CategoryTheory Limits Opposite
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

variable {X : SSet.{u}}

/-- A cospan made of two copies of the same edge. -/
noncomputable def loopCospan (e : X _⦋1⦌) : (Λ[2, 2] : SSet.{u}) ⟶ X :=
  SSet.horn₂₂.isPushout.desc (SSet.yonedaEquiv.symm e) (SSet.yonedaEquiv.symm e) rfl

/-- Both legs of the cospan are the supplied edge. -/
theorem loopCospan_legs (e : X _⦋1⦌) :
    SSet.horn₂₂.ι₀₂ ≫ loopCospan e = SSet.yonedaEquiv.symm e ∧
    SSet.horn₂₂.ι₁₂ ≫ loopCospan e = SSet.yonedaEquiv.symm e :=
  ⟨SSet.horn₂₂.isPushout.inl_desc _ _ _, SSet.horn₂₂.isPushout.inr_desc _ _ _⟩

/-- A span made of two copies of the same edge. -/
noncomputable def suspensionSpan (e : X _⦋1⦌) : (Λ[2, 0] : SSet.{u}) ⟶ X :=
  SSet.horn₂₀.isPushout.desc (SSet.yonedaEquiv.symm e) (SSet.yonedaEquiv.symm e) rfl

/-- Both legs of the span are the supplied edge. -/
theorem suspensionSpan_legs (e : X _⦋1⦌) :
    SSet.horn₂₀.ι₀₁ ≫ suspensionSpan e = SSet.yonedaEquiv.symm e ∧
    SSet.horn₂₀.ι₀₂ ≫ suspensionSpan e = SSet.yonedaEquiv.symm e :=
  ⟨SSet.horn₂₀.isPushout.inl_desc _ _ _, SSet.horn₂₀.isPushout.inr_desc _ _ _⟩

private theorem loopCospan_zero_corner (e : X _⦋1⦌) :
    (loopCospan e).app (op ⦋0⦌) (SSet.horn.const 0 2 1 (op ⦋0⦌)) = X.δ 1 e := by
  let v : (Δ[1] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 0
  have hv : SSet.horn₂₂.ι₁₂.app (op ⦋0⦌) v =
      SSet.horn.const 0 2 1 (op ⦋0⦌) := by
    apply Subtype.ext
    apply SSet.stdSimplex.ext
    intro j
    fin_cases j
    decide
  have hf : SSet.stdSimplex.objEquiv v = SimplexCategory.δ (1 : Fin 2) := by
    ext j
    fin_cases j
    decide
  have h := ConcreteCategory.congr_hom (congr_app (loopCospan_legs e).2 (op ⦋0⦌)) v
  simpa only [NatTrans.comp_app, comp_apply, hv, SSet.yonedaEquiv_symm_app, hf,
    SimplicialObject.δ] using h

private theorem suspensionSpan_zero_corner (e : X _⦋1⦌) :
    (suspensionSpan e).app (op ⦋0⦌) (SSet.horn.const 0 0 2 (op ⦋0⦌)) = X.δ 0 e := by
  let v : (Δ[1] : SSet.{u}) _⦋0⦌ := SSet.stdSimplex.obj₀Equiv.symm 1
  have hv : SSet.horn₂₀.ι₀₂.app (op ⦋0⦌) v =
      SSet.horn.const 0 0 2 (op ⦋0⦌) := by
    apply Subtype.ext
    apply SSet.stdSimplex.ext
    intro j
    fin_cases j
    decide
  have hf : SSet.stdSimplex.objEquiv v = SimplexCategory.δ (0 : Fin 2) := by
    ext j
    fin_cases j
    decide
  have h := ConcreteCategory.congr_hom (congr_app (suspensionSpan_legs e).2 (op ⦋0⦌)) v
  simpa only [NatTrans.comp_app, comp_apply, hv, SSet.yonedaEquiv_symm_app, hf,
    SimplicialObject.δ] using h

/-- Every vertex has a loop square at the specified zero, and it is also a pushout. -/
theorem IsStableQuasicategory.exists_loopSquare (hX : IsStableQuasicategory X)
    {z : X _⦋0⦌} (hz : IsZero X z) (x : X _⦋0⦌) :
    ∃ e : X _⦋1⦌, X.δ 1 e = z ∧ X.δ 0 e = x ∧
      ∃ c : (leftJoinExtensions (loopCospan e)) _⦋0⦌,
        IsFiberSquare (loopCospan e) c ∧
          IsPushoutSquare ((squareConeEquiv X).symm ⟨loopCospan e, c⟩) := by
  obtain ⟨e, he₁, he₀⟩ := hz.1.exists_hom x
  obtain ⟨c, hc, hp⟩ := hX.exists_bicartesianCone (loopCospan e)
  refine ⟨e, he₁, he₀, c, ⟨?_, hc⟩, hp⟩
  rw [loopCospan_zero_corner, he₁]
  exact hz

/-- Every vertex has a suspension square at the specified zero, and it is also a pullback. -/
theorem IsStableQuasicategory.exists_suspensionSquare (hX : IsStableQuasicategory X)
    {z : X _⦋0⦌} (hz : IsZero X z) (x : X _⦋0⦌) :
    ∃ e : X _⦋1⦌, X.δ 1 e = x ∧ X.δ 0 e = z ∧
      ∃ c : (joinExtensions (suspensionSpan e)) _⦋0⦌,
        IsCofiberSquare (suspensionSpan e) c ∧
          IsPullbackSquare ((squareCoconeEquiv X).symm ⟨suspensionSpan e, c⟩) := by
  obtain ⟨e, he₁, he₀⟩ := hz.2.exists_hom x
  obtain ⟨c, hp, hc⟩ := hX.exists_bicartesianCocone (suspensionSpan e)
  refine ⟨e, he₁, he₀, c, ⟨?_, hc⟩, hp⟩
  rw [suspensionSpan_zero_corner, he₀]
  exact hz

end LeanFormalizations.Quasicategories
