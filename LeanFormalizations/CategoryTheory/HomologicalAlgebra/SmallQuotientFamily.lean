module

public import LeanFormalizations.CategoryTheory.HomologicalAlgebra.SmallAcyclicSubcomplex
public import Mathlib.SetTheory.Cardinal.Order

public section

open CategoryTheory Limits Opposite

namespace LeanFormalizations.HomologicalAlgebra

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C]

private noncomputable def subobjectInDegree {K : CochainComplex C ℤ} (A : Subobject K) (n : ℤ) :
    Subobject (K.X n) := by
  have : Mono (A.arrow.f n) := (HomologicalComplex.eval C (.up ℤ) n).map_mono A.arrow
  exact Subobject.mk (A.arrow.f n)

private theorem subobjectInDegree_le {K : CochainComplex C ℤ} {A B : Subobject K}
    (h : ∀ n, subobjectInDegree A n ≤ subobjectInDegree B n) : A ≤ B := by
  have (n : ℤ) : Mono (A.arrow.f n) := (HomologicalComplex.eval C (.up ℤ) n).map_mono A.arrow
  have (n : ℤ) : Mono (B.arrow.f n) := (HomologicalComplex.eval C (.up ℤ) n).map_mono B.arrow
  dsimp only [subobjectInDegree] at h
  let φ (n : ℤ) : (A : CochainComplex C ℤ).X n ⟶ (B : CochainComplex C ℤ).X n :=
    (Subobject.underlyingIso (A.arrow.f n)).inv ≫
      Subobject.ofLE _ _ (h n) ≫ (Subobject.underlyingIso (B.arrow.f n)).hom
  have hφ (n : ℤ) : φ n ≫ B.arrow.f n = A.arrow.f n := by
    simp [φ, Subobject.underlyingIso_hom_comp_eq_mk]
  let f : (A : CochainComplex C ℤ) ⟶ (B : CochainComplex C ℤ) := {
    f := φ
    comm' := fun n m _ ↦ by
      apply (cancel_mono (B.arrow.f m)).mp
      calc
        (φ n ≫ (B : CochainComplex C ℤ).d n m) ≫ B.arrow.f m =
            (φ n ≫ B.arrow.f n) ≫ K.d n m := by
          rw [Category.assoc, ← B.arrow.comm, ← Category.assoc]
        _ = ((A : CochainComplex C ℤ).d n m ≫ φ m) ≫ B.arrow.f m := by
          rw [hφ, A.arrow.comm, Category.assoc, hφ] }
  exact Subobject.le_of_comm f (by ext n; exact hφ n)

/-- A uniform bound on the number of subobjects in each degree gives a uniform bound
on subcomplexes. A subcomplex is determined by its degreewise subobjects. -/
theorem exists_bound_subobjects_of_cochainComplex (κ : Cardinal.{w}) :
    ∃ μ : Cardinal.{w}, ∀ (K : CochainComplex C ℤ),
      (∀ n, HasCardinalLT (Subobject (K.X n)) κ) → HasCardinalLT (Subobject K) μ := by
  classical
  obtain ⟨μ, _, hμ⟩ := HasCardinalLT.exists_regular_cardinal.{w} (ℤ → κ.out)
  refine ⟨μ, fun K hK ↦ ?_⟩
  have h (n : ℤ) : Nonempty (Subobject (K.X n) ↪ κ.out) :=
    Cardinal.lift_mk_le'.mp (by simpa only [Cardinal.mk_out] using (hK n).le)
  let e (n : ℤ) := (h n).some
  apply hμ.of_injective (fun A n ↦ e n (subobjectInDegree A n))
  intro A B hab
  have hdeg (n : ℤ) : subobjectInDegree A n = subobjectInDegree B n :=
    (e n).injective (congrFun hab n)
  exact le_antisymm (subobjectInDegree_le (fun n ↦ (hdeg n).le))
    (subobjectInDegree_le (fun n ↦ (hdeg n).ge))

variable [IsGrothendieckAbelian.{w} C]

/-- All objects with a given subobject bound are covered by one small family
of quotients of a fixed coproduct. This is the small family in Stacks 079E
with the canonical upper bound on all the selected quotients. -/
theorem exists_bounded_quotient_family (κ : Cardinal.{w}) :
    ∃ (ι : Type w) (Y : ι → C) (μ : Cardinal.{w}),
      (∀ i, HasCardinalLT (Subobject (Y i)) μ) ∧
      ∀ X : C, HasCardinalLT (Subobject X) κ → ∃ i, Nonempty (Y i ≅ X) := by
  let G := separator C
  let P := ∐ fun _ : κ.out ↦ G
  let ι := Shrink.{w} (Subobject (op P))
  let S (i : ι) := (equivShrink (Subobject (op P))).symm i
  let Y (i : ι) := unop ((S i) : Cᵒᵖ)
  obtain ⟨μ, _, hμ⟩ := HasCardinalLT.exists_regular_cardinal.{w} (Subobject P)
  refine ⟨ι, Y, μ, ?_, fun X hX ↦ ?_⟩
  · intro i
    have : Epi ((S i).arrow.unop) := inferInstance
    exact hasCardinalLT_subobject_of_epi ((S i).arrow.unop) hμ
  · obtain ⟨e⟩ : Nonempty (Subobject X ↪ κ.out) :=
      Cardinal.lift_mk_le'.mp (by simpa only [Cardinal.mk_out] using hX.le)
    obtain ⟨f, hf⟩ := exists_epi_coproduct_comp (isSeparator_separator C) (𝟙 X) e
    have : Epi f := by simpa using hf
    let T := Subobject.mk f.op
    let i : ι := equivShrink (Subobject (op P)) T
    have hi : S i = T := (equivShrink (Subobject (op P))).symm_apply_apply T
    refine ⟨i, ⟨?_⟩⟩
    change unop ((S i) : Cᵒᵖ) ≅ X
    rw [hi]
    exact (Subobject.underlyingIso f.op).symm.unop

#print axioms exists_bound_subobjects_of_cochainComplex
#print axioms exists_bounded_quotient_family

end LeanFormalizations.HomologicalAlgebra
