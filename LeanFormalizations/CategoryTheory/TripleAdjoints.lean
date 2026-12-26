module

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate

/-!
# A triple of adjoints: the actual counit and unit are conjugate

Riehl–Verity, Elements of ∞-Category Theory, Lemma B.3.9 (author
pre-publication PDF pp.443–444, printed pp.429–430). With path-order
composition, i ≫ l is left adjoint to i ≫ r. The supplied counit of
l ⊣ i and the supplied unit of i ⊣ r are actual conjugate cells.
They are invertible simultaneously; their inverses are also conjugate.
The inverse counit has source the identity (the local source typo is
reported in HCF Hub #4397). No replacement adjunction is chosen.
-/


public section

open CategoryTheory Bicategory
open scoped CategoryTheory.Bicategory

noncomputable section

universe u v w

namespace LeanFormalizations.RVTripleAdjoints

section Generic

variable {B : Type u} [Bicategory.{w,v} B] {a b : B}
  {i : a ⟶ b} {l r : b ⟶ a}

/-- The literal conjugate, under the composite adjunction i≫l ⊣ i≫r
and the identity adjunction, of the supplied counit is the supplied unit.
The only triangle used is that of the first supplied adjunction. -/
theorem counit_conjugate_unit (L : Bicategory.Adjunction l i)
    (R : Bicategory.Adjunction i r) :
    conjugateEquiv (Bicategory.Adjunction.id a) (R.comp L) L.counit =
      R.unit := by
  rw [conjugateEquiv_apply']
  dsimp only [Bicategory.Adjunction.id, Bicategory.Adjunction.comp,
    Bicategory.Adjunction.compUnit]
  calc
    _ = R.unit ⊗≫ (rightZigzag L.unit L.counit ▷ r) ⊗≫ 𝟙 _ := by
      dsimp only [rightZigzag]
      bicategory
    _ = R.unit := by
      rw [L.right_triangle]
      bicategory

/-- B.3.9: invertibility of the two actual specified comparison cells
is equivalent. No full-faithfulness substitute or extra equivalence
hypothesis is used. -/
theorem counit_isIso_iff_unit (L : Bicategory.Adjunction l i)
    (R : Bicategory.Adjunction i r) :
    IsIso L.counit ↔ IsIso R.unit := by
  constructor
  · intro h
    let _ : IsIso L.counit := h
    rw [← counit_conjugate_unit L R]
    infer_instance
  · intro h
    let _ : IsIso (conjugateEquiv (Bicategory.Adjunction.id a)
        (R.comp L) L.counit) := by
      rw [counit_conjugate_unit L R]
      exact h
    exact conjugateEquiv_of_iso (Bicategory.Adjunction.id a) (R.comp L) L.counit

/-- The final printed assertion of B.3.9: the actual inverse counit
1_a → i≫l is conjugate to the actual inverse unit i≫r → 1_a,
with exactly the supplied composite adjunction. The previous equivalence
supplies either invertibility assumption from the other. -/
theorem inverse_counit_conjugate_inverse_unit
    (L : Bicategory.Adjunction l i) (R : Bicategory.Adjunction i r)
    [IsIso L.counit] [IsIso R.unit] :
    conjugateEquiv (R.comp L) (Bicategory.Adjunction.id a) (inv L.counit) =
      inv R.unit := by
  apply (cancel_mono R.unit).1
  calc
    _ = conjugateEquiv (R.comp L) (Bicategory.Adjunction.id a) (inv L.counit) ≫
        conjugateEquiv (Bicategory.Adjunction.id a) (R.comp L) L.counit := by
      rw [counit_conjugate_unit L R]
    _ = 𝟙 _ := by
      rw [conjugateEquiv_comp, IsIso.hom_inv_id, conjugateEquiv_id]
    _ = inv R.unit ≫ R.unit := (IsIso.inv_hom_id _).symm

end Generic

end LeanFormalizations.RVTripleAdjoints

end

end
