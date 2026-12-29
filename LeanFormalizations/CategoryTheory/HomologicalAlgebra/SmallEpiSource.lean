module

public import Mathlib.CategoryTheory.Abelian.Subobject
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Basic
public import Mathlib.CategoryTheory.Subobject.HasCardinalLT

public section

open CategoryTheory Limits

namespace LeanFormalizations.HomologicalAlgebra

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Subobjects of the target of an epimorphism embed into subobjects of its source. -/
theorem hasCardinalLT_subobject_of_epi {X Y : C} (f : X ⟶ Y) [Epi f]
    {κ : Cardinal.{w}} (h : HasCardinalLT (Subobject X) κ) :
    HasCardinalLT (Subobject Y) κ := by
  apply h.of_injective (Subobject.pullback f).obj
  apply Function.LeftInverse.injective (g := (Subobject.«exists» f).obj)
  intro A
  have : StrongEpi (Subobject.pullbackπ f A) := strongEpi_of_epi _
  rw [Subobject.exists_eq_imageSubobject, ← (Subobject.isPullback f A).w,
    imageSubobject_comp_of_strongEpi, imageSubobject_mono, Subobject.mk_arrow]

/-- If the subobjects of the target embed into an index type, a coproduct of that
many copies of a generator maps into the source and surjects onto the target. -/
theorem exists_epi_coproduct_comp {G X Y : C} (hG : IsSeparator G)
    (p : X ⟶ Y) [Epi p] {ι : Type w} [HasCoproductsOfShape ι C]
    (e : Subobject Y ↪ ι) :
    ∃ f : (∐ fun _ : ι ↦ G) ⟶ X, Epi (f ≫ p) := by
  classical
  have chooseLift (A : Subobject Y) : ∃ g : G ⟶ X,
      A ≠ ⊤ → g ≫ p ≫ cokernel.π A.arrow ≠ 0 := by
    by_cases hA : A = ⊤
    · exact ⟨0, fun h ↦ (h hA).elim⟩
    · suffices ∃ g : G ⟶ X, g ≫ (p ≫ cokernel.π A.arrow) ≠ 0 from
        this.imp fun g hg _ ↦ hg
      by_contra! h
      have hz : p ≫ cokernel.π A.arrow = 0 :=
        hG.def _ 0 (fun g ↦ by simpa using h g)
      have : Epi A.arrow := Preadditive.epi_of_cokernel_zero (zero_of_epi_comp p hz)
      exact hA ((Subobject.isIso_arrow_iff_eq_top A).mp (isIso_of_mono_of_epi A.arrow))
  choose g hg using chooseLift
  let f : (∐ fun _ : ι ↦ G) ⟶ X := Sigma.desc (Function.extend e g (fun _ ↦ 0))
  refine ⟨f, ?_⟩
  let A := imageSubobject (f ≫ p)
  suffices A = ⊤ by
    have : IsIso A.arrow := (Subobject.isIso_arrow_iff_eq_top A).mpr this
    rw [← imageSubobject_arrow_comp (f ≫ p)]
    infer_instance
  by_contra hA
  apply hg A hA
  have hzero : (f ≫ p) ≫ cokernel.π A.arrow = 0 := by
    rw [← imageSubobject_arrow_comp (f ≫ p), Category.assoc, cokernel.condition, comp_zero]
  have hcomponent : Sigma.ι (fun _ : ι ↦ G) (e A) ≫ f = g A := by
    simpa only [f, Sigma.ι_comp_desc] using e.injective.extend_apply g (fun _ ↦ 0) A
  rw [← hcomponent, Category.assoc]
  simp [← Category.assoc f p, hzero]

variable [IsGrothendieckAbelian.{w} C]

/-- A fixed bound on the subobjects of the target of an epimorphism gives a
uniform bound for a subobject of the source still surjecting onto the target.
This is the cardinal-bound step in Stacks 079J. -/
theorem exists_bounded_subobject_epi (κ : Cardinal.{w}) :
    ∃ κ' : Cardinal.{w}, ∀ {X Y : C} (p : X ⟶ Y), Epi p →
      HasCardinalLT (Subobject Y) κ →
      ∃ A : Subobject X, HasCardinalLT (Subobject (A : C)) κ' ∧ Epi (A.arrow ≫ p) := by
  let G := separator C
  have hG : IsSeparator G := isSeparator_separator C
  obtain ⟨κ', _, hbound⟩ := HasCardinalLT.exists_regular_cardinal.{w}
    (Subobject (∐ fun _ : κ.out ↦ G))
  refine ⟨κ', ?_⟩
  intro X Y p hp hY
  have hle : Cardinal.lift.{w} (Cardinal.mk (Subobject Y)) ≤
      Cardinal.lift (Cardinal.mk κ.out) := by
    simpa only [Cardinal.mk_out] using (le_of_lt hY)
  obtain ⟨e⟩ := Cardinal.lift_mk_le'.mp hle
  obtain ⟨f, hf⟩ := exists_epi_coproduct_comp hG p e
  refine ⟨imageSubobject f, hasCardinalLT_subobject_of_epi (factorThruImageSubobject f) hbound, ?_⟩
  rw [← imageSubobject_arrow_comp f, Category.assoc] at hf
  exact epi_of_epi (factorThruImageSubobject f) _

#print axioms hasCardinalLT_subobject_of_epi
#print axioms exists_epi_coproduct_comp
#print axioms exists_bounded_subobject_epi

end LeanFormalizations.HomologicalAlgebra
