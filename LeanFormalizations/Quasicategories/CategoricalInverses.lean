module

public import LeanFormalizations.Quasicategories.CategoricalEquivalences
public import LeanFormalizations.Quasicategories.FunctionSpaceVertices

/-!
# Categorical inverses between quasicategories

Testing into the source picks an inverse up to isomorphism on one side. Testing
into the target and using injectivity gives the other side. The converse follows
by postcomposing those isomorphisms with arbitrary maps into the test quasicategory.
See [Florian Adler's Joyal equivalence lemma](https://github.com/FlorianAdler/inftyCats/blob/c9fe2f3b11f554c1ea2757be1bf64e3a21526a0e/Sections/inftyCats1-5.tex#L1169-L1177).
-/

@[expose] public section

open CategoryTheory MonoidalCategory MonoidalClosed Opposite
open scoped Simplicial

universe u

namespace SSet

/-- The isomorphism class of the vertex of the function space represented by a simplicial map. -/
noncomputable def functionSpaceIsoClass {A B : SSet.{u}} (f : A ⟶ B) :
    (hoFunctor ⋙ isomorphismClasses).obj ((ihom A).obj B) :=
  Quotient.mk _ (HomotopyCategory.mk (functionSpaceVertexEquiv A B f))

/-- Every isomorphism class of function-space vertices is represented by a simplicial map. -/
theorem functionSpaceIsoClass_surjective (A B : SSet.{u}) :
    Function.Surjective (functionSpaceIsoClass (A := A) (B := B)) := by
  intro x
  refine Quotient.inductionOn x ?_
  intro y
  induction y using HomotopyCategory.rec with
  | mk v =>
    refine ⟨(functionSpaceVertexEquiv A B).symm v, ?_⟩
    simp only [functionSpaceIsoClass, Equiv.apply_symm_apply]
    rfl

/-- Restriction of function-space isomorphism classes is induced by precomposition. -/
theorem pre_functionSpaceIsoClass {A B C : SSet.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    (hoFunctor ⋙ isomorphismClasses).map ((pre f).app C) (functionSpaceIsoClass g) =
      functionSpaceIsoClass (f ≫ g) := by
  change Quotient.mk _ (HomotopyCategory.mk
    (((pre f).app C).app (op ⦋0⦌) (functionSpaceVertexEquiv B C g))) = _
  rw [functionSpaceVertexEquiv_pre]
  rfl

/-- Mapping function-space isomorphism classes is induced by postcomposition. -/
theorem post_functionSpaceIsoClass {A B C : SSet.{u}} (f : A ⟶ B) (g : B ⟶ C) :
    (hoFunctor ⋙ isomorphismClasses).map ((ihom A).map g) (functionSpaceIsoClass f) =
      functionSpaceIsoClass (f ≫ g) := by
  change Quotient.mk _ (HomotopyCategory.mk
    (((ihom A).map g).app (op ⦋0⦌) (functionSpaceVertexEquiv A B f))) = _
  rw [functionSpaceVertexEquiv_post]
  rfl

/-- For existence of a two-sided inverse up to isomorphism of function-space
vertices, it suffices to test surjectivity into the source and injectivity
into the target. No horn-filling assumption is needed for this direction. -/
theorem exists_inverse_of_pre_surjective_injective {A B : SSet.{u}} (f : A ⟶ B)
    (hA : Function.Surjective ((hoFunctor ⋙ isomorphismClasses).map ((pre f).app A)))
    (hB : Function.Injective ((hoFunctor ⋙ isomorphismClasses).map ((pre f).app B))) :
    ∃ g : B ⟶ A,
      functionSpaceIsoClass (f ≫ g) = functionSpaceIsoClass (𝟙 A) ∧
      functionSpaceIsoClass (g ≫ f) = functionSpaceIsoClass (𝟙 B) := by
  obtain ⟨z, hz⟩ := hA (functionSpaceIsoClass (𝟙 A))
  obtain ⟨g, rfl⟩ := functionSpaceIsoClass_surjective B A z
  rw [pre_functionSpaceIsoClass] at hz
  refine ⟨g, hz, hB ?_⟩
  rw [pre_functionSpaceIsoClass, pre_functionSpaceIsoClass, Category.comp_id, ← Category.assoc,
    ← post_functionSpaceIsoClass, hz, post_functionSpaceIsoClass, Category.id_comp]

/-- A categorical equivalence of quasicategories has a two-sided inverse up to isomorphism in
the homotopy categories of the two function spaces, and conversely. -/
theorem categoricalEquivalences_iff_exists_inverse {A B : SSet.{u}} [Quasicategory A]
    [Quasicategory B] (f : A ⟶ B) :
    categoricalEquivalences f ↔ ∃ g : B ⟶ A,
      functionSpaceIsoClass (f ≫ g) = functionSpaceIsoClass (𝟙 A) ∧
      functionSpaceIsoClass (g ≫ f) = functionSpaceIsoClass (𝟙 B) := by
  constructor
  · intro hf
    exact exists_inverse_of_pre_surjective_injective f (hf A).surjective (hf B).injective
  · rintro ⟨g, hA, hB⟩ Q _
    let F := hoFunctor ⋙ isomorphismClasses
    have hleft : Function.LeftInverse (F.map ((pre g).app Q)) (F.map ((pre f).app Q)) := by
      intro z
      obtain ⟨k, rfl⟩ := functionSpaceIsoClass_surjective B Q z
      change (hoFunctor ⋙ isomorphismClasses).map ((pre g).app Q)
        ((hoFunctor ⋙ isomorphismClasses).map ((pre f).app Q) (functionSpaceIsoClass k)) = _
      rw [pre_functionSpaceIsoClass, pre_functionSpaceIsoClass, ← Category.assoc,
        ← post_functionSpaceIsoClass, hB, post_functionSpaceIsoClass, Category.id_comp]
    have hright : Function.RightInverse (F.map ((pre g).app Q)) (F.map ((pre f).app Q)) := by
      intro z
      obtain ⟨k, rfl⟩ := functionSpaceIsoClass_surjective A Q z
      change (hoFunctor ⋙ isomorphismClasses).map ((pre f).app Q)
        ((hoFunctor ⋙ isomorphismClasses).map ((pre g).app Q) (functionSpaceIsoClass k)) = _
      rw [pre_functionSpaceIsoClass, pre_functionSpaceIsoClass, ← Category.assoc,
        ← post_functionSpaceIsoClass, hA, post_functionSpaceIsoClass, Category.id_comp]
    exact ⟨hleft.injective, hright.surjective⟩

/-- A map of quasicategories is a categorical equivalence exactly when postcomposition
induces a bijection on the isomorphism classes of every simplicial function space. -/
theorem categoricalEquivalences_iff_postcomposition {A B : SSet.{u}} [Quasicategory A]
    [Quasicategory B] (f : A ⟶ B) :
    categoricalEquivalences f ↔ ∀ K : SSet.{u},
      Function.Bijective ((hoFunctor ⋙ isomorphismClasses).map ((ihom K).map f)) := by
  rw [categoricalEquivalences_iff_exists_inverse]
  constructor
  · rintro ⟨g, hA, hB⟩ K
    let F := hoFunctor ⋙ isomorphismClasses
    have hleft : Function.LeftInverse (F.map ((ihom K).map g)) (F.map ((ihom K).map f)) := by
      intro z
      obtain ⟨k, rfl⟩ := functionSpaceIsoClass_surjective K A z
      change (hoFunctor ⋙ isomorphismClasses).map ((ihom K).map g)
        ((hoFunctor ⋙ isomorphismClasses).map ((ihom K).map f) (functionSpaceIsoClass k)) = _
      rw [post_functionSpaceIsoClass, post_functionSpaceIsoClass, Category.assoc,
        ← pre_functionSpaceIsoClass, hA, pre_functionSpaceIsoClass, Category.comp_id]
    have hright : Function.RightInverse (F.map ((ihom K).map g)) (F.map ((ihom K).map f)) := by
      intro z
      obtain ⟨k, rfl⟩ := functionSpaceIsoClass_surjective K B z
      change (hoFunctor ⋙ isomorphismClasses).map ((ihom K).map f)
        ((hoFunctor ⋙ isomorphismClasses).map ((ihom K).map g) (functionSpaceIsoClass k)) = _
      rw [post_functionSpaceIsoClass, post_functionSpaceIsoClass, Category.assoc,
        ← pre_functionSpaceIsoClass, hB, pre_functionSpaceIsoClass, Category.comp_id]
    exact ⟨hleft.injective, hright.surjective⟩
  · intro h
    obtain ⟨z, hz⟩ := (h B).surjective (functionSpaceIsoClass (𝟙 B))
    obtain ⟨g, rfl⟩ := functionSpaceIsoClass_surjective B A z
    rw [post_functionSpaceIsoClass] at hz
    refine ⟨g, (h A).injective ?_, hz⟩
    rw [post_functionSpaceIsoClass, post_functionSpaceIsoClass, Category.id_comp, Category.assoc,
      ← pre_functionSpaceIsoClass, hz, pre_functionSpaceIsoClass, Category.comp_id]

end SSet
