module

public import Mathlib.CategoryTheory.MorphismProperty.Factorization
public import Mathlib.CategoryTheory.MorphismProperty.Composition
public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.Data.Nat.Find

/-!
# Eilenberg–Zilber decomposition of a presheaf section

Cisinski, *Higher Categories and Homotopical Algebra*, Definition 1.3.1
and Lemma 1.3.6. The two wide subcategories use Mathlib's morphism
properties. The decomposition of a section retains the actual inverse
map and the nondegenerate section, with strict uniqueness.
-/

@[expose] public section

open CategoryTheory Opposite MorphismProperty

universe u v w

namespace LeanFormalizations

/-- The two wide subcategories, degree and axioms EZ0–EZ3 of Cisinski 1.3.1.
The factorization is strictly unique, and inverse maps are determined
by their actual sets of sections. -/
structure EilenbergZilber (A : Type u) [Category.{v} A] where
  positive : MorphismProperty A
  negative : MorphismProperty A
  degree : A → ℕ
  positive_wide : positive.IsMultiplicative
  negative_wide : negative.IsMultiplicative
  positive_iso : isomorphisms A ≤ positive
  negative_iso : isomorphisms A ≤ negative
  degree_iso {a b : A} (e : a ≅ b) : degree a = degree b
  positive_degree {a b : A} (f : a ⟶ b) (hf : positive f) (hne : ¬ identities A f) :
    degree a < degree b
  negative_degree {a b : A} (f : a ⟶ b) (hf : negative f) (hne : ¬ identities A f) :
    degree b < degree a
  factorization {a b : A} (f : a ⟶ b) : Nonempty (MapFactorizationData negative positive f)
  factorization_unique {a b : A} {f : a ⟶ b}
    (P Q : MapFactorizationData negative positive f) : P = Q
  negative_split {a b : A} (f : a ⟶ b) (hf : negative f) : IsSplitEpi f
  negative_eq_of_same_sections {a b : A} {f g : a ⟶ b}
    (hf : negative f) (hg : negative g)
    (h : ∀ s : b ⟶ a, s ≫ f = 𝟙 b ↔ s ≫ g = 𝟙 b) : f = g

namespace EilenbergZilber

variable {A : Type u} [Category.{v} A] (E : EilenbergZilber A)

/-- An actual identity has the same degree at source and target. -/
theorem degree_eq_of_identity {a b : A} {f : a ⟶ b} (hf : identities A f) :
    E.degree a = E.degree b := by cases hf; rfl

/-- Positive maps weakly increase degree. -/
theorem degree_le_of_positive {a b : A} {f : a ⟶ b} (hf : E.positive f) :
    E.degree a ≤ E.degree b := by
  by_cases hi : identities A f
  · exact le_of_eq (E.degree_eq_of_identity hi)
  · exact le_of_lt (E.positive_degree f hf hi)

/-- An identity between named objects determines an equality of those objects. -/
theorem eqToHom_of_identity {a b : A} {f : a ⟶ b} (hf : identities A f) :
    ∃ h : a = b, f = eqToHom h := by
  cases hf
  exact ⟨rfl, rfl⟩

/-- The identity property on an endomorphism gives the literal identity map. -/
theorem eq_id_of_identity {a : A} {f : a ⟶ a} (hf : identities A f) :
    f = 𝟙 a := by
  obtain ⟨h, e⟩ := eqToHom_of_identity hf
  simpa using e

/-- Restriction of a presheaf element along the specified arrow. -/
def restrict (F : Aᵒᵖ ⥤ Type w) {a b : A} (f : a ⟶ b) (y : F.obj (op b)) :
    F.obj (op a) := F.map f.op y

@[simp]
theorem restrict_id (F : Aᵒᵖ ⥤ Type w) {a : A} (y : F.obj (op a)) :
    restrict F (𝟙 a) y = y := by simp [restrict]

@[simp]
theorem restrict_comp (F : Aᵒᵖ ⥤ Type w) {a b c : A}
    (f : a ⟶ b) (g : b ⟶ c) (y : F.obj (op c)) :
    restrict F (f ≫ g) y = restrict F f (restrict F g y) := by
  simp [restrict, Functor.map_comp]

/-- The element cannot be restricted from a section at a strictly smaller
degree, as in the nondegenerate clause of Cisinski 1.3.5. -/
def Nondegenerate (F : Aᵒᵖ ⥤ Type w) {a : A} (x : F.obj (op a)) : Prop :=
  ∀ {b : A} (f : a ⟶ b) (y : F.obj (op b)), E.degree b < E.degree a → restrict F f y ≠ x

/-- An actual inverse map and an actual nondegenerate generator of a section. -/
structure Decomposition (F : Aᵒᵖ ⥤ Type w) {a : A} (x : F.obj (op a)) where
  shape : A
  degeneracy : a ⟶ shape
  generator : F.obj (op shape)
  isNegative : E.negative degeneracy
  nondegenerate : E.Nondegenerate F generator
  restrict_eq : restrict F degeneracy generator = x

private theorem exists_decomposition (F : Aᵒᵖ ⥤ Type w) {a : A} (x : F.obj (op a)) :
    Nonempty (E.Decomposition F x) := by
  classical
  let available (n : ℕ) : Prop :=
    ∃ (b : A) (p : a ⟶ b) (y : F.obj (op b)), E.negative p ∧ restrict F p y = x ∧ E.degree b = n
  have has : ∃ n, available n := by
    have : E.negative.ContainsIdentities := E.negative_wide.toContainsIdentities
    exact ⟨E.degree a, a, 𝟙 a, x, E.negative.id_mem a, restrict_id F x, rfl⟩
  obtain ⟨b, p, y, hp, hx, hd⟩ := Nat.find_spec has
  refine ⟨⟨b, p, y, hp, ?_, hx⟩⟩
  intro c f z hlt hy
  obtain ⟨q⟩ := E.factorization f
  have hsmall : E.degree q.Z < E.degree b := (E.degree_le_of_positive q.hp).trans_lt hlt
  have : E.negative.IsStableUnderComposition := E.negative_wide.toIsStableUnderComposition
  have hnew : available (E.degree q.Z) :=
    ⟨q.Z, p ≫ q.i, restrict F q.p z, E.negative.comp_mem _ _ hp q.hi, by
      rw [restrict_comp F p q.i, ← restrict_comp F q.i q.p, q.fac, hy, hx], rfl⟩
  exact (Nat.not_lt_of_ge (Nat.find_min' has hnew)) (hd ▸ hsmall)

/-- An arrow along which a restriction is nondegenerate lies in the positive
subcategory. Its negative factor must be an identity. -/
theorem positive_of_restrict_nondegenerate (F : Aᵒᵖ ⥤ Type w)
    {a b : A} {x : F.obj (op a)} {y : F.obj (op b)} (f : a ⟶ b)
    (hx : E.Nondegenerate F x) (h : restrict F f y = x) : E.positive f := by
  obtain ⟨⟨c, p, i, fac, hp, hi⟩⟩ := E.factorization f
  have he : identities A p := by
    by_contra hne
    apply hx p (restrict F i y) (E.negative_degree p hp hne)
    rw [← restrict_comp, fac, h]
  obtain ⟨e, hep⟩ := eqToHom_of_identity he
  subst c
  have hf : f = i := by
    rw [hep] at fac
    simpa using fac.symm
  rw [hf]
  exact hi

private theorem restrict_section_eq (F : Aᵒᵖ ⥤ Type w) {a b c : A} {x : F.obj (op a)}
    {p : a ⟶ b} {q : a ⟶ c} {y : F.obj (op b)} {z : F.obj (op c)}
    (hp : restrict F p y = x) (hq : restrict F q z = x) {s : b ⟶ a}
    (hs : s ≫ p = 𝟙 b) : restrict F (s ≫ q) z = y := by
  rw [restrict_comp, hq, ← hp, ← restrict_comp, hs, restrict_id]

/-- If restrictions along the actual sections of each negative map recover the
other generator, the original elements and their dependent decompositions
are equal. -/
theorem decomposition_eq_of_section_comparisons (F : Aᵒᵖ ⥤ Type w) {a : A}
    {x₀ x₁ : F.obj (op a)} (P : E.Decomposition F x₀) (Q : E.Decomposition F x₁)
    (comparePQ : ∀ (s : P.shape ⟶ a), s ≫ P.degeneracy = 𝟙 P.shape →
      restrict F (s ≫ Q.degeneracy) Q.generator = P.generator)
    (compareQP : ∀ (s : Q.shape ⟶ a), s ≫ Q.degeneracy = 𝟙 Q.shape →
      restrict F (s ≫ P.degeneracy) P.generator = Q.generator) :
    ∃ h : x₀ = x₁, h ▸ P = Q := by
  obtain ⟨b, p, y, hp, hy, hx⟩ := P
  obtain ⟨c, q, z, hq, hz, hw⟩ := Q
  have forward (s : b ⟶ a) (hs : s ≫ p = 𝟙 b) : E.positive (s ≫ q) :=
    E.positive_of_restrict_nondegenerate F _ hy (comparePQ s hs)
  have backward (s : c ⟶ a) (hs : s ≫ q = 𝟙 c) : E.positive (s ≫ p) :=
    E.positive_of_restrict_nondegenerate F _ hz (compareQP s hs)
  obtain ⟨⟨s, hs⟩⟩ := (E.negative_split _ hp).exists_splitEpi
  obtain ⟨⟨t, ht⟩⟩ := (E.negative_split _ hq).exists_splitEpi
  have hd : E.degree b = E.degree c :=
    (E.degree_le_of_positive (forward s hs)).antisymm (E.degree_le_of_positive (backward t ht))
  have ident : identities A (s ≫ q) := by
    by_contra hne
    exact (Nat.ne_of_lt (E.positive_degree (s ≫ q) (forward s hs) hne)) hd
  obtain ⟨e, _⟩ := eqToHom_of_identity ident
  subst c
  have shares {p' q' : a ⟶ b} (h : ∀ r : b ⟶ a, r ≫ p' = 𝟙 b → E.positive (r ≫ q'))
      (r : b ⟶ a) (hr : r ≫ p' = 𝟙 b) : r ≫ q' = 𝟙 b := by
    apply eq_id_of_identity
    by_contra hne
    exact (lt_irrefl (E.degree b)) (E.positive_degree _ (h r hr) hne)
  have hpq := E.negative_eq_of_same_sections hp hq (fun r ↦
    ⟨shares forward r, shares backward r⟩)
  subst q
  have hzy := comparePQ s hs
  rw [hs, restrict_id] at hzy
  change z = y at hzy
  subst z
  refine ⟨hx.symm.trans hw, ?_⟩
  cases hx
  cases hw
  rfl

private theorem unique_decomposition (F : Aᵒᵖ ⥤ Type w) {a : A} {x : F.obj (op a)}
    (P Q : E.Decomposition F x) : P = Q := by
  obtain ⟨h, hpq⟩ := E.decomposition_eq_of_section_comparisons F P Q
    (fun _ hs ↦ restrict_section_eq F P.restrict_eq Q.restrict_eq hs)
    (fun _ hs ↦ restrict_section_eq F Q.restrict_eq P.restrict_eq hs)
  exact hpq

/-- Cisinski 1.3.6. A presheaf section has a unique decomposition into a
negative map and a nondegenerate section. The identity is allowed as the
negative map, including for a section that is already nondegenerate. -/
theorem existsUnique_decomposition (F : Aᵒᵖ ⥤ Type w) {a : A} (x : F.obj (op a)) :
    ∃! _ : E.Decomposition F x, True := by
  obtain ⟨P⟩ := E.exists_decomposition F x
  exact ⟨P, trivial, fun Q _ ↦ E.unique_decomposition F Q P⟩

end EilenbergZilber

end LeanFormalizations
