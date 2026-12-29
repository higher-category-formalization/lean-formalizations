module

public import LeanFormalizations.CategoryTheory.EilenbergZilberBoundary
public import Mathlib.CategoryTheory.Products.Basic

/-!
# Products of Eilenberg–Zilber categories

Cisinski, *Higher Categories and Homotopical Algebra*, Example 1.3.4.
Both arrow classes are componentwise, and degrees add. An arrow belongs
to the representable boundary when either component does.
-/

open CategoryTheory MorphismProperty

universe u v u' v'

namespace LeanFormalizations.EilenbergZilber

variable {A : Type u} [Category.{v} A] {B : Type u'} [Category.{v'} B]
variable (E : EilenbergZilber A) (F : EilenbergZilber B)

private def productClass (P : MorphismProperty A) (Q : MorphismProperty B) :
    MorphismProperty (A × B) :=
  P.inverseImage (CategoryTheory.Prod.fst A B) ⊓ Q.inverseImage (CategoryTheory.Prod.snd A B)

private theorem productIdentity {a b : A × B} (f : a ⟶ b)
    (h₁ : identities A f.1) (h₂ : identities B f.2) : identities (A × B) f := by
  obtain ⟨a₁, a₂⟩ := a
  obtain ⟨b₁, b₂⟩ := b
  obtain ⟨e₁, he₁⟩ := eqToHom_of_identity h₁
  obtain ⟨e₂, he₂⟩ := eqToHom_of_identity h₂
  change a₁ = b₁ at e₁
  change a₂ = b₂ at e₂
  subst b₁
  subst b₂
  have hf : f = 𝟙 (a₁, a₂) :=
    Prod.ext (eq_id_of_identity h₁) (eq_id_of_identity h₂)
  rw [hf]
  exact (identities _).id_mem _

private theorem productSplitEpi_iff {a b : A × B} (f : a ⟶ b) :
    IsSplitEpi f ↔ IsSplitEpi f.1 ∧ IsSplitEpi f.2 := by
  constructor
  · rintro ⟨⟨s, hs⟩⟩
    exact ⟨.mk' ⟨s.1, congrArg Prod.fst hs⟩, .mk' ⟨s.2, congrArg Prod.snd hs⟩⟩
  · rintro ⟨⟨⟨s, hs⟩⟩, ⟨⟨t, ht⟩⟩⟩
    exact .mk' ⟨(s, t), Prod.ext hs ht⟩

private def pairFactorization {a b : A × B} {f : a ⟶ b}
    (P : MapFactorizationData E.negative E.positive f.1)
    (Q : MapFactorizationData F.negative F.positive f.2) :
    MapFactorizationData (productClass E.negative F.negative)
      (productClass E.positive F.positive) f where
  Z := (P.Z, Q.Z)
  i := (P.i, Q.i)
  p := (P.p, Q.p)
  fac := Prod.ext P.fac Q.fac
  hi := ⟨P.hi, Q.hi⟩
  hp := ⟨P.hp, Q.hp⟩

private def fstFactorization {a b : A × B} {f : a ⟶ b}
    (P : MapFactorizationData (productClass E.negative F.negative)
      (productClass E.positive F.positive) f) :
    MapFactorizationData E.negative E.positive f.1 where
  Z := P.Z.1
  i := P.i.1
  p := P.p.1
  fac := congrArg Prod.fst P.fac
  hi := P.hi.1
  hp := P.hp.1

private def sndFactorization {a b : A × B} {f : a ⟶ b}
    (P : MapFactorizationData (productClass E.negative F.negative)
      (productClass E.positive F.positive) f) :
    MapFactorizationData F.negative F.positive f.2 where
  Z := P.Z.2
  i := P.i.2
  p := P.p.2
  fac := congrArg Prod.snd P.fac
  hi := P.hi.2
  hp := P.hp.2

/-- Cisinski Example 1.3.4. The actual category product has componentwise
positive and negative classes and the sum of the degrees. -/
public def product : EilenbergZilber (A × B) where
  positive := productClass E.positive F.positive
  negative := productClass E.negative F.negative
  degree a := E.degree a.1 + F.degree a.2
  positive_wide := by
    let := E.positive_wide
    let := F.positive_wide
    unfold productClass
    infer_instance
  negative_wide := by
    let := E.negative_wide
    let := F.negative_wide
    unfold productClass
    infer_instance
  positive_iso := by
    intro a b f hf
    let : IsIso f := hf
    exact ⟨E.positive_iso _ (inferInstanceAs (IsIso ((CategoryTheory.Prod.fst A B).map f))),
      F.positive_iso _ (inferInstanceAs (IsIso ((CategoryTheory.Prod.snd A B).map f)))⟩
  negative_iso := by
    intro a b f hf
    let : IsIso f := hf
    exact ⟨E.negative_iso _ (inferInstanceAs (IsIso ((CategoryTheory.Prod.fst A B).map f))),
      F.negative_iso _ (inferInstanceAs (IsIso ((CategoryTheory.Prod.snd A B).map f)))⟩
  degree_iso e := congrArg₂ Nat.add (E.degree_iso ((CategoryTheory.Prod.fst A B).mapIso e))
    (F.degree_iso ((CategoryTheory.Prod.snd A B).mapIso e))
  positive_degree f hf hn := by
    by_cases h : identities A f.1
    · exact Nat.add_lt_add_of_le_of_lt (E.degree_le_of_positive hf.1)
        (F.positive_degree f.2 hf.2 (fun k => hn (productIdentity f h k)))
    · exact Nat.add_lt_add_of_lt_of_le (E.positive_degree f.1 hf.1 h)
        (F.degree_le_of_positive hf.2)
  negative_degree f hf hn := by
    by_cases h : identities A f.1
    · exact Nat.add_lt_add_of_le_of_lt (E.degree_eq_of_identity h).symm.le
        (F.negative_degree f.2 hf.2 (fun k => hn (productIdentity f h k)))
    · have hlt := E.negative_degree f.1 hf.1 h
      by_cases k : identities B f.2
      · exact Nat.add_lt_add_of_lt_of_le hlt (F.degree_eq_of_identity k).symm.le
      · exact Nat.add_lt_add_of_lt_of_le hlt (F.negative_degree f.2 hf.2 k).le
  factorization f := by
    obtain ⟨P⟩ := E.factorization f.1
    obtain ⟨Q⟩ := F.factorization f.2
    exact ⟨pairFactorization E F P Q⟩
  factorization_unique P Q := by
    have h₁ := E.factorization_unique (fstFactorization E F P) (fstFactorization E F Q)
    have h₂ := F.factorization_unique (sndFactorization E F P) (sndFactorization E F Q)
    exact congrArg₂ (pairFactorization E F) h₁ h₂
  negative_split f h := (productSplitEpi_iff f).mpr
    ⟨E.negative_split f.1 h.1, F.negative_split f.2 h.2⟩
  negative_eq_of_same_sections {a b f g} hf hg h := by
    obtain ⟨⟨sf, hsf⟩⟩ := (E.negative_split f.1 hf.1).exists_splitEpi
    obtain ⟨⟨sg, hsg⟩⟩ := (E.negative_split g.1 hg.1).exists_splitEpi
    obtain ⟨⟨tf, htf⟩⟩ := (F.negative_split f.2 hf.2).exists_splitEpi
    obtain ⟨⟨tg, htg⟩⟩ := (F.negative_split g.2 hg.2).exists_splitEpi
    apply Prod.ext
    · apply E.negative_eq_of_same_sections hf.1 hg.1
      exact fun s => ⟨fun hs => congrArg Prod.fst ((h (s, tf)).mp (Prod.ext hs htf)),
        fun hs => congrArg Prod.fst ((h (s, tg)).mpr (Prod.ext hs htg))⟩
    · apply F.negative_eq_of_same_sections hf.2 hg.2
      exact fun t => ⟨fun ht => congrArg Prod.snd ((h (sf, t)).mp (Prod.ext hsf ht)),
        fun ht => congrArg Prod.snd ((h (sg, t)).mpr (Prod.ext hsg ht))⟩

/-- The degree on the category product is the sum of the two degrees. -/
public theorem product_degree (a : A × B) :
    (E.product F).degree a = E.degree a.1 + F.degree a.2 := by
  rfl

/-- The positive class of the product is the pair of positive classes. -/
public theorem product_positive_iff {a b : A × B} (f : a ⟶ b) :
    (E.product F).positive f ↔ E.positive f.1 ∧ F.positive f.2 :=
  Iff.rfl

/-- The negative class of the product is the pair of negative classes. -/
public theorem product_negative_iff {a b : A × B} (f : a ⟶ b) :
    (E.product F).negative f ↔ E.negative f.1 ∧ F.negative f.2 :=
  Iff.rfl

/-- The actual boundary of a product representable is detected by the
boundary of either factor. -/
public theorem mem_boundary_product_iff {a b : A × B} (f : a ⟶ b) :
    (E.product F).boundary b f ↔ E.boundary b.1 f.1 ∨ F.boundary b.2 f.2 := by
  rw [mem_boundary_iff_not_splitEpi, mem_boundary_iff_not_splitEpi,
    mem_boundary_iff_not_splitEpi, productSplitEpi_iff]
  exact not_and_or

end LeanFormalizations.EilenbergZilber
