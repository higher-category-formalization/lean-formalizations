module

public import LeanFormalizations.CategoryTheory.EilenbergZilberBoundary
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic

/-!
# Eilenberg–Zilber structures on categories of elements

Cisinski, *Higher Categories and Homotopical Algebra*, Example 1.3.3.
The positive and negative maps and the degree are pulled back from the
original category. The corresponding boundary sieve pulls back as well.
-/

open CategoryTheory MorphismProperty

universe u v u' v'

namespace LeanFormalizations.EilenbergZilber

variable {A : Type u} [Category.{v} A] {D : Type u'} [Category.{v'} D]
variable (E : EilenbergZilber A) {S : A ⥤ D} {Y : D}

private theorem identity_of_left_identity {a b : CostructuredArrow S Y} (f : a ⟶ b)
    (h : identities A f.left) : identities (CostructuredArrow S Y) f := by
  obtain ⟨e, he⟩ := eqToHom_of_identity h
  have hab := CostructuredArrow.obj_ext a b e (by rw [← he]; exact f.w)
  subst b
  have hf : f = 𝟙 a := CostructuredArrow.hom_ext _ _ (by simpa using he)
  rw [hf]
  exact (identities _).id_mem _

private def sectionOfLeft {a b : CostructuredArrow S Y} (f : a ⟶ b)
    (s : b.left ⟶ a.left) (hs : s ≫ f.left = 𝟙 b.left) : b ⟶ a :=
  CostructuredArrow.homMk s (by
    rw [← f.w, ← Category.assoc, ← S.map_comp, hs, S.map_id, Category.id_comp])

private theorem isSplitEpi_iff_left {a b : CostructuredArrow S Y} (f : a ⟶ b) :
    IsSplitEpi f ↔ IsSplitEpi f.left := by
  constructor
  · rintro ⟨⟨s, hs⟩⟩
    exact .mk' ⟨s.left, congrArg (fun k : b ⟶ b => k.left) hs⟩
  · rintro ⟨⟨s, hs⟩⟩
    exact .mk' ⟨sectionOfLeft f s hs, CostructuredArrow.hom_ext _ _ hs⟩

private def projectFactorization {a b : CostructuredArrow S Y} {f : a ⟶ b}
    (P : MapFactorizationData (E.negative.inverseImage (CostructuredArrow.proj S Y))
      (E.positive.inverseImage (CostructuredArrow.proj S Y)) f) :
    MapFactorizationData E.negative E.positive f.left where
  Z := P.Z.left
  i := P.i.left
  p := P.p.left
  fac := congrArg (fun k : a ⟶ b => k.left) P.fac
  hi := P.hi
  hp := P.hp

private def liftFactorization {a b : CostructuredArrow S Y} (f : a ⟶ b)
    (P : MapFactorizationData E.negative E.positive f.left) :
    MapFactorizationData (E.negative.inverseImage (CostructuredArrow.proj S Y))
      (E.positive.inverseImage (CostructuredArrow.proj S Y)) f where
  Z := CostructuredArrow.mk (S.map P.p ≫ b.hom)
  i := CostructuredArrow.homMk P.i (by
    change S.map P.i ≫ S.map P.p ≫ b.hom = a.hom
    rw [← Category.assoc, ← S.map_comp, P.fac]
    exact f.w)
  p := CostructuredArrow.homMk' b P.p
  fac := CostructuredArrow.hom_ext _ _ P.fac
  hi := P.hi
  hp := P.hp

private theorem factorization_eq_of_components {a b : CostructuredArrow S Y} {f : a ⟶ b}
    {P Q : MapFactorizationData (E.negative.inverseImage (CostructuredArrow.proj S Y))
      (E.positive.inverseImage (CostructuredArrow.proj S Y)) f}
    (hZ : P.Z = Q.Z) (hi : P.i ≫ eqToHom hZ = Q.i)
    (hp : eqToHom hZ ≫ Q.p = P.p) : P = Q := by
  cases P
  cases Q
  cases hZ
  simp only [eqToHom_refl, Category.comp_id] at hi
  simp only [eqToHom_refl, Category.id_comp] at hp
  cases hi
  cases hp
  rfl

private theorem liftFactorization_project {a b : CostructuredArrow S Y} {f : a ⟶ b}
    (P : MapFactorizationData (E.negative.inverseImage (CostructuredArrow.proj S Y))
      (E.positive.inverseImage (CostructuredArrow.proj S Y)) f) :
    liftFactorization E f (projectFactorization E P) = P := by
  have hZ : (liftFactorization E f (projectFactorization E P)).Z = P.Z :=
    CostructuredArrow.obj_ext _ _ rfl (by
      change S.map (𝟙 P.Z.left) ≫ P.Z.hom = S.map P.p.left ≫ b.hom
      rw [S.map_id, Category.id_comp, P.p.w])
  apply factorization_eq_of_components E hZ
  · apply CostructuredArrow.hom_ext
    rw [CostructuredArrow.comp_left, CostructuredArrow.eqToHom_left]
    change P.i.left ≫ eqToHom (rfl : P.Z.left = P.Z.left) = P.i.left
    simp
  · apply CostructuredArrow.hom_ext
    rw [CostructuredArrow.comp_left, CostructuredArrow.eqToHom_left]
    change eqToHom (rfl : P.Z.left = P.Z.left) ≫ P.p.left = P.p.left
    simp

/-- A category of costructured arrows inherits the Eilenberg–Zilber structure
of its source. For the Yoneda embedding this is Cisinski's category of elements. -/
public def costructuredArrow (S : A ⥤ D) (Y : D) :
    EilenbergZilber (CostructuredArrow S Y) where
  positive := E.positive.inverseImage (CostructuredArrow.proj S Y)
  negative := E.negative.inverseImage (CostructuredArrow.proj S Y)
  degree a := E.degree a.left
  positive_wide := by
    let := E.positive_wide
    infer_instance
  negative_wide := by
    let := E.negative_wide
    infer_instance
  positive_iso _ _ f hf := by
    let : IsIso f := hf
    exact E.positive_iso _ (inferInstanceAs (IsIso ((CostructuredArrow.proj S Y).map f)))
  negative_iso _ _ f hf := by
    let : IsIso f := hf
    exact E.negative_iso _ (inferInstanceAs (IsIso ((CostructuredArrow.proj S Y).map f)))
  degree_iso e := E.degree_iso ((CostructuredArrow.proj S Y).mapIso e)
  positive_degree f hf hn := E.positive_degree _ hf (fun h => hn (identity_of_left_identity f h))
  negative_degree f hf hn := E.negative_degree _ hf (fun h => hn (identity_of_left_identity f h))
  factorization f := (E.factorization f.left).map (liftFactorization E f)
  factorization_unique P Q := by
    have h := E.factorization_unique (projectFactorization E P) (projectFactorization E Q)
    rw [← liftFactorization_project E P, ← liftFactorization_project E Q, h]
  negative_split f hf := isSplitEpi_iff_left f |>.mpr (E.negative_split f.left hf)
  negative_eq_of_same_sections {a b f g} hf hg h := by
    apply CostructuredArrow.hom_ext
    apply E.negative_eq_of_same_sections hf hg
    intro s
    constructor
    · intro hs
      let t := sectionOfLeft f s hs
      have ht : t ≫ f = 𝟙 b := CostructuredArrow.hom_ext _ _ hs
      exact congrArg (fun k : b ⟶ b => k.left) ((h t).mp ht)
    · intro hs
      let t := sectionOfLeft g s hs
      have ht : t ≫ g = 𝟙 b := CostructuredArrow.hom_ext _ _ hs
      exact congrArg (fun k : b ⟶ b => k.left) ((h t).mpr ht)

/-- The degree of a costructured arrow is the degree of its domain. -/
@[simp] public theorem costructuredArrow_degree (a : CostructuredArrow S Y) :
    (E.costructuredArrow S Y).degree a = E.degree a.left := by
  unfold costructuredArrow
  rfl

/-- Positive maps are the maps with positive underlying map. -/
@[simp] public theorem costructuredArrow_positive_iff {a b : CostructuredArrow S Y} (f : a ⟶ b) :
    (E.costructuredArrow S Y).positive f ↔ E.positive f.left := Iff.rfl

/-- Negative maps are the maps with negative underlying map. -/
@[simp] public theorem costructuredArrow_negative_iff {a b : CostructuredArrow S Y} (f : a ⟶ b) :
    (E.costructuredArrow S Y).negative f ↔ E.negative f.left := Iff.rfl

/-- A map in the category of elements lies in the actual representable
boundary exactly when its underlying map lies in the original boundary. -/
public theorem mem_boundary_costructuredArrow_iff {a b : CostructuredArrow S Y} (f : a ⟶ b) :
    (E.costructuredArrow S Y).boundary b f ↔ E.boundary b.left f.left := by
  rw [mem_boundary_iff_not_splitEpi, mem_boundary_iff_not_splitEpi, isSplitEpi_iff_left]

end LeanFormalizations.EilenbergZilber
