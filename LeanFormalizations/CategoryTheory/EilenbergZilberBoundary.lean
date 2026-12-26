module

public import LeanFormalizations.CategoryTheory.EilenbergZilberSkeleton
public import LeanFormalizations.CategoryTheory.PresheafRelativeCylinder
public import Mathlib.CategoryTheory.Sites.Sieves.Presheaf
public import Mathlib.CategoryTheory.Subfunctor.Image

/-!
# The boundary of an Eilenberg–Zilber representable

Cisinski, *Higher Categories and Homotopical Algebra*, 1.3.7 and 5.1.6.
The boundary is the actual sieve of maps factoring through smaller degree.
The strict Eilenberg–Zilber decomposition identifies degenerate sections
that agree on this boundary.
-/

@[expose] public section

open CategoryTheory Opposite MorphismProperty HomotopicalAlgebra
open LeanFormalizations.PresheafCylinder

universe u v w

namespace LeanFormalizations.EilenbergZilber

variable {A : Type u} [Category.{v} A] (E : EilenbergZilber A)

private theorem negative_of_identity_positive {a b : A} {f : a ⟶ b}
    (P : MapFactorizationData E.negative E.positive f) (hp : identities A P.p) :
    E.negative f := by
  obtain ⟨c, q, p, fac, hq, _⟩ := P
  obtain ⟨e, he⟩ := eqToHom_of_identity hp
  change c = b at e
  change p = eqToHom e at he
  subst c
  have h : q = f := by simpa only [he, eqToHom_refl, Category.comp_id] using fac
  exact h ▸ hq

/-- A split epimorphism in an Eilenberg–Zilber category lies in the negative
subcategory. Strict factorization of the section followed by the negative
factor reduces the two positive factors to identities. -/
theorem negative_of_splitEpi {a b : A} (f : a ⟶ b) (hf : IsSplitEpi f) : E.negative f := by
  obtain ⟨⟨s, hs⟩⟩ := hf.exists_splitEpi
  obtain ⟨P⟩ := E.factorization f
  obtain ⟨Q⟩ := E.factorization (s ≫ P.i)
  have : E.negative.IsMultiplicative := E.negative_wide
  have : E.positive.IsMultiplicative := E.positive_wide
  let R : MapFactorizationData E.negative E.positive (𝟙 b) :=
    ⟨Q.Z, Q.i, Q.p ≫ P.p,
      by rw [← Category.assoc, Q.fac, Category.assoc, P.fac, hs],
      Q.hi, E.positive.comp_mem _ _ Q.hp P.hp⟩
  let T : MapFactorizationData E.negative E.positive (𝟙 b) :=
    ⟨b, 𝟙 b, 𝟙 b, Category.id_comp _, E.negative.id_mem b, E.positive.id_mem b⟩
  have he : Q.Z = b := congrArg MapFactorizationData.Z (E.factorization_unique R T)
  have hle : E.degree b ≤ E.degree P.Z :=
    (Nat.le_of_eq (congrArg E.degree he).symm).trans (E.degree_le_of_positive Q.hp)
  refine E.negative_of_identity_positive P ?_
  by_contra hne
  exact (Nat.not_lt_of_ge hle) (E.positive_degree P.p P.hp hne)

/-- Cisinski's boundary of a representable, as the actual sieve of maps
factoring through an object of strictly smaller degree. -/
def boundary (a : A) : Sieve a where
  arrows _ f := ∃ c : A, E.degree c < E.degree a ∧
    ∃ g : _ ⟶ c, ∃ h : c ⟶ a, g ≫ h = f
  downward_closed := by
    rintro b d f ⟨c, hc, g, h, rfl⟩ k
    exact ⟨c, hc, k ≫ g, h, Category.assoc _ _ _⟩

/-- A map is in the boundary exactly when it is not a split epimorphism. -/
theorem mem_boundary_iff_not_splitEpi {a b : A} (f : b ⟶ a) :
    E.boundary a f ↔ ¬ IsSplitEpi f := by
  constructor
  · rintro ⟨c, hc, g, h, rfl⟩ hsplit
    obtain ⟨⟨s, hs⟩⟩ := hsplit.exists_splitEpi
    have hsplit' : IsSplitEpi h := .mk' ⟨s ≫ g, by rwa [Category.assoc]⟩
    have hneg := E.negative_of_splitEpi h hsplit'
    by_cases he : identities A h
    · exact (Nat.ne_of_lt hc) (E.degree_eq_of_identity he)
    · exact (Nat.not_lt_of_ge (le_of_lt hc)) (E.negative_degree h hneg he)
  · intro h
    obtain ⟨P⟩ := E.factorization f
    refine ⟨P.Z, E.positive_degree P.p P.hp ?_, P.i, P.p, P.fac⟩
    intro he
    exact h (E.negative_split f (E.negative_of_identity_positive P he))

/-- The actual boundary is the largest proper sieve of the representable.
Via the sieve–subfunctor correspondence this is its maximal proper subpresheaf. -/
theorem boundary_isGreatest_proper (a : A) :
    IsGreatest {S : Sieve a | S ≠ ⊤} (E.boundary a) := by
  constructor
  · intro h
    have hi := Sieve.id_mem_iff_eq_top.mpr h
    exact ((E.mem_boundary_iff_not_splitEpi (𝟙 a)).mp hi) (.mk' ⟨𝟙 a, Category.id_comp _⟩)
  · intro S hS b f hf
    refine (E.mem_boundary_iff_not_splitEpi f).mpr ?_
    intro hsplit
    obtain ⟨⟨s, hs⟩⟩ := hsplit.exists_splitEpi
    exact hS (Sieve.id_mem_iff_eq_top.mp (hs ▸ S.downward_closed hf s))

/-- A representable at degree zero has empty boundary. -/
theorem boundary_eq_bot_of_degree_zero {a : A} (ha : E.degree a = 0) : E.boundary a = ⊥ := by
  apply bot_unique
  rintro b f ⟨c, hc, _, _, _⟩
  exact (Nat.not_lt_zero _ (ha ▸ hc)).elim

private theorem decomposition_degree_lt (F : Aᵒᵖ ⥤ Type w)
    {a : A} {x : F.obj (op a)} (hx : ¬ E.Nondegenerate F x) (P : E.Decomposition F x) :
    E.degree P.shape < E.degree a := by
  obtain ⟨b, p, y, hp, hy, hxy⟩ := P
  refine E.negative_degree p hp ?_
  intro he
  obtain ⟨e, e_p⟩ := eqToHom_of_identity he
  change a = b at e
  subst b
  have h : y = x := by simpa only [e_p, eqToHom_refl, restrict_id] using hxy
  exact hx (h ▸ hy)

private theorem restrict_generator_of_agree (F : Aᵒᵖ ⥤ Type w)
    {a : A} {x y : F.obj (op a)} (P : E.Decomposition F x) (Q : E.Decomposition F y)
    (hd : E.degree P.shape < E.degree a)
    (h : ∀ {b : A} (f : b ⟶ a), E.boundary a f → restrict F f x = restrict F f y)
    {s : P.shape ⟶ a} (hs : s ≫ P.degeneracy = 𝟙 P.shape) :
    restrict F (s ≫ Q.degeneracy) Q.generator = P.generator := by
  have hb : E.boundary a s := ⟨P.shape, hd, 𝟙 _, s, Category.id_comp _⟩
  calc
    restrict F (s ≫ Q.degeneracy) Q.generator = restrict F s y := by
      rw [restrict_comp, Q.restrict_eq]
    _ = restrict F s x := (h s hb).symm
    _ = restrict F s (restrict F P.degeneracy P.generator) :=
      congrArg (restrict F s) P.restrict_eq.symm
    _ = P.generator := by rw [← restrict_comp, hs, restrict_id]

/-- Two degenerate presheaf elements with equal restrictions on the actual
boundary sieve of their shape are equal. -/
theorem eq_of_degenerate_of_agree_on_boundary (F : Aᵒᵖ ⥤ Type w)
    {a : A} {x y : F.obj (op a)} (hx : ¬ E.Nondegenerate F x) (hy : ¬ E.Nondegenerate F y)
    (h : ∀ {b : A} (f : b ⟶ a), E.boundary a f → restrict F f x = restrict F f y) :
    x = y := by
  obtain ⟨P, -, -⟩ := E.existsUnique_decomposition F x
  obtain ⟨Q, -, -⟩ := E.existsUnique_decomposition F y
  obtain ⟨hxy, _⟩ := E.decomposition_eq_of_section_comparisons F P Q
    (fun _ hs ↦ E.restrict_generator_of_agree F P Q (E.decomposition_degree_lt F hx P) h hs)
    (fun _ hs ↦ E.restrict_generator_of_agree F Q P (E.decomposition_degree_lt F hy Q)
      (fun f hf ↦ (h f hf).symm) hs)
  exact hxy

/-- The same restrictions are expressed by equality after precomposition with
the actual lifted representable boundary inclusion. -/
theorem eq_of_degenerate_of_boundary_restriction
    {F : Aᵒᵖ ⥤ Type (max w v)} {a : A} (x y : uliftYoneda.{w}.obj a ⟶ F)
    (hx : ¬ E.Nondegenerate F (uliftYonedaEquiv x))
    (hy : ¬ E.Nondegenerate F (uliftYonedaEquiv y))
    (h : (E.boundary a).uliftFunctorInclusion ≫ x = (E.boundary a).uliftFunctorInclusion ≫ y) :
    x = y := by
  apply uliftYonedaEquiv.injective
  apply E.eq_of_degenerate_of_agree_on_boundary F hx hy
  intro b f hf
  let r : ((E.boundary a).uliftFunctor.{w}).obj (op b) := ULift.up ⟨f, hf⟩
  have hr := congrArg (fun η ↦ η.app (op b) r) h
  change x.app (op b) (ULift.up f) = y.app (op b) (ULift.up f) at hr
  have hxy (z : uliftYoneda.{w}.obj a ⟶ F) :
      restrict F f (uliftYonedaEquiv z) = z.app (op b) (ULift.up f) := by
    calc
      restrict F f (uliftYonedaEquiv z) =
          uliftYonedaEquiv (uliftYoneda.map f ≫ z) :=
        uliftYonedaEquiv_naturality z f.op
      _ = z.app (op b) (ULift.up f) := by
        rw [uliftYonedaEquiv_comp, uliftYonedaEquiv_uliftYoneda_map]
  rw [hxy, hxy]
  exact hr

/-- Cisinski 5.1.6. Boundary-homotopic degenerate sections are equal. This
uses the same-boundary clause of the source relation, without fibrancy. -/
theorem eq_of_degenerate_of_boundaryHomotopic
    [ModelCategory (Aᵒᵖ ⥤ Type (max w v))]
    (I : RelativeCylinderData (Aᵒᵖ ⥤ Type (max w v)))
    {F : Aᵒᵖ ⥤ Type (max w v)} {a : A} {x y : uliftYoneda.{w}.obj a ⟶ F}
    (hx : ¬ E.Nondegenerate F (uliftYonedaEquiv x))
    (hy : ¬ E.Nondegenerate F (uliftYonedaEquiv y))
    (h : I.BoundaryHomotopic (E.boundary a).uliftFunctorInclusion x y) :
    x = y :=
  E.eq_of_degenerate_of_boundary_restriction x y hx hy h.1

/-- The range of the actual boundary inclusion is the skeleton of the
representable formed from objects of degree strictly below that of `a`. -/
theorem range_boundary_inclusion_eq_skeletonLT (a : A) :
    Subfunctor.range ((E.boundary a).uliftFunctorInclusion.{w}) =
      skeletonLT E (uliftYoneda.{w}.obj a) (E.degree a) := by
  ext b f
  constructor
  · rintro ⟨⟨⟨g, hg⟩⟩, rfl⟩
    obtain ⟨c, hdegree, i, j, hij⟩ := hg
    exact ⟨c, i, ULift.up j, hdegree, congrArg ULift.up hij⟩
  · rintro ⟨c, i, j, hdegree, hij⟩
    exact ⟨ULift.up ⟨f.down, c, hdegree, i, j.down, congrArg ULift.down hij⟩, rfl⟩

/-- The boundary presheaf identifies with Cisinski's skeletal boundary. -/
noncomputable def boundaryIsoSkeletonLT (a : A) :
    (E.boundary a).uliftFunctor.{w} ≅
      (skeletonLT E (uliftYoneda.{w}.obj a) (E.degree a)).toFunctor :=
  asIso (Subfunctor.toRange (E.boundary a).uliftFunctorInclusion.{w}) ≪≫
    eqToIso (congrArg Subfunctor.toFunctor (range_boundary_inclusion_eq_skeletonLT E a))

/-- The comparison identifies the actual maps into the representable. -/
theorem boundaryIsoSkeletonLT_hom_ι (a : A) :
    (boundaryIsoSkeletonLT E a).hom ≫
      (skeletonLT E (uliftYoneda.{w}.obj a) (E.degree a)).ι =
        (E.boundary a).uliftFunctorInclusion.{w} := by
  have transport_inclusion {G H : Subfunctor (uliftYoneda.{w}.obj a)} (h : G = H) :
      eqToHom (congrArg Subfunctor.toFunctor h) ≫ H.ι = G.ι := by
    subst H
    simp
  simp only [boundaryIsoSkeletonLT, Iso.trans_hom, asIso_hom, eqToIso.hom, Category.assoc]
  rw [transport_inclusion (range_boundary_inclusion_eq_skeletonLT E a), Subfunctor.toRange_ι]

end LeanFormalizations.EilenbergZilber
