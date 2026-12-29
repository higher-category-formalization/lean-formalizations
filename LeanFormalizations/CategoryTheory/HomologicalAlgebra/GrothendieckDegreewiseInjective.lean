module

public import LeanFormalizations.CategoryTheory.HomologicalAlgebra.GrothendieckKInjectiveResolution
public import Mathlib.Algebra.Homology.HomotopyCategory.HomComplexSingle

public section

open CategoryTheory Limits HomologicalComplex CochainComplex CochainComplex.HomComplex MorphismProperty
open scoped ZeroObject

namespace LeanFormalizations.HomologicalAlgebra

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C]

private noncomputable def identityConeMap {K L : CochainComplex C ℤ} (s : K ⟶ L) :
    mappingCone (𝟙 K) ⟶ mappingCone (𝟙 L) :=
  mappingCone.desc (𝟙 K) ((Cochain.ofHom s).comp (mappingCone.inl (𝟙 L)) (zero_add _))
    (s ≫ mappingCone.inr (𝟙 L)) (by simp)

private theorem inl_identityConeMap {K L : CochainComplex C ℤ} (s : K ⟶ L) (n : ℤ) :
    (mappingCone.inl (𝟙 K)).v (n + 1) n (by omega) ≫ (identityConeMap s).f n =
      s.f (n + 1) ≫ (mappingCone.inl (𝟙 L)).v (n + 1) n (by omega) := by
  simp [identityConeMap]

private theorem identityConeMap_mono {K L : CochainComplex C ℤ} (s : K ⟶ L)
    (hs : ∀ n, Mono (s.f n)) : Mono (identityConeMap s) := by
  apply mono_of_mono_f
  intro n
  have h₁ : (identityConeMap s).f n ≫ (mappingCone.fst (𝟙 L)).1.v n (n + 1) rfl =
      (mappingCone.fst (𝟙 K)).1.v n (n + 1) rfl ≫ s.f (n + 1) := by
    apply mappingCone.ext_from _ _ _ rfl
    · simp [reassoc_of% inl_identityConeMap s n]
    · simp [identityConeMap]
  have h₂ : (identityConeMap s).f n ≫ (mappingCone.snd (𝟙 L)).v n n (add_zero _) =
      (mappingCone.snd (𝟙 K)).v n n (add_zero _) ≫ s.f n := by
    apply mappingCone.ext_from _ _ _ rfl
    · simp [reassoc_of% inl_identityConeMap s n]
    · simp [identityConeMap]
  constructor
  intro A a b hab
  apply mappingCone.ext_to _ _ _ rfl
  · have := hs (n + 1)
    rw [← cancel_mono (s.f (n + 1)), Category.assoc, Category.assoc, ← h₁, ← Category.assoc,
      ← Category.assoc, hab]
  · have := hs n
    rw [← cancel_mono (s.f n), Category.assoc, Category.assoc, ← h₂, ← Category.assoc,
      ← Category.assoc, hab]

private theorem acyclic_identityCone (K : CochainComplex C ℤ) : (mappingCone (𝟙 K)).Acyclic := by
  have hz := (HomotopyCategory.isZero_quotient_obj_iff (mappingCone (𝟙 K))).2
    ⟨mappingCone.homotopyToZeroOfId K⟩
  exact (HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_acyclic _).1
    ((HomotopyCategory.subcategoryAcyclic C).prop_of_isZero hz)

/-- Fibrant objects for the acyclic monomorphisms have injective terms. Use
the identity cone on a single complex as the two-term test complex. -/
theorem injective_X_of_acyclicMonomorphisms_rlp (I : CochainComplex C ℤ)
    (hI : (acyclicMonomorphisms C).rlp (0 : I ⟶ 0)) (n : ℤ) : Injective (I.X n) where
  factors {A B} g f hf := by
    let S := singleFunctor C (n + 1)
    let K := S.obj A
    let L := S.obj B
    let s : K ⟶ L := S.map f
    let i := identityConeMap s
    have hs (k : ℤ) : Mono (s.f k) := by
      by_cases h : k = n + 1
      · subst k
        change Mono (((single C (.up ℤ) (n + 1)).map f).f (n + 1))
        rw [single_map_f_self]
        infer_instance
      · exact (isZero_single_obj_X _ _ _ _ h).mono _
    have hm : Mono i := identityConeMap_mono s hs
    have hq : QuasiIso i := (quasiIso_iff i).2 fun k ↦
      (quasiIsoAt_iff_exactAt i k (acyclic_identityCone K k)).2 (acyclic_identityCone L k)
    have hl : HasLiftingProperty i (0 : I ⟶ 0) :=
      hI i ((acyclicMonomorphisms_iff C i).2 ⟨hm, hq⟩)
    let α : Cochain K I (-1) := Cochain.fromSingleMk g (by omega)
    let β : K ⟶ I := Cocycle.homOf (Cocycle.mk (δ (-1) 0 α) 1 rfl (δ_δ _ _ _ _))
    have hβ : δ (-1) 0 α = Cochain.ofHom (𝟙 K ≫ β) := by simp [β]
    let u : mappingCone (𝟙 K) ⟶ I := mappingCone.desc (𝟙 K) α β hβ
    let sq : CommSq u i (0 : I ⟶ 0) (0 : mappingCone (𝟙 L) ⟶ 0) := ⟨by simp⟩
    let a := singleObjXSelf (.up ℤ) (n + 1) A
    let b := singleObjXSelf (.up ℤ) (n + 1) B
    let l (P : CochainComplex C ℤ) := (mappingCone.inl (𝟙 P)).v (n + 1) n (by omega)
    have hfac : i.f n ≫ sq.lift.f n = u.f n := congr_hom sq.fac_left n
    have hs' : f ≫ b.inv = a.inv ≫ s.f (n + 1) := by
      change f ≫ b.inv = a.inv ≫ ((single C (.up ℤ) (n + 1)).map f).f (n + 1)
      rw [single_map_f_self]
      simp [a, b]
    refine ⟨b.inv ≫ l L ≫ sq.lift.f n, ?_⟩
    have hn : l K ≫ i.f n = s.f (n + 1) ≫ l L := inl_identityConeMap s n
    rw [← Category.assoc f, hs']
    simp only [Category.assoc, ← reassoc_of% hn, hfac]
    simp [l, u, α, a]

variable [IsGrothendieckAbelian.{w} C]

/-- Functorial Stacks 079P on actual unbounded cochain complexes. The natural
replacement maps are monomorphic quasi-isomorphisms, and the replacements are
K-injective with injective terms. -/
theorem exists_functorial_kInjective_replacement :
    ∃ (R : CochainComplex C ℤ ⥤ CochainComplex C ℤ) (η : 𝟭 _ ⟶ R),
      ∀ K, Mono (η.app K) ∧ QuasiIso (η.app K) ∧ (R.obj K).IsKInjective ∧
        ∀ n, Injective ((R.obj K).X n) := by
  have := acyclicMonomorphisms_hasFunctorialFactorization (C := C)
  let W := acyclicMonomorphisms C
  let data := functorialFactorizationData W W.rlp
  let T : CochainComplex C ℤ ⥤ Arrow (CochainComplex C ℤ) := {
    obj K := Arrow.mk (0 : K ⟶ 0)
    map f := Arrow.homMk f (𝟙 _) (by simp)
    map_id _ := by ext <;> rfl
    map_comp _ _ := by ext <;> simp }
  let η : 𝟭 _ ⟶ T ⋙ data.Z := {
    app K := data.i.app (T.obj K)
    naturality _ _ f := data.i.naturality (T.map f) }
  refine ⟨T ⋙ data.Z, η, fun K ↦ ?_⟩
  have hp : data.p.app (T.obj K) = 0 := (isZero_zero _).eq_of_tgt _ _
  have hR : W.rlp (0 : data.Z.obj (T.obj K) ⟶ 0) := hp ▸ data.hp (T.obj K)
  have ⟨hm, hq⟩ := (acyclicMonomorphisms_iff C _).1 (data.hi (T.obj K))
  exact ⟨hm, hq, isKInjective_of_acyclicMonomorphisms_rlp _ hR,
    injective_X_of_acyclicMonomorphisms_rlp _ hR⟩

/-- A resolution with degreewise injective terms, extracted from the functorial
replacement. -/
theorem exists_mono_quasiIso_isKInjective_injective_terms (K : CochainComplex C ℤ) :
    ∃ (I : CochainComplex C ℤ) (f : K ⟶ I),
      Mono f ∧ QuasiIso f ∧ I.IsKInjective ∧ ∀ n, Injective (I.X n) := by
  obtain ⟨R, η, h⟩ := exists_functorial_kInjective_replacement (C := C)
  exact ⟨R.obj K, η.app K, h K⟩

#print axioms injective_X_of_acyclicMonomorphisms_rlp
#print axioms exists_functorial_kInjective_replacement
#print axioms exists_mono_quasiIso_isKInjective_injective_terms

end LeanFormalizations.HomologicalAlgebra
