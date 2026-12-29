module

public import LeanFormalizations.CategoryTheory.HomologicalAlgebra.SmallQuotientFamily
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.CategoryTheory.Abelian.CommSq
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Kernels

public section

open CategoryTheory Limits HomologicalComplex

namespace LeanFormalizations.HomologicalAlgebra

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- In a short exact sequence of cochain complexes with acyclic quotient, the
first morphism is a quasi-isomorphism. -/
theorem quasiIso_of_shortExact_of_acyclic {S : ShortComplex (CochainComplex C ℤ)}
    (hS : S.ShortExact) (h : S.X₃.Acyclic) : QuasiIso S.f := by
  rw [quasiIso_iff]
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  have he : Epi (homologyMap S.f n) :=
    (hS.homology_exact₂ n).epi_f ((h n).isZero_homology.eq_of_tgt _ _)
  have hm : Mono (homologyMap S.f n) :=
    (hS.homology_exact₁ (n - 1) n (ComplexShape.up_mk _ _ (by omega))).mono_g
      ((h (n - 1)).isZero_homology.eq_of_src _ _)
  exact isIso_of_mono_of_epi _

/-- A monomorphism of cochain complexes is a quasi-isomorphism precisely when
its actual categorical cokernel is acyclic. -/
theorem quasiIso_iff_acyclic_cokernel {K L : CochainComplex C ℤ} (f : K ⟶ L) [Mono f] :
    QuasiIso f ↔ (cokernel f).Acyclic := by
  have hS : (ShortComplex.mk f (cokernel.π f) (cokernel.condition f)).ShortExact :=
    { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel f) }
  exact ⟨hS.acyclic_X₃, quasiIso_of_shortExact_of_acyclic hS⟩

/-- The pushout of a monomorphic quasi-isomorphism of cochain complexes is
again a monomorphic quasi-isomorphism. -/
theorem quasiIso_of_isPushout {A B X Y : CochainComplex C ℤ}
    {f : A ⟶ B} {i : A ⟶ X} {g : B ⟶ Y} {j : X ⟶ Y}
    (sq : IsPushout f i g j) [Mono f] (hf : QuasiIso f) : QuasiIso j := by
  have := (MorphismProperty.monomorphisms _).of_isPushout sq.flip (show Mono f from inferInstance)
  have : Mono j := this
  have hi := isIso_cokernel_map_of_isPushout sq
  exact (quasiIso_iff_acyclic_cokernel j).2 (fun n ↦
    (((quasiIso_iff_acyclic_cokernel f).1 hf) n).of_iso (asIso (cokernel.map _ _ _ _ sq.w)))

variable [IsGrothendieckAbelian.{w} C]

/-- If the quotient of an inclusion contains a nonzero acyclic subcomplex, the
inclusion can be strictly enlarged by pushing out a uniformly bounded
monomorphic quasi-isomorphism. -/
theorem exists_bounded_acyclic_quotient_step :
    ∃ μ : Cardinal.{w}, ∀ (X : CochainComplex C ℤ) (A : Subobject X),
      A ≠ ⊤ → QuasiIso A.arrow →
      ∃ (A' : Subobject X) (h : A < A') (U V : CochainComplex C ℤ)
        (f : U ⟶ V) (t : U ⟶ A) (g : V ⟶ A'),
        Mono f ∧ QuasiIso f ∧ HasCardinalLT (Subobject V) μ ∧
          IsPushout t f (Subobject.ofLE A A' h.le) g := by
  obtain ⟨κ, hκ⟩ := exists_small_nonzero_acyclic_subcomplex (C := C)
  obtain ⟨κ', hκ'⟩ := exists_bound_subobjects_of_cochainComplex (C := C) κ
  obtain ⟨μ, hμ⟩ := exists_bounded_subobject_epi (C := CochainComplex C ℤ) κ'
  refine ⟨μ, fun X A hA hqa ↦ ?_⟩
  let p := cokernel.π A.arrow
  have hnonzero : ¬ IsZero (cokernel A.arrow) := by
    intro hz
    have : Epi A.arrow := Preadditive.epi_of_cokernel_zero (hz.eq_of_tgt p 0)
    exact hA ((Subobject.isIso_arrow_iff_eq_top A).1 (isIso_of_mono_of_epi _))
  obtain ⟨B, b, hb, hB, hBz, _, hBb⟩ :=
    hκ _ ((quasiIso_iff_acyclic_cokernel _).1 hqa) hnonzero
  let q₀ := pullback.snd p b
  have : Epi q₀ := inferInstanceAs (Epi (pullback.snd p b))
  obtain ⟨W, hW, hWe⟩ := hμ q₀ inferInstance (hκ' B hBb)
  let u := W.arrow ≫ pullback.fst p b
  let q := W.arrow ≫ q₀
  have : Epi q := hWe
  have : Mono u := inferInstanceAs (Mono (W.arrow ≫ pullback.fst p b))
  have hq : q ≫ b = u ≫ p := by simp [q, q₀, u, pullback.condition]
  let f := pullback.fst u A.arrow
  let t := pullback.snd u A.arrow
  have : Mono f := inferInstanceAs (Mono (pullback.fst u A.arrow))
  have hzero : f ≫ q = 0 := by
    rw [← cancel_mono b, Category.assoc, hq, ← Category.assoc, pullback.condition,
      Category.assoc, cokernel.condition, comp_zero, zero_comp]
  have hk : IsLimit (KernelFork.ofι f hzero) := KernelFork.IsLimit.ofι' f hzero fun r hr ↦ by
    have hz : (r ≫ u) ≫ p = 0 := by simp [Category.assoc, ← hq, reassoc_of% hr]
    refine ⟨pullback.lift r (Abelian.monoLift A.arrow (r ≫ u) hz) ?_, by simp [f]⟩
    simp
  have hS : (ShortComplex.mk f q hzero).ShortExact :=
    { exact := ShortComplex.exact_of_f_is_kernel _ hk }
  have hqf : QuasiIso f := quasiIso_of_shortExact_of_acyclic hS hB
  let v := pushout.desc A.arrow u (by exact pullback.condition.symm) (f := t) (g := f)
  have : Mono v := (IsPushout.of_hasPushout t f).mono_of_isPullback_of_mono
    (IsPullback.of_hasPullback u A.arrow).flip v (by simp [v]) (by simp [v])
  let A' := Subobject.mk v
  have hle : A ≤ A' := Subobject.le_mk_of_comm (pushout.inl t f) (by simp [v])
  let e := Subobject.underlyingIso v
  let g := pushout.inr t f ≫ e.inv
  have hpush : IsPushout t f (Subobject.ofLE A A' hle) g := by
    refine (IsPushout.of_hasPushout t f).of_iso
      (Iso.refl _) (Iso.refl _) (Iso.refl _) e.symm (by simp) (by simp) ?_ (by simp [g])
    rw [← cancel_mono A'.arrow]
    simp [A', e, v]
  have hlt : A < A' := lt_of_le_of_ne hle (fun heq ↦ by
    have hu : u ≫ p = 0 := by
      have hfac : g ≫ A'.arrow = u := by simp [g, e, A', v]
      have hz (D : Subobject X) (hD : A = D) : D.arrow ≫ p = 0 := by
        subst D
        exact cokernel.condition A.arrow
      rw [← hfac, Category.assoc, hz A' heq, comp_zero]
    apply hBz
    exact IsZero.of_mono_eq_zero b (zero_of_epi_comp q (hq.trans hu)))
  exact ⟨A', hlt, _, _, f, t, g, inferInstance, hqf, hW, hpush⟩

#print axioms quasiIso_of_shortExact_of_acyclic
#print axioms quasiIso_iff_acyclic_cokernel
#print axioms quasiIso_of_isPushout
#print axioms exists_bounded_acyclic_quotient_step

end LeanFormalizations.HomologicalAlgebra
