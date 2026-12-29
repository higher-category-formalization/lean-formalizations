module

public import LeanFormalizations.CategoryTheory.HomologicalAlgebra.AcyclicMonomorphismFactorization
public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
public import Mathlib.Algebra.Homology.HomotopyCategory.Acyclic

public section

open CategoryTheory Limits HomologicalComplex CochainComplex MorphismProperty
open scoped ZeroObject

namespace LeanFormalizations.HomologicalAlgebra

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C]

/-- Lifting against monomorphic quasi-isomorphisms makes a cochain complex
K-injective, by extending maps across the inclusion into the contractible identity cone. -/
theorem isKInjective_of_acyclicMonomorphisms_rlp (I : CochainComplex C ℤ)
    (hI : (acyclicMonomorphisms C).rlp (0 : I ⟶ 0)) : I.IsKInjective where
  nonempty_homotopy_zero {K} f hK := by
    let L := mappingCone (𝟙 K)
    let i : K ⟶ L := mappingCone.inr (𝟙 K)
    have hm (n : ℤ) : Mono (i.f n) := mono_of_mono_fac (mappingCone.inr_f_snd_v (𝟙 K) n)
    have hz := (HomotopyCategory.isZero_quotient_obj_iff L).2 ⟨mappingCone.homotopyToZeroOfId K⟩
    have hL : L.Acyclic := (HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_acyclic L).1
      ((HomotopyCategory.subcategoryAcyclic C).prop_of_isZero hz)
    have hq : QuasiIso i := (quasiIso_iff i).2 (fun n ↦ (quasiIsoAt_iff_exactAt i n (hK n)).2 (hL n))
    have liftProp : HasLiftingProperty i (0 : I ⟶ 0) :=
      hI i ((acyclicMonomorphisms_iff C i).2 ⟨mono_of_mono_f i hm, hq⟩)
    let sq : CommSq f i (0 : I ⟶ 0) (0 : L ⟶ 0) := ⟨by simp⟩
    have ch : Homotopy (i ≫ sq.lift) 0 := by
      simpa only [Category.comp_id, comp_zero, zero_comp] using
        (((mappingCone.homotopyToZeroOfId K).compLeft i).compRight sq.lift)
    exact ⟨(Homotopy.ofEq sq.fac_left.symm).trans ch⟩

variable [IsGrothendieckAbelian.{w} C]

/-- Unbounded K-injective resolutions in a Grothendieck abelian category, with a
monomorphic quasi-isomorphism of the actual cochain complexes. -/
theorem exists_mono_quasiIso_isKInjective (K : CochainComplex C ℤ) :
    ∃ (I : CochainComplex C ℤ) (f : K ⟶ I), Mono f ∧ QuasiIso f ∧ I.IsKInjective := by
  have := acyclicMonomorphisms_hasFunctorialFactorization (C := C)
  let fac := factorizationData (acyclicMonomorphisms C) (acyclicMonomorphisms C).rlp (0 : K ⟶ 0)
  have hp : fac.p = 0 := (isZero_zero _).eq_of_tgt _ _
  have hI := isKInjective_of_acyclicMonomorphisms_rlp fac.Z (hp ▸ fac.hp)
  have ⟨hm, hq⟩ := (acyclicMonomorphisms_iff C fac.i).1 fac.hi
  exact ⟨fac.Z, fac.i, hm, hq, hI⟩

#print axioms isKInjective_of_acyclicMonomorphisms_rlp
#print axioms exists_mono_quasiIso_isKInjective

end LeanFormalizations.HomologicalAlgebra
