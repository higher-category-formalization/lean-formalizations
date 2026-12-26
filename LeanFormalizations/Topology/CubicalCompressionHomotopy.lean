/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in LICENSES/TauCeti-Apache-2.0.txt.
Authors: The Tau Ceti contributors
-/
module

public import LeanFormalizations.Topology.NormalizedCubicalChains
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels
import Mathlib.Tactic.Abel

/-!
# Homotopy descent for cubical compression

The cubical prism descends to relative chains by the degreewise cokernel property.
Adapted from the Tau Ceti contributors'
[Algebra.Homology.Homotopy](https://github.com/TauCetiProject/TauCeti/blob/aa3cfad1274c06cff25f2b58848498b3c3f68d0f/TauCeti/Algebra/Homology/Homotopy.lean).
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex

namespace Homotopy

variable {C : Type*} [Category* C] [Preadditive C] {ι : Type*} {c : ComplexShape ι}
  {S K L Q Q' : HomologicalComplex C c} {f g : K ⟶ L} {f' g' : Q ⟶ Q'}
  (H : Homotopy f g) (a : S ⟶ K) (p : K ⟶ Q) (q : L ⟶ Q')
  (ha : ∀ i, a.f i ≫ p.f i = 0)
  (hp : ∀ i, IsColimit (CokernelCofork.ofπ (p.f i) (ha i)))
  (hH : ∀ i j, a.f i ≫ H.hom i j ≫ q.f j = 0)

/-- A homotopy descends through a degreewise cokernel when its components
kill the subcomplex after projection to the target. -/
def descCokernel (hf : p ≫ f' = f ≫ q) (hg : p ≫ g' = g ≫ q) : Homotopy f' g' := by
  let h (i j : ι) : Q.X i ⟶ Q'.X j :=
    (CokernelCofork.IsColimit.desc' (hp i) (H.hom i j ≫ q.f j) (hH i j)).1
  have hπ (i j : ι) : p.f i ≫ h i j = H.hom i j ≫ q.f j :=
    (CokernelCofork.IsColimit.desc' (hp i) (H.hom i j ≫ q.f j) (hH i j)).2
  refine ⟨h, fun i j hij ↦ Cofork.IsColimit.hom_ext (hp i) ?_, fun i ↦ ?_⟩
  · simp only [Cofork.π_ofπ, hπ, H.zero i j hij, zero_comp, comp_zero]
  · apply Cofork.IsColimit.hom_ext (hp i)
    have hd : p.f i ≫ dNext i h = dNext i H.hom ≫ q.f i := by
      rw [← dNext_comp_left, ← dNext_comp_right]
      exact congrArg (dNext i) (funext fun j ↦ funext (hπ j))
    have hh : p.f i ≫ prevD i h = prevD i H.hom ≫ q.f i := by
      rw [← prevD_comp_left, ← prevD_comp_right]
      exact congrArg (prevD i) (funext fun j ↦ funext (hπ j))
    simp only [Cofork.π_ofπ, Preadditive.comp_add, hd, hh,
      ← HomologicalComplex.comp_f p f', ← HomologicalComplex.comp_f p g', hf, hg,
      HomologicalComplex.comp_f]
    rw [← Preadditive.add_comp, ← Preadditive.add_comp, ← H.comm i]

/-- The descended components agree with the original ones after projection. -/
@[reassoc]
theorem π_descCokernel_hom (hf : p ≫ f' = f ≫ q) (hg : p ≫ g' = g ≫ q) (i j : ι) :
    p.f i ≫ (H.descCokernel a p q ha hp hH hf hg).hom i j = H.hom i j ≫ q.f j :=
  (CokernelCofork.IsColimit.desc' (hp i) (H.hom i j ≫ q.f j) (hH i j)).2

end Homotopy

namespace Homotopy

variable {C : Type*} [Category* C] [Preadditive C] {ι : Type*} {c : ComplexShape ι}
  {K : HomologicalComplex C c} {e : K ⟶ K}

/-- An endomorphism homotopic to the identity and zero in degree `i`
forces the homology in that degree to vanish. -/
theorem isZero_homology_of_f_eq_zero (H : Homotopy e (𝟙 K)) {i : ι} [K.HasHomology i]
    (hi : e.f i = 0) : IsZero (K.homology i) := by
  have hc : cyclesMap e i = 0 := by
    rw [← cancel_mono (K.iCycles i), cyclesMap_i, hi, comp_zero, zero_comp]
  rw [IsZero.iff_id_eq_zero, ← homologyMap_id, ← H.homologyMap_eq,
    ← cancel_epi (K.homologyπ i), homologyπ_naturality, hc, zero_comp, comp_zero]

end Homotopy

namespace HomologicalComplex

variable {R : Type*} [Ring R] {ι : Type*} {c : ComplexShape ι}
  {K L : HomologicalComplex (ModuleCat R) c} {e : L ⟶ L}

/-- Projecting to a quotient and applying a deformation computes all homology classes,
provided the deformed chains are cycles in the degree under consideration. -/
theorem surjective_homologyπ_liftCycles_of_homotopy (H : Homotopy e (𝟙 L))
    (p : K ⟶ L) {i j : ι} (hij : c.next i = j) (hp : Function.Surjective (p.f i))
    (hd : (p.f i ≫ e.f i) ≫ L.d i j = 0) :
    Function.Surjective (L.liftCycles (p.f i ≫ e.f i) j hij hd ≫ L.homologyπ i) := by
  intro y
  obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective (L.homologyπ i)).1 inferInstance y
  obtain ⟨x, hx⟩ := hp (L.iCycles i z)
  have hcycle : L.liftCycles (p.f i ≫ e.f i) j hij hd x = cyclesMap e i z := by
    apply (ModuleCat.mono_iff_injective (L.iCycles i)).1 inferInstance
    calc
      _ = (p.f i ≫ e.f i) x := ConcreteCategory.congr_hom (L.liftCycles_i _ j hij hd) x
      _ = e.f i (L.iCycles i z) := congrArg (e.f i) hx
      _ = _ := (ConcreteCategory.congr_hom (cyclesMap_i e i) z).symm
  have hy := ConcreteCategory.congr_hom (homologyπ_naturality e i) z
  rw [H.homologyMap_eq, homologyMap_id] at hy
  refine ⟨x, ?_⟩
  simpa only [ModuleCat.comp_apply, hcycle, ModuleCat.id_apply] using hy.symm

end HomologicalComplex

namespace NormalizedCubicalChain

open unitInterval

variable {X : Type*} [TopologicalSpace X] (R : Type*) [Ring R]

/-- The boundary of a negative swept cube plus the negative sweeps of the signed
faces is the final cube minus the initial cube. Time is coordinate zero. -/
theorem boundary_neg_sweep_add_face_sweeps {n : ℕ} (c e : SingularCube X (n + 1))
    (s : SingularCube X (n + 2)) (sweep : SingularCube X n → SingularCube X (n + 1))
    (h₀ : s.face 0 0 = c) (h₁ : s.face 0 1 = e)
    (hface : ∀ (i : Fin (n + 1)) (t : I), t = 0 ∨ t = 1 →
      s.face i.succ t = sweep (c.face i t)) :
    boundary X R (n + 1) (-ofCube X R s) +
        ∑ i : Fin (n + 1), (-1 : R) ^ (i : ℕ) •
          (-ofCube X R (sweep (c.face i 0)) - -ofCube X R (sweep (c.face i 1))) =
      ofCube X R e - ofCube X R c := by
  simp only [map_neg, boundary_ofCube]
  rw [Fin.sum_univ_succ]
  simp only [h₀, h₁, hface _ _ (Or.inl rfl), hface _ _ (Or.inr rfl), Fin.val_zero,
    pow_zero, one_smul, Fin.val_succ, pow_succ, mul_neg_one, neg_smul, smul_sub, neg_sub_neg]
  abel

end NormalizedCubicalChain
