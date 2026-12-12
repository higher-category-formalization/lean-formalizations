module

public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.Functor.EpiMono
import LeanFormalizations.Quasicategories.BoundaryFactorization
import Mathlib.CategoryTheory.LiftingProperties.Adjunction

/-!
# Monomorphisms under left adjoint endofunctors of simplicial sets

For a left adjoint from simplicial sets to simplicial sets, preservation
of monomorphisms can be tested on the boundary of the interval. In higher
degrees the coface identities force the correct intersections, whereas
the two endpoints of the interval have to stay disjoint.

In particular a natural transformation to the identity suffices. This
gives a general criterion for the cofibration step in the proof of
[HTT, Proposition 2.2.2.9](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec2-equivalence.tex#L328-L344).
The construction and weak equivalence of the particular projection in
Proposition 2.2.2.7 are separate.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

variable {F U : SSet.{u} ⥤ SSet.{u}}

-- A left adjoint takes the cofaces of the boundary to a jointly epic family.
private theorem liftBoundarySimplex (adj : F ⊣ U) {m n : ℕ}
    (a : Δ[m] ⟶ F.obj ∂Δ[n + 1]) :
    ∃ (i : Fin (n + 2)) (b : Δ[m] ⟶ F.obj Δ[n]), b ≫ F.map (boundary.ι i) = a := by
  let D : Fin (n + 2) → SSet.{u} := fun _ ↦ F.obj Δ[n]
  let f : ∐ D ⟶ F.obj ∂Δ[n + 1] := Sigma.desc fun i ↦ F.map (boundary.ι i)
  have hf : Epi f := by
    constructor
    intro Z g h w
    apply (adj.homEquiv _ _).injective
    apply boundary.hom_ext
    intro i
    rw [← adj.homEquiv_naturality_left, ← adj.homEquiv_naturality_left]
    have wi := congrArg (Sigma.ι D i ≫ ·) w
    rw [← Category.assoc, ← Category.assoc, show Sigma.ι D i ≫ f = _ from
      Sigma.ι_comp_desc (fun j ↦ F.map (boundary.ι j)) i] at wi
    rw [wi]
  obtain ⟨x, hx⟩ := (epi_iff_surjective (f.app (op ⦋m⦌))).mp inferInstance (yonedaEquiv a)
  obtain ⟨i, y, hy⟩ : ∃ (i : Fin (n + 2)) (y : (D i) _⦋m⦌), (Sigma.ι D i).app _ y = x :=
    Cofan.inj_jointly_surjective_of_isColimit
      (isColimitCofanMkObjOfIsColimit ((CategoryTheory.evaluation _ _).obj _) _ _
        (coproductIsCoproduct D)) x
  refine ⟨i, yonedaEquiv.symm y, yonedaEquiv.injective ?_⟩
  rw [yonedaEquiv_comp, Equiv.apply_symm_apply, ← hx, ← hy]
  exact congrArg (fun k ↦ k.app (op ⦋m⦌) y)
    (Sigma.ι_comp_desc (fun j ↦ F.map (boundary.ι j)) i).symm

private theorem mono_map_boundary_succ (adj : F ⊣ U) (n : ℕ)
    (h : ∀ {m : ℕ} {i j : Fin (n + 2)} (a b : Δ[m] ⟶ F.obj Δ[n]),
      a ≫ F.map (stdSimplex.δ i) = b ≫ F.map (stdSimplex.δ j) →
      a ≫ F.map (boundary.ι i) = b ≫ F.map (boundary.ι j)) :
    Mono (F.map (boundary (n + 1)).ι) := by
  apply (NatTrans.mono_iff_mono_app _).2
  rintro ⟨⟨m⟩⟩
  rw [mono_iff_injective]
  intro x y w
  have e : yonedaEquiv.symm x ≫ F.map (boundary (n + 1)).ι =
      yonedaEquiv.symm y ≫ F.map (boundary (n + 1)).ι := by
    rw [yonedaEquiv_symm_comp, yonedaEquiv_symm_comp, w]
  apply yonedaEquiv.symm.injective
  obtain ⟨i, a, ha⟩ := liftBoundarySimplex adj (m := m) (n := n) (yonedaEquiv.symm x)
  obtain ⟨j, b, hb⟩ := liftBoundarySimplex adj (m := m) (n := n) (yonedaEquiv.symm y)
  rw [← ha, ← hb, Category.assoc, Category.assoc, ← F.map_comp, ← F.map_comp,
    boundary.ι_ι, boundary.ι_ι] at e
  rw [← ha, ← hb]
  exact h a b e

private theorem mono_map_coface (F : SSet.{u} ⥤ SSet.{u}) {n : ℕ} (i : Fin (n + 2)) :
    Mono (F.map (stdSimplex.δ i)) := by
  cases i using Fin.cases with
  | zero =>
    apply mono_of_mono_fac (f := F.map (stdSimplex.σ (0 : Fin (n + 1)))) (h := 𝟙 _)
    rw [← F.map_comp, stdSimplex.δ_comp_σ_self' (show (0 : Fin (n + 2)) = Fin.castSucc 0 by rfl),
      F.map_id]
  | succ k =>
    apply mono_of_mono_fac (f := F.map (stdSimplex.σ k)) (h := 𝟙 _)
    rw [← F.map_comp, stdSimplex.δ_comp_σ_succ, F.map_id]

-- Retracting the i-face while preserving the j-face exhibits the common
-- image in the boundary itself, even after applying an arbitrary functor.
private theorem agree_of_coface_retraction {n : ℕ} {i j : Fin (n + 2)} {Z : SSet.{u}}
    {a b : Z ⟶ F.obj Δ[n]} (e : a ≫ F.map (stdSimplex.δ i) = b ≫ F.map (stdSimplex.δ j))
    (s : Δ[n + 1] ⟶ (Δ[n] : SSet.{u})) (t : Δ[n] ⟶ (Δ[n] : SSet.{u}))
    (hi : stdSimplex.δ i ≫ s = 𝟙 _)
    (hj : stdSimplex.δ j ≫ s ≫ stdSimplex.δ i = t ≫ stdSimplex.δ j) :
    a ≫ F.map (boundary.ι i) = b ≫ F.map (boundary.ι j) := by
  have ha : a = b ≫ F.map (stdSimplex.δ j ≫ s) := by
    rw [F.map_comp, ← Category.assoc, ← e, Category.assoc, ← F.map_comp, hi,
      F.map_id, Category.comp_id]
  have hb : b ≫ F.map t = b := by
    let := mono_map_coface F j
    rw [← cancel_mono (F.map (stdSimplex.δ j)), Category.assoc, ← F.map_comp,
      ← hj, ← Category.assoc, F.map_comp, ← Category.assoc, ← ha, e]
  have h : (stdSimplex.δ j ≫ s) ≫ boundary.ι i = t ≫ boundary.ι j := by
    rw [← cancel_mono (boundary (n + 1)).ι]
    simp only [Category.assoc, boundary.ι_ι, hj]
  rw [ha, Category.assoc, ← F.map_comp, h, F.map_comp, ← Category.assoc, hb]

private theorem agree_of_lt_cofaces {n : ℕ} {i j : Fin (n + 3)} {Z : SSet.{u}}
    {a b : Z ⟶ F.obj Δ[n + 1]} (hij : i < j)
    (e : a ≫ F.map (stdSimplex.δ i) = b ≫ F.map (stdSimplex.δ j)) :
    a ≫ F.map (boundary.ι i) = b ≫ F.map (boundary.ι j) := by
  obtain ⟨p, rfl⟩ : ∃ p : Fin (n + 2), p.castSucc = i :=
    ⟨i.castLT (by omega), Fin.castSucc_castLT i _⟩
  obtain ⟨q, rfl⟩ : ∃ q : Fin (n + 2), q.succ = j :=
    ⟨j.pred hij.ne_zero, Fin.succ_pred j _⟩
  have hpq : p ≤ q := Fin.castSucc_lt_succ_iff.mp hij
  rcases hpq.eq_or_lt with rfl | h
  · -- Adjacent faces. Collapse the lower vertex to its predecessor if possible.
    cases p using Fin.cases with
    | succ r =>
      refine agree_of_coface_retraction e (stdSimplex.σ r.castSucc)
        (stdSimplex.σ r ≫ stdSimplex.δ r.succ) ?_ ?_
      · rw [Fin.castSucc_succ, stdSimplex.δ_comp_σ_succ]
      · rw [← Category.assoc, stdSimplex.δ_comp_σ_of_gt Fin.castSucc_lt_succ,
          Category.assoc, Category.assoc, stdSimplex.δ_comp_δ_self]
    | zero =>
      -- At 0 and 1 collapse 1 to 2 instead. This needs dimension at least two.
      symm
      let k : Fin (n + 1) := 0
      refine agree_of_coface_retraction e.symm (stdSimplex.σ k.succ)
        (stdSimplex.σ k ≫ stdSimplex.δ (0 : Fin (n + 2))) ?_ ?_
      · exact stdSimplex.δ_comp_σ_self (i := k.succ)
      · rw [← Category.assoc, stdSimplex.δ_comp_σ_of_le (show (0 : Fin (n + 2)) ≤ k.castSucc by simp),
          Category.assoc, Category.assoc, ← stdSimplex.δ_comp_δ_self]
  · -- For separated faces, collapse p to p+1, which differs from q+1.
    obtain ⟨r, rfl⟩ : ∃ r : Fin (n + 1), r.castSucc = p :=
      ⟨p.castLT (by omega), Fin.castSucc_castLT p _⟩
    refine agree_of_coface_retraction e (stdSimplex.σ r.castSucc)
      (stdSimplex.σ r ≫ stdSimplex.δ r.castSucc) stdSimplex.δ_comp_σ_self ?_
    rw [← Category.assoc, stdSimplex.δ_comp_σ_of_gt h,
      Category.assoc, Category.assoc, stdSimplex.δ_comp_δ h.le]

private theorem mono_map_boundaries (adj : F ⊣ U) (h : Mono (F.map (boundary 1).ι)) :
    ∀ n, Mono (F.map (boundary n).ι)
  | 0 => by
    rw [boundary_zero]
    let : PreservesColimits F := adj.leftAdjoint_preservesColimits
    let g := (Subcomplex.isInitialBot (X := Δ[0])).isInitialObj F |>.to
      ((⊥ : (Δ[0] : SSet.{u}).Subcomplex) : SSet.{u})
    apply (NatTrans.mono_iff_mono_app _).2
    intro k
    rw [mono_iff_injective]
    intro x
    exact False.elim (g.app k x).2
  | 1 => h
  | n + 2 => by
    apply mono_map_boundary_succ adj (n + 1)
    intro m i j a b e
    rcases lt_trichotomy i j with h | rfl | h
    · exact agree_of_lt_cofaces h e
    · let := mono_map_coface F i
      rw [(cancel_mono _).mp e]
    · exact (agree_of_lt_cofaces h e.symm).symm

/-- A left adjoint endofunctor of simplicial sets preserves monomorphisms
exactly when it sends the interval boundary inclusion to a monomorphism. -/
theorem preservesMonomorphisms_iff_mono_map_boundary_one (adj : F ⊣ U) :
    F.PreservesMonomorphisms ↔ Mono (F.map (boundary 1).ι) := by
  refine ⟨fun _ ↦ inferInstance, fun h ↦ ⟨?_⟩⟩
  intro X Y i hi
  change monomorphisms SSet.{u} (F.map i)
  rw [← boundary_rlp_llp_eq_monomorphisms, ← rlp_monomorphisms]
  intro A B p hp
  apply (adj.hasLiftingProperty_iff i p).2
  suffices (monomorphisms SSet).rlp (U.map p) from this i hi
  rw [rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  exact (adj.hasLiftingProperty_iff _ _).1 (hp _ (mono_map_boundaries adj h n))

-- The two endpoints remain disjoint because a common simplex would
-- project to a simplex of the interval constant at both endpoints.
private theorem disjoint_map_endpoints (π : F ⟶ 𝟭 SSet.{u}) {m : ℕ}
    (a b : Δ[m] ⟶ F.obj Δ[0]) :
    a ≫ F.map (stdSimplex.δ (0 : Fin 2)) ≠ b ≫ F.map (stdSimplex.δ (1 : Fin 2)) := by
  intro e
  have w := congrArg (· ≫ π.app Δ[1]) e
  rw [Category.assoc, Category.assoc, π.naturality, π.naturality,
    Functor.id_map, Functor.id_map, stdSimplex.δ_zero_eq_const, stdSimplex.δ_one_eq_const,
    SSet.comp_const, SSet.comp_const, SSet.comp_const, SSet.comp_const] at w
  let v : (Δ[0] : SSet.{u}) ⟶ Δ[m] := SSet.const (stdSimplex.obj₀Equiv.symm 0)
  have c := congrArg (fun f ↦ yonedaEquiv (v ≫ f)) w
  rw [comp_const, comp_const, yonedaEquiv_const, yonedaEquiv_const] at c
  exact (by decide : (1 : Fin 2) ≠ 0) (stdSimplex.obj₀Equiv.symm.injective c)

/-- A left adjoint endofunctor of simplicial sets equipped with a natural
transformation to the identity preserves monomorphisms. -/
theorem preservesMonomorphisms_of_projection (adj : F ⊣ U) (π : F ⟶ 𝟭 SSet.{u}) :
    F.PreservesMonomorphisms := by
  apply (preservesMonomorphisms_iff_mono_map_boundary_one adj).2
  apply mono_map_boundary_succ adj 0
  intro m i j a b e
  by_cases h : i = j
  · subst j
    let := mono_map_coface F i
    rw [(cancel_mono _).mp e]
  fin_cases i <;> fin_cases j
  · exact (h rfl).elim
  · exact (disjoint_map_endpoints π a b e).elim
  · exact (disjoint_map_endpoints π b a e.symm).elim
  · exact (h rfl).elim

end LeanFormalizations.Quasicategories
