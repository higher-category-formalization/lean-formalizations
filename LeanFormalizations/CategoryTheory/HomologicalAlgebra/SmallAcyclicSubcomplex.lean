module

public import LeanFormalizations.CategoryTheory.HomologicalAlgebra.BoundedAcyclicChain
public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.Algebra.Homology.Embedding.TruncLEHomology
public import Mathlib.Algebra.Homology.GrothendieckAbelian

public section

open CategoryTheory Limits
open ComplexShape HomologicalComplex

namespace LeanFormalizations.HomologicalAlgebra

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C]

private theorem isIso_ιTruncLE_f_before_boundary
    (K : CochainComplex C ℤ) (j : ℤ) :
    IsIso ((HomologicalComplex.ιTruncLE K (embeddingUpIntLE (j + 1))).f j) := by
  let e := embeddingUpIntLE (j + 1)
  have he : e.f 1 = j := by simp [e, embeddingUpIntLE_f]
  have hboundary : ¬ e.op.BoundaryGE 1 := by
    simp [e, boundaryLE_embeddingUpIntLE_iff]
  have : IsIso ((K.op.πTruncGE e.op).f j) := by
    exact (e.op.isIso_liftExtend_f_iff (K.op.restrictionToTruncGE' e.op)
      (K.op.restrictionToTruncGE'_hasLift e.op) (show e.op.f 1 = j from he)).2
      (K.op.isIso_restrictionToTruncGE' e.op 1 hboundary)
  exact inferInstanceAs (IsIso ((K.op.πTruncGE e.op).f j).unop)

variable [IsGrothendieckAbelian.{w} C]
/-- A fixed source object supplies a uniform bound for acyclic subcomplexes
containing any of its morphisms into a term of an acyclic complex.
With a generator as the source, this is the subcomplex construction of Stacks 079K. -/
theorem exists_small_acyclic_subcomplex_through (G : C) :
    ∃ κ : Cardinal.{w}, ∀ (K : CochainComplex C ℤ), K.Acyclic →
      ∀ (j : ℤ) (g : G ⟶ K.X j),
      ∃ (L : CochainComplex C ℤ) (i : L ⟶ K) (_ : Mono i),
        L.Acyclic ∧ L.IsStrictlyLE (j + 1) ∧
          (∀ n, HasCardinalLT (Subobject (L.X n)) κ) ∧ ∃ l : G ⟶ L.X j, l ≫ i.f j = g := by
  obtain ⟨κ₀, _, hG⟩ := HasCardinalLT.exists_regular_cardinal.{w} (Subobject G)
  let next (κ : Cardinal.{w}) := (exists_bounded_subobject_epi (C := C) κ).choose
  let bound : ℕ → Cardinal.{w} := fun n ↦ Nat.rec κ₀ (fun _ κ ↦ max κ₀ (next κ)) n
  obtain ⟨κ, _, hκ⟩ := HasCardinalLT.exists_regular_cardinal_forall.{w} (fun n ↦ (bound n).out)
  have hlt (n : ℕ) : bound n < κ := by
    simpa only [hasCardinalLT_iff_cardinal_mk_lt, Cardinal.mk_out] using hκ n
  have hstep (n : ℕ) {X Y : C} (p : X ⟶ Y) (hp : Epi p)
      (hY : HasCardinalLT (Subobject Y) (bound (n + 1))) :
      ∃ A : Subobject X, HasCardinalLT (Subobject (A : C)) (bound (n + 2)) ∧
        Epi (A.arrow ≫ p) := by
    obtain ⟨A, hA, he⟩ := (exists_bounded_subobject_epi (C := C) (bound (n + 1))).choose_spec p hp hY
    exact ⟨A, hA.of_le (le_max_right _ _), he⟩
  refine ⟨κ, ?_⟩
  intro K hK j g
  let e := embeddingUpIntLE (j + 1)
  let T := K.truncLE' e
  have he : e.f 1 = j := by simp [e, embeddingUpIntLE_f]
  let t : T.extend e ⟶ K :=
    (K.truncLEIso e).inv ≫ HomologicalComplex.ιTruncLE K e
  have ht : IsIso (t.f j) := by
    have : IsIso ((HomologicalComplex.ιTruncLE K e).f j) :=
      isIso_ιTruncLE_f_before_boundary K j
    change IsIso ((K.truncLEIso e).inv.f j ≫ (HomologicalComplex.ιTruncLE K e).f j)
    infer_instance
  let g' : G ⟶ T.X 1 := g ≫ inv (t.f j) ≫ (T.extendXIso e he).hom
  let A₀ := imageSubobject (g' ≫ T.d 1 0)
  let A₁ := imageSubobject g'
  let sq : Arrow.mk g' ⟶ Arrow.mk (g' ≫ T.d 1 0) := Arrow.homMk (𝟙 G) (T.d 1 0) (by simp)
  let d : (A₁ : C) ⟶ (A₀ : C) := imageSubobjectMap sq
  have hcomm : d ≫ A₀.arrow = A₁.arrow ≫ T.d 1 0 := imageSubobjectMap_arrow sq
  have hcomp : factorThruImageSubobject g' ≫ d = factorThruImageSubobject (g' ≫ T.d 1 0) := by
    rw [← cancel_mono A₀.arrow]
    rw [Category.assoc, hcomm]
    simp [A₀, A₁]
  have : Epi d := epi_of_epi_fac hcomp
  let top : BoundedAcyclicChain.Term T bound 0 :=
    ⟨A₀, A₀.arrow, inferInstance, hasCardinalLT_subobject_of_epi (factorThruImageSubobject _) hG⟩
  let first : BoundedAcyclicChain.Incoming T bound top :=
    ⟨⟨A₁, A₁.arrow, inferInstance,
      (hasCardinalLT_subobject_of_epi (factorThruImageSubobject _) hG).of_le (le_max_left _ _)⟩,
      d, hcomm⟩
  have : Epi first.d := inferInstanceAs (Epi d)
  have hT : T.Acyclic := fun n ↦
    (extend_exactAt_iff T e (j := n) (j' := e.f n) rfl).mp
      ((hK.truncLE e (e.f n)).of_iso (K.truncLEIso e))
  obtain ⟨L, i, hi, hL, hb, ⟨a, ha⟩⟩ :=
    BoundedAcyclicChain.exists_acyclic_chain (K := T) (bound := bound) hstep hT first
  let m : L.extend e ⟶ K := extendMap i e ≫ t
  have hm : Mono m := by
    have hmono : Mono (extendMap i e) := mono_of_mono_f _ fun n ↦ by
      by_cases h : ∃ k, e.f k = n
      · obtain ⟨k, hk⟩ := h
        rw [extendMap_f i e hk]
        have := hi k
        infer_instance
      · exact (L.isZero_extend_X e n (fun k hk ↦ h ⟨k, hk⟩)).mono _
    infer_instance
  refine ⟨L.extend e, m, hm, ?_, ?_, ?_, ?_⟩
  · intro n
    by_cases h : ∃ k, e.f k = n
    · obtain ⟨k, hk⟩ := h
      exact (extend_exactAt_iff L e hk).2 (hL k)
    · exact extend_exactAt L e n (fun k hk ↦ h ⟨k, hk⟩)
  · rw [CochainComplex.isStrictlyLE_iff]
    intro n hn
    exact L.isZero_extend_X e n ((notMem_range_embeddingUpIntLE_iff (j + 1) n).2 hn)
  · intro n
    by_cases h : ∃ k, e.f k = n
    · obtain ⟨k, hk⟩ := h
      exact (Subobject.hasCardinalLT_of_mono (hb k) (L.extendXIso e hk).hom).of_le (hlt k).le
    · have hz : IsZero ((L.extend e).X n) := L.isZero_extend_X e n (fun k hk ↦ h ⟨k, hk⟩)
      have := hz.mono (0 : (L.extend e).X n ⟶ G)
      exact (Subobject.hasCardinalLT_of_mono hG (0 : (L.extend e).X n ⟶ G)).of_le (hlt 0).le
  · refine ⟨factorThruImageSubobject g' ≫ a.inv ≫ (L.extendXIso e he).inv, ?_⟩
    change _ ≫ (extendMap i e).f j ≫ t.f j = g
    rw [extendMap_f i e he, ha]
    simp [g', A₁, first]

/-- Bounded-above acyclic complexes with a uniform termwise bound jointly
surject onto each acyclic cochain complex. This is Stacks 079K(2). -/
theorem exists_small_acyclic_coproduct_epi :
    ∃ κ : Cardinal.{w}, ∀ (K : CochainComplex C ℤ), K.Acyclic →
      ∃ (ι : Type w) (L : ι → CochainComplex C ℤ),
        (∀ i, (L i).Acyclic ∧ (∃ j : ℤ, (L i).IsStrictlyLE j) ∧
          ∀ n, HasCardinalLT (Subobject ((L i).X n)) κ) ∧
        ∃ p : (∐ L) ⟶ K, Epi p := by
  classical
  let G := separator C
  have hG : IsSeparator G := isSeparator_separator C
  obtain ⟨κ, hκ⟩ := exists_small_acyclic_subcomplex_through G
  refine ⟨κ, fun K hK ↦ ?_⟩
  let ι := Σ n : ℤ, Shrink.{w} (G ⟶ K.X n)
  have piece (i : ι) := hκ K hK i.1 ((equivShrink (G ⟶ K.X i.1)).symm i.2)
  choose L f _ hAc hLE hBound l hl using piece
  let p := Sigma.desc f
  refine ⟨ι, L, (fun i ↦ ⟨hAc i, ⟨i.1 + 1, hLE i⟩, hBound i⟩),
    p, epi_of_epi_f p (fun n ↦ ?_)⟩
  constructor
  intro Z u v huv
  apply hG.def u v
  intro g
  let i : ι := ⟨n, equivShrink (G ⟶ K.X n) g⟩
  have hfactor : l i ≫ (Sigma.ι L i).f n ≫ p.f n = g := by
    rw [← HomologicalComplex.comp_f, Sigma.ι_comp_desc]
    simpa [i] using hl i
  rw [← hfactor]
  simp only [Category.assoc, huv]

/-- A nonzero acyclic cochain complex contains a nonzero bounded-above
acyclic subcomplex obeying a fixed cardinal bound. This is Stacks 079K(1). -/
theorem exists_small_nonzero_acyclic_subcomplex :
    ∃ κ : Cardinal.{w}, ∀ (K : CochainComplex C ℤ), K.Acyclic → ¬ IsZero K →
      ∃ (L : CochainComplex C ℤ) (i : L ⟶ K) (_ : Mono i),
        L.Acyclic ∧ ¬ IsZero L ∧ (∃ j : ℤ, L.IsStrictlyLE j) ∧
          ∀ n, HasCardinalLT (Subobject (L.X n)) κ := by
  classical
  let G := separator C
  have hG : IsSeparator G := isSeparator_separator C
  obtain ⟨κ, hκ⟩ := exists_small_acyclic_subcomplex_through G
  refine ⟨κ, fun K hK hne ↦ ?_⟩
  have hex : ∃ (j : ℤ) (g : G ⟶ K.X j), g ≠ 0 := by
    by_contra! h
    apply hne
    rw [IsZero.iff_id_eq_zero]
    ext j
    change 𝟙 (K.X j) = 0
    exact hG.def _ _ (fun g ↦ by simp [h j g])
  obtain ⟨j, g, hg⟩ := hex
  obtain ⟨L, i, hi, hL, hLE, hb, l, hl⟩ := hκ K hK j g
  refine ⟨L, i, hi, hL, fun hz ↦ hg ?_, ⟨j + 1, hLE⟩, hb⟩
  have hzj := (HomologicalComplex.eval C (.up ℤ) j).map_isZero hz
  rw [← hl, hzj.eq_of_tgt l 0, zero_comp]

#print axioms exists_small_acyclic_subcomplex_through
#print axioms exists_small_acyclic_coproduct_epi
#print axioms exists_small_nonzero_acyclic_subcomplex

end LeanFormalizations.HomologicalAlgebra
