/-
The small object argument for a bounded family of monomorphisms is adapted from
Joël Riou's Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
(2025), released under the Apache License, Version 2.0.
-/
module

public import LeanFormalizations.CategoryTheory.HomologicalAlgebra.AcyclicMonomorphismFiltration
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.ColimCoyoneda

public section

open CategoryTheory Limits MorphismProperty

namespace LeanFormalizations.HomologicalAlgebra

universe w v u

variable {C : Type u} [Category.{v} C] [Abelian C] [IsGrothendieckAbelian.{w} C]

local notation "Cx" => CochainComplex C ℤ

private theorem small_generating_family (μ : Cardinal.{w}) :
    ∃ (I : MorphismProperty Cx) (_ : IsSmall.{w} I) (ν : Cardinal.{w}),
      I ≤ acyclicMonomorphisms C ∧ boundedAcyclicMonomorphisms μ ≤ I.isoClosure ∧
        ∀ {X Y : Cx} (f : X ⟶ Y), I f → HasCardinalLT (Subobject X) ν := by
  obtain ⟨ι, Y, ν, hν, hY⟩ := exists_bounded_quotient_family (C := Cx) μ
  let J := { j : Σ i : ι, Subobject (Y i) // QuasiIso j.2.arrow }
  let g (j : J) := j.val.2.arrow
  let I := ofHoms g
  have (i : ι) : Small.{w} (Subobject (Y i)) := WellPowered.subobject_small (Y i)
  have : Small.{w} J := small_of_injective (f := fun j : J ↦ j.val) Subtype.val_injective
  refine ⟨I, inferInstanceAs (IsSmall.{w} (ofHoms g)), ν, ?_, ?_, ?_⟩
  · rw [ofHoms_le_iff]
    intro j
    exact (acyclicMonomorphisms_iff C _).2 ⟨inferInstance, j.prop⟩
  · intro X Z f hf
    have ⟨hm, hq⟩ := (acyclicMonomorphisms_iff C f).1 hf.1
    obtain ⟨i, ⟨e⟩⟩ := hY Z hf.2
    let A := Subobject.mk (f ≫ e.inv)
    let a := Subobject.underlyingIso (f ≫ e.inv)
    have he : Arrow.mk A.arrow ≅ Arrow.mk f :=
      Arrow.isoMk a e (by
        change a.hom ≫ f = A.arrow ≫ e.hom
        have ha : a.hom ≫ (f ≫ e.inv) = A.arrow := Subobject.underlyingIso_hom_comp_eq_mk _
        rw [← ha]
        simp)
    have hqa : QuasiIso A.arrow := (quasiIso_iff_of_arrow_mk_iso _ _ he).2 hq
    let j : J := ⟨⟨i, A⟩, hqa⟩
    exact ⟨_, _, g j, ⟨j⟩, ⟨he⟩⟩
  · intro X Y f hf
    obtain ⟨j⟩ := hf
    exact Subobject.hasCardinalLT_of_mono (hν j.val.1) (g j)

private theorem hasSmallObjectArgument_of_bounded_mono
    (I : MorphismProperty Cx) [IsSmall.{w} I] (hI : I ≤ monomorphisms Cx)
    (ν : Cardinal.{w}) (hν : ∀ {X Y : Cx} (f : X ⟶ Y), I f → HasCardinalLT (Subobject X) ν) :
    HasSmallObjectArgument.{w} I := by
  obtain ⟨κ, hκ, hν'⟩ := HasCardinalLT.exists_regular_cardinal.{w} ν.out
  have hlt : ν < κ := by simpa only [hasCardinalLT_iff_cardinal_mk_lt, Cardinal.mk_out] using hν'
  have : Fact κ.IsRegular := ⟨hκ⟩
  have : Nonempty κ.ord.ToType := by simpa using hκ.ne_zero
  have := WellFoundedLT.toOrderBot κ.ord.ToType
  refine ⟨κ, inferInstance, inferInstance, { preservesColimit := ?_ }⟩
  intro A B X Y i hi f hf
  let hf' : (monomorphisms Cx).TransfiniteCompositionOfShape κ.ord.ToType f :=
    { toTransfiniteCompositionOfShape := hf.toTransfiniteCompositionOfShape
      map_mem j hj := by
        have := (hf.attachCells j hj).pushouts_coproducts
        simp only [ofHoms_homFamily] at this
        refine (?_ : _ ≤ monomorphisms Cx) _ this
        simp only [pushouts_le_iff, coproducts_le_iff]
        exact hI }
  have (j j' : κ.ord.ToType) (φ : j ⟶ j') : Mono (hf'.F.map φ) := hf'.mem_map φ
  exact IsGrothendieckAbelian.preservesColimit_coyoneda_obj_of_mono
    (Y := hf'.F) (κ := κ) ((hν i hi).of_le hlt.le)

/-- The small object argument gives functorial factorization into a monomorphic
quasi-isomorphism followed by a map right orthogonal to all such maps. -/
theorem acyclicMonomorphisms_hasFunctorialFactorization :
    HasFunctorialFactorization (acyclicMonomorphisms C) (acyclicMonomorphisms C).rlp := by
  let W := acyclicMonomorphisms C
  obtain ⟨μ, hμ⟩ := exists_bounded_acyclic_quotient_step (C := C)
  obtain ⟨I, _, ν, hI, hbound, hν⟩ := small_generating_family (C := C) μ
  have : HasSmallObjectArgument.{w} I :=
    hasSmallObjectArgument_of_bounded_mono I (fun _ _ f h ↦ ((acyclicMonomorphisms_iff C f).1 (hI f h)).1)
      ν hν
  have hcell : AcyclicMonomorphismFiltration.cell (C := C) μ ≤ I.rlp.llp := by
    apply sup_le
    · rw [pushouts_le_iff]
      exact hbound.trans ((isoClosure_le_iff _ _).2 (le_llp_rlp I))
    · exact isomorphisms_le_of_containsIdentities _
  have h₁ : W ≤ I.rlp.llp := by
    intro X Y f hf
    have ⟨hm, hq⟩ := (acyclicMonomorphisms_iff C f).1 hf
    have hc := AcyclicMonomorphismFiltration.transfiniteComposition_of_enlargement
      (fun A hA hqA ↦ by
        obtain ⟨A', h, _, _, g, t, u, hm', hq', hV, sq⟩ := hμ Y A hA hqA
        exact ⟨A', h, Or.inl ((boundedAcyclicMonomorphisms μ).pushouts_mk sq ⟨(acyclicMonomorphisms_iff C g).2 ⟨hm', hq'⟩, hV⟩)⟩)
      f hq
    have hc' := (transfiniteCompositions_le_llp_rlp _).trans (antitone_llp (antitone_rlp hcell)) _ hc
    simpa only [rlp_llp_rlp] using hc'
  have h₂ : I.rlp.llp ≤ W := by
    rw [llp_rlp_of_hasSmallObjectArgument I]
    apply (retracts_monotone _).trans W.retracts_le
    exact (transfiniteCompositions_monotone
      ((pushouts_monotone ((coproducts_monotone hI).trans W.coproducts_le)).trans
        (W.isStableUnderCobaseChange_iff_pushouts_le.1 inferInstance))).trans W.transfiniteCompositions_le
  have he : I.rlp.llp = W := le_antisymm h₂ h₁
  have hr : I.rlp = W.rlp := by rw [← he, rlp_llp_rlp]
  change HasFunctorialFactorization W W.rlp
  rw [← hr, ← he]
  infer_instance

#print axioms acyclicMonomorphisms_hasFunctorialFactorization

end LeanFormalizations.HomologicalAlgebra
