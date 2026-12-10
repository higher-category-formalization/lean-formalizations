import test.RelativeSectionKan
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct

/-!
# One-sided horn lifting for Issue 2

The pushout-product step transports lifting along mapping objects over any
base. The separate terminal-base step concerns the omitted outer horns.
-/

namespace HCF.RelativeSectionRestriction

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.MorphismProperty MonoidalClosed
open scoped Simplicial

private theorem pairingLifts {X D E : SSet.{u}} {A : X.Subcomplex}
    (P : A.Pairing) [P.IsRegular] (p : E ⟶ D)
    (h : ∀ c (x : P.rankFunction.Cell c), HasLiftingProperty x.horn.ι p) :
    HasLiftingProperty A.ι p := by
  let W : MorphismProperty SSet.{u} := .ofHoms (fun _ : Unit => p)
  have hA : W.llp A.ι := by
    apply transfiniteCompositionsOfShape_le W.llp ℕ
    refine ⟨P.rankFunction.relativeCellComplex.toTransfiniteCompositionOfShape, fun j hj => ?_⟩
    refine (?_ : (_ : MorphismProperty _) ≤ _) _
      (P.rankFunction.relativeCellComplex.attachCells j hj).pushouts_coproducts
    simp only [pushouts_le_iff, coproducts_le_iff]
    rintro _ _ _ ⟨c⟩ _ _ _ ⟨⟨⟩⟩
    exact h _ c
  exact hA _ ⟨()⟩

private theorem faceIndexValCongr {X : SSet.{u}} {x y x' y' : X.S}
    (h : x.IsUniquelyCodimOneFace y) (h' : x'.IsUniquelyCodimOneFace y')
    (hx : x = x') (hy : y = y') : (h.index rfl).val = (h'.index rfl).val := by
  subst x'
  subst y'
  rfl

set_option backward.isDefEq.respectTransparency.types false in
private theorem pairingCoreIndexLtLast {m : ℕ} (k : Fin (m + 1)) (n : ℕ)
    (s : (SSet.prodStdSimplex.pairingCore.{u} k n).pairing.II) :
    ((SSet.prodStdSimplex.pairingCore.{u} k n).pairing.isUniquelyCodimOneFace s).index rfl <
      Fin.last (s.1.dim + 1) := by
  let P := SSet.prodStdSimplex.pairingCore.{u} k n
  obtain ⟨s, rfl⟩ := P.equivII.surjective s
  have h := faceIndexValCongr
    (P.pairing.isUniquelyCodimOneFace (P.equivII s)) (P.isUniquelyCodimOneFace s)
    rfl (congrArg (fun x => x.1.toS) (P.pairing_p_equivII s))
  rw [P.isUniquelyCodimOneFace_index] at h
  change ((P.pairing.isUniquelyCodimOneFace (P.equivII s)).index rfl).val < P.dim s + 1
  rw [h]
  exact Fin.castSucc_lt_last s.index

/-- The regular pairing for a left horn uses only cells whose index is not last. -/
private theorem leftHornBoundaryLifts {D E : SSet.{u}} (p : E ⟶ D)
    (hp : LeftFibrationLifting p) (m : ℕ) (k : Fin (m + 2))
    (hk : k < Fin.last (m + 1)) (n : ℕ) :
    HasLiftingProperty (SSet.Subcomplex.unionProd.{u} Λ[m + 1, k] ∂Δ[n]).ι p := by
  obtain ⟨k, rfl⟩ := Fin.eq_castSucc_of_ne_last (Fin.ne_last_of_lt hk)
  apply pairingLifts (SSet.prodStdSimplex.pairingCore k n).pairing p
  intro j c
  exact hp c.dim c.index (pairingCoreIndexLtLast k n c.s)

/-- The remaining pushout-product test for a single horn can be checked
against all boundary inclusions, with the horn as the first tensor factor. -/
private theorem pullbackHomLiftsOfHornBoundaries {A B D E : SSet.{u}} (i : A ⟶ B) [Mono i]
    (p : E ⟶ D) (sq : MonoidalClosed.internalHom.PullbackObjObj i p)
    (m : ℕ) (k : Fin (m + 2))
    (h : ∀ n, HasLiftingProperty (SSet.Subcomplex.unionProd.{u} Λ[m + 1, k] ∂Δ[n]).ι p) :
    HasLiftingProperty Λ[m + 1, k].ι sq.π := by
  let prod := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet) i Λ[m + 1, k].ι
  rw [← internalHomAdjunction₂.hasLiftingProperty_iff prod]
  rw [HasLiftingProperty.iff_of_arrow_iso_left
    (show Arrow.mk prod.ι ≅ Arrow.mk prod.flipTensor.ι from
      Arrow.isoMk (Iso.refl _) (β_ _ _))]
  let hornHom := Functor.PullbackObjObj.ofHasPullback MonoidalClosed.internalHom Λ[m + 1, k].ι p
  rw [internalHomAdjunction₂.hasLiftingProperty_iff _ hornHom]
  suffices (monomorphisms _).rlp hornHom.π from this _ inferInstance
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  rw [← internalHomAdjunction₂.hasLiftingProperty_iff
    (SSet.Subcomplex.unionProd.pushoutObjObj.{u} _ _),
    SSet.Subcomplex.unionProd.pushoutObjObj_ι]
  exact h n

/-- The pullback-hom of a monomorphism and a left fibration is a left fibration. -/
theorem leftFibrationPullbackHom {A B D E : SSet.{u}} (i : A ⟶ B) [Mono i]
    (p : E ⟶ D) (hp : LeftFibrationLifting p)
    (sq : MonoidalClosed.internalHom.PullbackObjObj i p) : LeftFibrationLifting sq.π :=
  fun m k hk => pullbackHomLiftsOfHornBoundaries i p sq m k (leftHornBoundaryLifts p hp m k hk)

set_option backward.isDefEq.respectTransparency.types false in
private theorem faceIndexOp {X : SSet.{u}} {x y : X.S} (h : x.IsUniquelyCodimOneFace y) :
    h.op.index rfl = (h.index rfl).rev := by
  obtain ⟨d, x, rfl⟩ := x.mk_surjective
  obtain ⟨d', y, rfl⟩ := y.mk_surjective
  obtain rfl : d' = d + 1 := h.dim_eq
  symm
  apply (h.op.δ_eq_iff rfl _).mp
  change X.op.δ (h.index rfl).rev (SSet.opObjEquiv.symm y) = SSet.opObjEquiv.symm x
  rw [SSet.op_δ, Fin.rev_rev, Equiv.apply_symm_apply]
  exact congrArg SSet.opObjEquiv.symm (h.δ_index rfl)

set_option backward.isDefEq.respectTransparency.types false in
private theorem pairingOpIndexPos {X : SSet.{u}} {A : X.Subcomplex} (P : A.Pairing)
    [P.IsRegular] (h : ∀ x : P.II,
      (P.isUniquelyCodimOneFace x).index rfl < Fin.last (x.1.dim + 1))
    (x : P.op.II) : 0 < (P.op.isUniquelyCodimOneFace x).index rfl := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨y, rfl⟩ := SSet.Subcomplex.N.opEquiv.symm.surjective x
  let s : P.II := ⟨y, by simpa using hx⟩
  change 0 < (P.isUniquelyCodimOneFace s).op.index rfl
  rw [faceIndexOp (P.isUniquelyCodimOneFace s)]
  apply Fin.pos_iff_ne_zero.mpr
  intro e
  apply Fin.ne_last_of_lt (h s)
  have e₀ : ((P.isUniquelyCodimOneFace s).index rfl).rev =
      (0 : Fin (s.1.dim + 2)) := e
  exact Fin.rev_injective (e₀.trans (Fin.rev_last _).symm)

private theorem pairingIsoRegular {X Y : SSet.{u}} {A : X.Subcomplex} {B : Y.Subcomplex}
    (P : A.Pairing) [P.IsRegular] (e : Y ≅ X) (he : A.preimage e.hom = B) :
    (P.ofIso e he).IsRegular := inferInstance

private theorem pairingIsoIndexPos {X Y : SSet.{u}} {A : X.Subcomplex} {B : Y.Subcomplex}
    (P : A.Pairing) [P.IsRegular] (e : Y ≅ X) (he : A.preimage e.hom = B)
    (h : ∀ x : P.II, 0 < (P.isUniquelyCodimOneFace x).index rfl)
    (x : (P.ofIso e he).II) : 0 < ((P.ofIso e he).isUniquelyCodimOneFace x).index rfl := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨y, rfl⟩ := (SSet.Subcomplex.N.orderIsoOfIso e he).symm.surjective x
  simp only [SSet.Subcomplex.Pairing.ofIso_II, Set.mem_preimage, OrderIso.apply_symm_apply] at hx
  let y' : P.II := ⟨y, hx⟩
  exact (P.ofIso_index e he y' rfl).symm ▸ h y'

/-- Inner horns use the existing inner-anodyne result. At the last horn,
reverse the regular pairing for the zeroth horn. -/
private theorem rightHornBoundaryLifts {D E : SSet.{u}} (p : E ⟶ D)
    (hp : RightFibrationLifting p) (m : ℕ) (k : Fin (m + 2))
    (hk : 0 < k) (n : ℕ) :
    HasLiftingProperty (SSet.Subcomplex.unionProd.{u} Λ[m + 1, k] ∂Δ[n]).ι p := by
  by_cases he : k = Fin.last (m + 1)
  · subst k
    let e := ((SSet.stdSimplex.opIso _).symm ⊗ᵢ (SSet.stdSimplex.opIso _).symm) ≪≫
      Functor.Monoidal.μIso SSet.opFunctor (Δ[m + 1] : SSet.{u}) Δ[n]
    have he :
        (SSet.Subcomplex.unionProd.{u} Λ[m + 1, (0 : Fin (m + 2))] ∂Δ[n]).op.preimage e.hom =
          SSet.Subcomplex.unionProd Λ[m + 1, Fin.last (m + 1)] ∂Δ[n] := by
      dsimp [e]
      rw [SSet.Subcomplex.preimage_comp, SSet.Subcomplex.preimage_op_unionProd,
        SSet.Subcomplex.preimage_unionProd, SSet.op_boundary, SSet.op_horn, Fin.rev_zero]
    let C := SSet.prodStdSimplex.pairingCore.{u} (0 : Fin (m + 1)) n
    let P := C.pairing
    let : C.IsRegular := (SSet.prodStdSimplex.weakRankFunction.{u} (0 : Fin (m + 1)) n).isRegular
    let : P.IsRegular := C.isRegular_pairing_iff.mpr ‹C.IsRegular›
    let : P.op.IsRegular := inferInstance
    let : (P.op.ofIso e he).IsRegular := pairingIsoRegular P.op e he
    apply pairingLifts (P.op.ofIso e he) p
    intro j c
    exact hp c.dim c.index
      (pairingIsoIndexPos P.op e he (pairingOpIndexPos P (pairingCoreIndexLtLast 0 n)) c.s)
  · have hf : SSet.innerFibrations p := by
      rintro _ _ _ ⟨i, h0, _⟩
      exact hp _ i h0
    exact SSet.prodStdSimplex.innerAnodyneExtensions_unionProd_ι k hk
      (Fin.lt_last_iff_ne_last.mpr he) n p hf

/-- The pullback-hom of a monomorphism and a right fibration is a right fibration. -/
theorem rightFibrationPullbackHom {A B D E : SSet.{u}} (i : A ⟶ B) [Mono i]
    (p : E ⟶ D) (hp : RightFibrationLifting p)
    (sq : MonoidalClosed.internalHom.PullbackObjObj i p) : RightFibrationLifting sq.π :=
  fun m k hk => pullbackHomLiftsOfHornBoundaries i p sq m k (rightHornBoundaryLifts p hp m k hk)

theorem leftFibrationRelativeSections {A D E : SSet.{u}} (p : E ⟶ D)
    (hp : LeftFibrationLifting p) (f : A ⟶ D) :
    LeftFibrationLifting (pullback.snd ((ihom A).map p) (mapVertex f)) := by
  have hp' := leftFibrationPullbackHom (initial.to A) p hp
    (Functor.PullbackObjObj.ofIsInitial MonoidalClosed.internalHom (initial.to A) p initialIsInitial)
  intro n i hi
  let : HasLiftingProperty Λ[n + 1, i].ι ((ihom A).map p) := hp' n i hi
  infer_instance

theorem rightFibrationRelativeSections {A D E : SSet.{u}} (p : E ⟶ D)
    (hp : RightFibrationLifting p) (f : A ⟶ D) :
    RightFibrationLifting (pullback.snd ((ihom A).map p) (mapVertex f)) := by
  have hp' := rightFibrationPullbackHom (initial.to A) p hp
    (Functor.PullbackObjObj.ofIsInitial MonoidalClosed.internalHom (initial.to A) p initialIsInitial)
  intro n i hi
  let : HasLiftingProperty Λ[n + 1, i].ι ((ihom A).map p) := hp' n i hi
  infer_instance

/-- Over a terminal base, either 1-horn extends along the constant edge. -/
theorem terminalLiftsOneHorns {D X : SSet.{u}} (t : IsTerminal D)
    (p : X ⟶ D) (i : Fin 2) : HasLiftingProperty Λ[1, i].ι p := by
  constructor
  intro a b sq
  let j := i.rev
  have hji : j ≠ i := by fin_cases i <;> decide
  let point := SSet.stdSimplex.isTerminalObj₀
  let r := point.from (Δ[1] : SSet.{u}) ≫ SSet.horn.ι i j hji
  have hr : Λ[1, i].ι ≫ r = 𝟙 _ := by
    apply SSet.horn.hom_ext'
    intro k hki
    have : k = j := by
      fin_cases i <;> fin_cases k <;> first | rfl | exact (hki rfl).elim
    subst k
    have hw : (SSet.horn.ι i j hki ≫ Λ[1, i].ι) ≫
        point.from (Δ[1] : SSet.{u}) = 𝟙 _ := point.hom_ext _ _
    simp only [r, ← Category.assoc, hw, Category.id_comp, Category.comp_id]
  exact ⟨⟨{
    l := r ≫ a
    fac_left := by rw [← Category.assoc, hr, Category.id_comp]
    fac_right := t.hom_ext _ _
  }⟩⟩

/-- Over a point, the remaining input on the left side starts in degree two. -/
theorem terminalRightFromLeftOfOuterHorns {D X : SSet.{u}} (t : IsTerminal D)
    (p : X ⟶ D) (hp : LeftFibrationLifting p)
    (h : ∀ n : ℕ, HasLiftingProperty Λ[n + 2, Fin.last (n + 2)].ι p) :
    RightFibrationLifting p := by
  intro n i _
  cases n with
  | zero => exact terminalLiftsOneHorns t p i
  | succ n =>
      by_cases hi : i = Fin.last (n + 2)
      · subst i
        exact h n
      · exact hp (n + 1) i (Fin.lt_last_iff_ne_last.mpr hi)

/-- Over a point, the remaining input on the right side starts in degree two. -/
theorem terminalLeftFromRightOfOuterHorns {D X : SSet.{u}} (t : IsTerminal D)
    (p : X ⟶ D) (hp : RightFibrationLifting p)
    (h : ∀ n : ℕ, HasLiftingProperty Λ[n + 2, (0 : Fin (n + 3))].ι p) :
    LeftFibrationLifting p := by
  intro n i _
  cases n with
  | zero => exact terminalLiftsOneHorns t p i
  | succ n =>
      by_cases hi : i = 0
      · subst i
        exact h n
      · exact hp (n + 1) i (Fin.pos_iff_ne_zero.mpr hi)

#print axioms leftFibrationPullbackHom
#print axioms rightFibrationPullbackHom
#print axioms rightFibrationRelativeSections
#print axioms terminalRightFromLeftOfOuterHorns
#print axioms terminalLeftFromRightOfOuterHorns
#print axioms leftFibrationRelativeSections
#print axioms terminalLiftsOneHorns

end HCF.RelativeSectionRestriction
