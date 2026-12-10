import test.RelativeSectionOneSided

/-!
# Two-dimensional outer horns over a terminal base

Two inverse triangles and an inner tetrahedral horn give the missing
two-dimensional fillers. The argument over a terminal base uses the
existing one-sided horn predicates.
-/

namespace HCF.RelativeSectionRestriction

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory MonoidalClosed
open scoped Simplicial

universe u

local notation "δ" => SSet.stdSimplex.δ
local notation "σ" => SSet.stdSimplex.σ

private theorem fillTerminalFaces {X D : SSet.{u}} (t : IsTerminal D) {p : X ⟶ D}
    {n : ℕ} {i : Fin (n + 2)} (h : HasLiftingProperty Λ[n + 1, i].ι p)
    {f : ∀ j : Fin (n + 2), j ≠ i → ((Δ[n] : SSet.{u}) ⟶ X)}
    (hf : SSet.horn.IsCompatible f) :
    ∃ filler : (Δ[n + 1] : SSet.{u}) ⟶ X, ∀ j hj, δ j ≫ filler = f j hj := by
  have sq : CommSq hf.desc Λ[n + 1, i].ι p (t.from _) := ⟨t.hom_ext _ _⟩
  exact ⟨sq.lift, fun j hj => by
    rw [← SSet.horn.ι_ι i j hj, Category.assoc, sq.fac_left, hf.ι_desc]⟩

private theorem fillTerminalHorn {X D : SSet.{u}} (t : IsTerminal D) {p : X ⟶ D}
    {n : ℕ} {i : Fin (n + 2)} (h : HasLiftingProperty Λ[n + 1, i].ι p)
    (f : (Λ[n + 1, i] : SSet.{u}) ⟶ X) :
    ∃ filler : (Δ[n + 1] : SSet.{u}) ⟶ X, ∀ j hj, δ j ≫ filler = SSet.horn.ι i j hj ≫ f := by
  exact fillTerminalFaces t h (SSet.horn.IsCompatible.of_hom f)

private theorem terminalLeftInverseTriangle {X D : SSet.{u}} (t : IsTerminal D)
    {p : X ⟶ D} (hp : LeftFibrationLifting p) (g : (Δ[1] : SSet.{u}) ⟶ X) :
    ∃ T : (Δ[2] : SSet.{u}) ⟶ X, δ 2 ≫ T = g ∧ δ 1 ≫ T = σ 0 ≫ δ 1 ≫ g := by
  let f := SSet.horn₂₀.isPushout.desc g (σ 0 ≫ δ 1 ≫ g) (by
    symm
    exact SSet.stdSimplex.δ_comp_σ_succ_assoc (i := 0) (δ 1 ≫ g))
  obtain ⟨T, hT⟩ := fillTerminalHorn t (hp 1 0 (by decide)) f
  exact ⟨T, (hT 2 (by decide)).trans (IsPushout.inl_desc ..),
    (hT 1 (by decide)).trans (IsPushout.inr_desc ..)⟩

/-- A single inverse edge has both inverse triangles over a terminal base. -/
theorem terminalLeftFibrationInverseTriangles {X D : SSet.{u}} (t : IsTerminal D)
    {p : X ⟶ D} (hp : LeftFibrationLifting p) (g : (Δ[1] : SSet.{u}) ⟶ X) :
    ∃ L R : (Δ[2] : SSet.{u}) ⟶ X,
      δ 2 ≫ L = g ∧ δ 1 ≫ L = σ 0 ≫ δ 1 ≫ g ∧
      δ 0 ≫ R = g ∧ δ 1 ≫ R = σ 0 ≫ δ 0 ≫ g ∧ δ 2 ≫ R = δ 0 ≫ L := by
  obtain ⟨T, hT₂, hT₁⟩ := terminalLeftInverseTriangle t hp g
  let faces (j : Fin 4) (_ : j ≠ 0) : (Δ[2] : SSet.{u}) ⟶ X :=
    if j = 1 then σ 0 ≫ g else if j = 2 then σ 1 ≫ g else T
  have hFaces : SSet.horn.IsCompatible faces := by
    intro j k hj hk hjk
    fin_cases j <;> fin_cases k <;> try contradiction
    · change δ 1 ≫ σ 0 ≫ g = δ 1 ≫ σ 1 ≫ g
      exact (SSet.stdSimplex.δ_comp_σ_succ_assoc (i := 0) g).trans
        (SSet.stdSimplex.δ_comp_σ_self_assoc (i := 1) g).symm
    · change δ 2 ≫ σ 0 ≫ g = δ 1 ≫ T
      rw [hT₁]
      exact SSet.stdSimplex.δ_comp_σ_of_gt_assoc (i := 1) (j := 0) (by decide) g
    · change δ 2 ≫ σ 1 ≫ g = δ 2 ≫ T
      rw [hT₂]
      exact SSet.stdSimplex.δ_comp_σ_succ_assoc (i := 1) g
  obtain ⟨Q, hQ⟩ := fillTerminalFaces t (hp 2 0 (by decide)) hFaces
  refine ⟨T, δ 0 ≫ Q, hT₂, hT₁, ?_, ?_, ?_⟩
  · calc
      δ 0 ≫ δ 0 ≫ Q = δ 0 ≫ δ 1 ≫ Q :=
        (SSet.stdSimplex.δ_comp_δ_assoc (i := 0) (j := 0) (by decide) Q).symm
      _ = δ 0 ≫ σ 0 ≫ g := congrArg (δ 0 ≫ ·) (hQ 1 (by decide))
      _ = g := SSet.stdSimplex.δ_comp_σ_self_assoc (i := 0) g
  · calc
      δ 1 ≫ δ 0 ≫ Q = δ 0 ≫ δ 2 ≫ Q :=
        (SSet.stdSimplex.δ_comp_δ_assoc (i := 0) (j := 1) (by decide) Q).symm
      _ = δ 0 ≫ σ 1 ≫ g := congrArg (δ 0 ≫ ·) (hQ 2 (by decide))
      _ = σ 0 ≫ δ 0 ≫ g := SSet.stdSimplex.δ_comp_σ_of_le_assoc (i := 0) (j := 0) (by decide) g
  · calc
      δ 2 ≫ δ 0 ≫ Q = δ 0 ≫ δ 3 ≫ Q :=
        (SSet.stdSimplex.δ_comp_δ_assoc (i := 0) (j := 2) (by decide) Q).symm
      _ = δ 0 ≫ T := congrArg (δ 0 ≫ ·) (hQ 3 (by decide))

set_option backward.isDefEq.respectTransparency.types false in
/-- Over a terminal base, a left fibration fills the last 2-horn. -/
theorem terminalLeftFibrationLiftsLastTwoHorn {X D : SSet.{u}} (t : IsTerminal D)
    (p : X ⟶ D) (hp : LeftFibrationLifting p) :
    HasLiftingProperty Λ[2, (2 : Fin 3)].ι p := by
  constructor
  intro a b sq
  let g := SSet.horn₂₂.ι₁₂ ≫ a
  let h := SSet.horn₂₂.ι₀₂ ≫ a
  have shared : δ (0 : Fin 2) ≫ h = δ (0 : Fin 2) ≫ g :=
    SSet.horn₂₂.isPushout.w_assoc a
  obtain ⟨_, T, _, _, hT₀, hT₁, _⟩ := terminalLeftFibrationInverseTriangles t hp g
  let f := SSet.horn₂₁.isPushout.desc h (δ 2 ≫ T) (by
    change δ 0 ≫ h = δ (1 : Fin 2) ≫ δ 2 ≫ T
    rw [shared]
    calc
      δ 0 ≫ g = δ 1 ≫ σ 0 ≫ δ 0 ≫ g :=
        (SSet.stdSimplex.δ_comp_σ_succ_assoc (i := 0) (δ 0 ≫ g)).symm
      _ = δ 1 ≫ δ 1 ≫ T := congrArg (δ 1 ≫ ·) hT₁.symm
      _ = δ 1 ≫ δ 2 ≫ T :=
        (SSet.stdSimplex.δ_comp_δ_assoc (i := 1) (j := 1) (by decide) T).symm)
  obtain ⟨U, hU⟩ := fillTerminalHorn t (hp 1 1 (by decide)) f
  have hU₂ : δ 2 ≫ U = h := (hU 2 (by decide)).trans (IsPushout.inl_desc ..)
  have hU₀ : δ 0 ≫ U = δ 2 ≫ T := (hU 0 (by decide)).trans (IsPushout.inr_desc ..)
  let horn := SSet.horn₃₁.desc T (σ 1 ≫ h) U (by exact hU₀.symm)
    (by
      rw [hT₁, ← shared]
      exact (SSet.stdSimplex.δ_comp_σ_of_le_assoc (i := 0) (j := 0) (by decide) h).symm)
    (by rw [hU₂]; exact SSet.stdSimplex.δ_comp_σ_succ_assoc (i := 1) h)
  obtain ⟨Q, hQ⟩ := fillTerminalHorn t (hp 2 1 (by decide)) horn
  refine ⟨⟨{ l := δ 1 ≫ Q, fac_left := ?_, fac_right := t.hom_ext _ _ }⟩⟩
  apply SSet.horn₂₂.isPushout.hom_ext
  · rw [SSet.horn.ι_ι_assoc]
    calc
      δ 1 ≫ δ 1 ≫ Q = δ 1 ≫ δ 2 ≫ Q :=
        (SSet.stdSimplex.δ_comp_δ_assoc (i := 1) (j := 1) (by decide) Q).symm
      _ = δ 1 ≫ σ 1 ≫ h :=
        congrArg (δ 1 ≫ ·) ((hQ 2 (by decide)).trans (SSet.horn₃₁.ι₂_desc ..))
      _ = h := SSet.stdSimplex.δ_comp_σ_self_assoc (i := 1) h
  · rw [SSet.horn.ι_ι_assoc]
    calc
      δ 0 ≫ δ 1 ≫ Q = δ 0 ≫ δ 0 ≫ Q :=
        SSet.stdSimplex.δ_comp_δ_assoc (i := 0) (j := 0) (by decide) Q
      _ = δ 0 ≫ T := congrArg (δ 0 ≫ ·)
        ((hQ 0 (by decide)).trans (SSet.horn₃₁.ι₀_desc ..))
      _ = g := hT₀

set_option backward.isDefEq.respectTransparency.types false in
/-- Reversing a standard horn identifies its inclusion with the opposite inclusion. -/
noncomputable def oppositeHornArrowIso (n : ℕ) (i : Fin (n + 1)) :
    Arrow.mk Λ[n, i.rev].ι ≅ Arrow.mk (SSet.opFunctor.{u}.map Λ[n, i].ι) := by
  let e := SSet.stdSimplex.opIso.{u} (SimplexCategory.mk n)
  let A := Λ[n, i].op
  let f := A.fromPreimage e.inv
  have hf : IsIso f := by
    have (d : SimplexCategoryᵒᵖ) : IsIso (f.app d) := by
      rw [CategoryTheory.isIso_iff_bijective]
      let ed := (e.symm.app d).toEquiv
      let ed' : (A.preimage e.inv).toSSet.obj d ≃ A.toSSet.obj d :=
        ed.subtypeEquiv (p := fun x => x ∈ (A.preimage e.inv).obj d)
          (q := fun x => x ∈ A.obj d) (fun _ => Iff.rfl)
      exact ed'.bijective
    exact NatIso.isIso_of_isIso_app f
  let eA := SSet.Subcomplex.eqToIso (SSet.op_horn i).symm
  refine Arrow.isoMk (eA ≪≫ @asIso _ _ _ _ f hf) e.symm ?_
  change (eA.hom ≫ f) ≫ A.ι = Λ[n, i.rev].ι ≫ e.inv
  rw [Category.assoc, SSet.Subcomplex.fromPreimage_ι, ← Category.assoc]
  rfl

/-- Opposites transport horn lifting by reversing the missing face index. -/
theorem oppositeHornLiftingIff {X D : SSet.{u}} (p : X ⟶ D) (n : ℕ) (i : Fin (n + 1)) :
    HasLiftingProperty Λ[n, i.rev].ι (SSet.opFunctor.map p) ↔
      HasLiftingProperty Λ[n, i].ι p := by
  rw [HasLiftingProperty.iff_of_arrow_iso_left (oppositeHornArrowIso n i) _]
  let e := SSet.opFunctorCompOpFunctorIso
  exact (SSet.opEquivalence.toAdjunction.hasLiftingProperty_iff Λ[n, i].ι
    (SSet.opFunctor.map p)).trans
      (HasLiftingProperty.iff_of_arrow_iso_right _
        (Arrow.isoMk (e.app X) (e.app D) (e.hom.naturality p).symm))

private theorem oppositeLeftOfRight {X D : SSet.{u}} {p : X ⟶ D} (hp : RightFibrationLifting p) :
    LeftFibrationLifting (SSet.opFunctor.map p) := by
  intro n i hi
  have h := (oppositeHornLiftingIff p (n + 1) i.rev).2 (hp n i.rev (by
    apply Fin.pos_iff_ne_zero.mpr
    intro e
    exact Fin.ne_last_of_lt hi (Fin.rev_injective (e.trans (Fin.rev_last _).symm))))
  have hi' : i.rev.rev = i := Fin.rev_rev _
  exact hi' ▸ h

/-- The first 2-horn is the reversal of the last 2-horn. -/
theorem terminalRightFibrationLiftsFirstTwoHorn {X D : SSet.{u}} (t : IsTerminal D)
    (p : X ⟶ D) (hp : RightFibrationLifting p) :
    HasLiftingProperty Λ[2, (0 : Fin 3)].ι p := by
  apply (oppositeHornLiftingIff p 2 0).1
  exact terminalLeftFibrationLiftsLastTwoHorn
    (t.isTerminalObj SSet.opFunctor D) _ (oppositeLeftOfRight hp)

/-- Once degree two has been checked, the remaining last horns start in degree three. -/
theorem terminalRightFromLeftOfHigherOuterHorns {X D : SSet.{u}} (t : IsTerminal D)
    (p : X ⟶ D) (hp : LeftFibrationLifting p)
    (h : ∀ n : ℕ, HasLiftingProperty Λ[n + 3, Fin.last (n + 3)].ι p) :
    RightFibrationLifting p := by
  apply terminalRightFromLeftOfOuterHorns t p hp
  intro n
  cases n with
  | zero => exact terminalLeftFibrationLiftsLastTwoHorn t p hp
  | succ n => exact h n

/-- Once degree two has been checked, the remaining first horns start in degree three. -/
theorem terminalLeftFromRightOfHigherOuterHorns {X D : SSet.{u}} (t : IsTerminal D)
    (p : X ⟶ D) (hp : RightFibrationLifting p)
    (h : ∀ n : ℕ, HasLiftingProperty Λ[n + 3, (0 : Fin (n + 4))].ι p) :
    LeftFibrationLifting p := by
  apply terminalLeftFromRightOfOuterHorns t p hp
  intro n
  cases n with
  | zero => exact terminalRightFibrationLiftsFirstTwoHorn t p hp
  | succ n => exact h n

theorem relativeSectionsLeftFibrationLiftsLastTwoHorn {A D E : SSet.{u}} (p : E ⟶ D)
    (hp : LeftFibrationLifting p) (f : A ⟶ D) :
    HasLiftingProperty Λ[2, (2 : Fin 3)].ι (pullback.snd ((ihom A).map p) (mapVertex f)) :=
  terminalLeftFibrationLiftsLastTwoHorn CartesianMonoidalCategory.isTerminalTensorUnit _
    (leftFibrationRelativeSections p hp f)

theorem relativeSectionsRightFibrationLiftsFirstTwoHorn {A D E : SSet.{u}} (p : E ⟶ D)
    (hp : RightFibrationLifting p) (f : A ⟶ D) :
    HasLiftingProperty Λ[2, (0 : Fin 3)].ι (pullback.snd ((ihom A).map p) (mapVertex f)) :=
  terminalRightFibrationLiftsFirstTwoHorn CartesianMonoidalCategory.isTerminalTensorUnit _
    (rightFibrationRelativeSections p hp f)

#print axioms relativeSectionsLeftFibrationLiftsLastTwoHorn
#print axioms relativeSectionsRightFibrationLiftsFirstTwoHorn
#print axioms terminalLeftFibrationInverseTriangles
#print axioms terminalRightFromLeftOfHigherOuterHorns
#print axioms terminalLeftFromRightOfHigherOuterHorns
#print axioms terminalLeftFibrationLiftsLastTwoHorn
#print axioms terminalRightFibrationLiftsFirstTwoHorn

end HCF.RelativeSectionRestriction
