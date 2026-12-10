import test.WalkingIsoFirstAttachment

/-!
# The walking-isomorphism filtration in every dimension

Each successive stage attaches along a zeroth outer horn. Their union
is the walking isomorphism, so its forward edge is ordinary anodyne.
See Rezk, Introduction to Quasicategories, Propositions 38.7–38.8.
-/

namespace HCF.RelativeSectionRestriction

/-- A monotone map with no missing positive values cannot skip a value
between two consecutive positions. -/
private theorem adjacent_le_of_hitsPositive {m n : ℕ} {f : Fin (m + 1) → ℕ}
    (hf : Monotone f) (bound : ∀ i, f i ≤ n)
    (hits : ∀ k, 0 < k → k ≤ n → ∃ i, f i = k) (i : Fin m) :
    f i.succ ≤ f i.castSucc + 1 := by
  by_contra! h
  obtain ⟨j, hj⟩ := hits (f i.castSucc + 1) (by omega) (by have := bound i.succ; omega)
  have h₁ : i.castSucc < j :=
    lt_of_not_ge fun hle => by have := hf hle; omega
  have h₂ : j < i.succ :=
    lt_of_not_ge fun hle => by have := hf hle; omega
  change i.val < j.val at h₁
  change j.val < i.val + 1 at h₂
  omega

/-- Every monotone map with the same parity word lies pointwise above
the monotone map that bounds its values by n and hits the positive vertices up to n. -/
theorem le_of_hitsPositive_of_mod_two_eq {m n : ℕ} {f g : Fin (m + 1) → ℕ}
    (hf : Monotone f) (hg : Monotone g) (bound : ∀ i, f i ≤ n)
    (hits : ∀ k, 0 < k → k ≤ n → ∃ i, f i = k)
    (parity : ∀ i, f i % 2 = g i % 2) (i : Fin (m + 1)) : f i ≤ g i := by
  induction i using Fin.induction with
  | zero =>
    have hzero : f 0 ≤ 1 := by
      by_cases hn : 1 ≤ n
      · obtain ⟨j, hj⟩ := hits 1 (by omega) hn
        simpa only [hj] using hf (Fin.zero_le j)
      · have := bound 0
        omega
    have := parity 0
    omega
  | succ j ih =>
    have hnext := adjacent_le_of_hitsPositive hf bound hits j
    have hmono := hg (Fin.castSucc_lt_succ (i := j)).le
    have hpar := parity j.succ
    omega

/-- If the second map is also bounded by n, the same parity word
forces equality even without assuming it hits the positive values. -/
theorem eq_of_hitsPositive_of_mod_two_eq {m n : ℕ} {f g : Fin (m + 1) → ℕ}
    (hf : Monotone f) (hg : Monotone g)
    (boundF : ∀ i, f i ≤ n) (boundG : ∀ i, g i ≤ n)
    (hits : ∀ k, 0 < k → k ≤ n → ∃ i, f i = k)
    (parity : ∀ i, f i % 2 = g i % 2) : f = g := by
  funext i
  refine le_antisymm (le_of_hitsPositive_of_mod_two_eq hf hg boundF hits parity i) ?_
  induction i using Fin.reverseInduction with
  | last =>
    have hend : n ≤ f (Fin.last m) := by
      by_cases hn : 0 < n
      · obtain ⟨j, hj⟩ := hits n hn le_rfl
        simpa only [hj] using hf (Fin.le_last j)
      · omega
    exact (boundG _).trans hend
  | cast j ih =>
    have hnext := adjacent_le_of_hitsPositive hf boundF hits j
    have hmono := hg (Fin.castSucc_lt_succ (i := j)).le
    have hpar := parity j.castSucc
    omega

/-- If a positive vertex is missed, the same parity word can be encoded
in one lower dimension. At and above the gap subtract two, retaining
parity while allowing the equal colours on either side to coincide. -/
private theorem exists_lower_same_parity_of_misses {m n : ℕ} {f : Fin (m + 1) → ℕ}
    (hf : Monotone f) (bound : ∀ i, f i ≤ n + 1) {k : ℕ}
    (positive : 0 < k) (le_top : k ≤ n + 1) (miss : ∀ i, f i ≠ k) :
    ∃ g : Fin (m + 1) → ℕ, Monotone g ∧ (∀ i, g i ≤ n) ∧
      ∀ i, f i % 2 = g i % 2 := by
  let g := fun i => if f i < k then f i else f i - 2
  refine ⟨g, ?_, ?_, ?_⟩
  · intro i j hij
    have h := hf hij
    have hj := miss j
    dsimp [g]
    split_ifs <;> omega
  · intro i
    have := bound i
    dsimp [g]
    split_ifs <;> omega
  · intro i
    have := miss i
    dsimp [g]
    split_ifs <;> omega

open CategoryTheory CategoryTheory.Limits Opposite
open scoped Simplicial SSet.modelCategoryQuillen

universe u

/-- The alternating simplex starting at the source of the walking isomorphism. -/
def walkingIsoAlternatingSimplex (n : ℕ) : SSet.coherentIso.{u} _⦋n⦌ :=
  Codiscrete.equivFun.symm (fun i => ULift.up (decide (i.val % 2 = 1)))

noncomputable abbrev walkingIsoAlternatingMap (n : ℕ) :
    (Δ[n] : SSet.{u}) ⟶ SSet.coherentIso :=
  SSet.yonedaEquiv.symm (walkingIsoAlternatingSimplex.{u} n)

noncomputable abbrev walkingIsoAlternatingStage (n : ℕ) : SSet.coherentIso.{u}.Subcomplex :=
  SSet.Subcomplex.range (walkingIsoAlternatingMap.{u} n)

theorem walkingIsoAlternatingMap_color {m n : ℕ}
    (x : (Δ[n] : SSet.{u}) _⦋m⦌) (j : Fin (m + 1)) :
    (Codiscrete.equivFun ((walkingIsoAlternatingMap.{u} n).app _ x) j).down =
      decide ((x j).val % 2 = 1) := by
  rw [walkingIsoAlternatingMap, SSet.yonedaEquiv_symm_app]
  change (Codiscrete.equivFun (walkingIsoAlternatingSimplex.{u} n) (x j)).down = _
  simp [walkingIsoAlternatingSimplex]

private theorem walkingIsoAlternatingMap_eq_iff {m n k : ℕ}
    (x : (Δ[n] : SSet.{u}) _⦋m⦌) (y : (Δ[k] : SSet.{u}) _⦋m⦌) :
    (walkingIsoAlternatingMap.{u} n).app _ x = (walkingIsoAlternatingMap.{u} k).app _ y ↔
      ∀ j, (x j).val % 2 = (y j).val % 2 := by
  constructor
  · intro h j
    have hc := congrArg (fun z => (Codiscrete.equivFun z j).down) h
    simp only [walkingIsoAlternatingMap_color, decide_eq_decide] at hc
    omega
  · intro h
    apply Codiscrete.equivFun.injective
    funext j
    apply ULift.ext
    rw [walkingIsoAlternatingMap_color, walkingIsoAlternatingMap_color, h j]

private theorem hitsPositive_of_notMem_initialHorn {m n : ℕ}
    (x : (Δ[n] : SSet.{u}) _⦋m⦌)
    (hx : x ∉ (Λ[n, (0 : Fin (n + 1))] : (Δ[n] : SSet.{u}).Subcomplex).obj (op ⦋m⦌)) :
    ∀ k, 0 < k → k ≤ n → ∃ j, (x j).val = k := by
  intro k hk hkn
  let i : Fin (n + 1) := ⟨k, by omega⟩
  by_contra h
  apply hx
  refine (SSet.mem_horn_iff_notMem_range x 0).2 ⟨i, ?_, ?_⟩
  · intro hi
    have := congrArg Fin.val hi
    change k = 0 at this
    omega
  · rintro ⟨j, hj⟩
    exact h ⟨j, congrArg Fin.val hj⟩

private theorem walkingIsoAlternatingMap_mem_stage_iff {m n : ℕ}
    (x : (Δ[n + 1] : SSet.{u}) _⦋m⦌) :
    (walkingIsoAlternatingMap.{u} (n + 1)).app _ x ∈
      (walkingIsoAlternatingStage.{u} n).obj (op ⦋m⦌) ↔
        x ∈ (Λ[n + 1, (0 : Fin (n + 2))] : (Δ[n + 1] : SSet.{u}).Subcomplex).obj (op ⦋m⦌) := by
  constructor
  · rintro ⟨y, hy⟩
    by_contra hx
    have hits := hitsPositive_of_notMem_initialHorn x hx
    have bound (i) : (x i).val ≤ n + 1 := Nat.le_of_lt_succ (x i).isLt
    have hle := le_of_hitsPositive_of_mod_two_eq
      (fun _ _ hij => SSet.stdSimplex.monotone_apply x hij)
      (fun _ _ hij => SSet.stdSimplex.monotone_apply y hij) bound hits
      ((walkingIsoAlternatingMap_eq_iff x y).1 hy.symm)
    obtain ⟨j, hj⟩ := hits (n + 1) (by omega) le_rfl
    have hbound := (y j).isLt
    have hl : (x j).val ≤ (y j).val := hle j
    omega
  · intro hx
    obtain ⟨k, hk, hmiss⟩ := (SSet.mem_horn_iff_notMem_range x 0).1 hx
    have hpos : 0 < k.val := by
      exact Nat.pos_of_ne_zero fun h => hk (Fin.ext h)
    have hle : k.val ≤ n + 1 := Nat.le_of_lt_succ k.isLt
    obtain ⟨g, hmono, hbound, hpar⟩ := exists_lower_same_parity_of_misses
      (fun _ _ hij => SSet.stdSimplex.monotone_apply x hij)
      (fun j => Nat.le_of_lt_succ (x j).isLt) hpos hle
      (fun j h => hmiss ⟨j, Fin.ext h⟩)
    let y : (Δ[n] : SSet.{u}) _⦋m⦌ :=
      SSet.stdSimplex.objMk ⟨fun j => ⟨g j, Nat.lt_succ_of_le (hbound j)⟩, hmono⟩
    exact ⟨y, (walkingIsoAlternatingMap_eq_iff x y).2 hpar |>.symm⟩

/-- In every dimension, the attaching object is the zeroth outer horn. -/
theorem walkingIsoAlternatingStage_preimage (n : ℕ) :
    (walkingIsoAlternatingStage.{u} n).preimage (walkingIsoAlternatingMap.{u} (n + 1)) =
      Λ[n + 1, (0 : Fin (n + 2))] := by
  ext ⟨⟨m⟩⟩ x
  exact walkingIsoAlternatingMap_mem_stage_iff x

/-- Outside the zeroth horn the alternating simplex map is injective
in each simplicial degree. -/
theorem walkingIsoAlternatingMap_injective_off_initialHorn {m n : ℕ}
    (x y : (Δ[n] : SSet.{u}) _⦋m⦌)
    (hx : x ∉ (Λ[n, (0 : Fin (n + 1))] : (Δ[n] : SSet.{u}).Subcomplex).obj (op ⦋m⦌))
    (h : (walkingIsoAlternatingMap.{u} n).app _ x = (walkingIsoAlternatingMap.{u} n).app _ y) :
    x = y := by
  have he := eq_of_hitsPositive_of_mod_two_eq
    (fun _ _ hij => SSet.stdSimplex.monotone_apply x hij)
    (fun _ _ hij => SSet.stdSimplex.monotone_apply y hij)
    (fun j => Nat.le_of_lt_succ (x j).isLt)
    (fun j => Nat.le_of_lt_succ (y j).isLt)
    (hitsPositive_of_notMem_initialHorn x hx)
    ((walkingIsoAlternatingMap_eq_iff x y).1 h)
  exact SSet.stdSimplex.ext x y (fun j => Fin.ext (congrFun he j))

theorem walkingIsoAlternatingStage_le_succ (n : ℕ) :
    walkingIsoAlternatingStage.{u} n ≤ walkingIsoAlternatingStage.{u} (n + 1) := by
  intro d z hz
  obtain ⟨⟨m⟩⟩ := d
  obtain ⟨x, rfl⟩ := hz
  let y : (Δ[n + 1] : SSet.{u}) _⦋m⦌ :=
    SSet.stdSimplex.objMk ⟨fun j => (x j).castSucc,
      fun _ _ h => SSet.stdSimplex.monotone_apply x h⟩
  exact ⟨y, (walkingIsoAlternatingMap_eq_iff x y).2 (fun _ => rfl) |>.symm⟩

noncomputable abbrev walkingIsoAlternatingStageInclusion (n : ℕ) :
    (walkingIsoAlternatingStage.{u} n).toSSet ⟶
      (walkingIsoAlternatingStage.{u} (n + 1)).toSSet :=
  SSet.Subcomplex.homOfLE (walkingIsoAlternatingStage_le_succ n)

noncomputable abbrev walkingIsoAlternatingHornToStage (n : ℕ) :
    (Λ[n + 1, (0 : Fin (n + 2))] : SSet.{u}) ⟶ (walkingIsoAlternatingStage.{u} n).toSSet :=
  rangeAttachmentToStage (walkingIsoAlternatingStage n) (walkingIsoAlternatingMap (n + 1))
    _ (walkingIsoAlternatingStage_preimage n)

/-- Every successive stage is obtained by attaching along a zeroth outer horn. -/
theorem walkingIsoAlternatingAttachment (n : ℕ) :
    IsPushout (walkingIsoAlternatingHornToStage.{u} n) Λ[n + 1, (0 : Fin (n + 2))].ι
      (walkingIsoAlternatingStageInclusion n)
      (SSet.Subcomplex.toRange (walkingIsoAlternatingMap (n + 1))) := by
  apply rangeAttachment_isPushout
  intro d
  obtain ⟨⟨m⟩⟩ := d
  intro x hx y _ h
  exact walkingIsoAlternatingMap_injective_off_initialHorn x y hx h

theorem walkingIsoAlternatingStageInclusion_anodyne (n : ℕ) :
    SSet.anodyneExtensions (walkingIsoAlternatingStageInclusion.{u} n) :=
  MorphismProperty.of_isPushout (walkingIsoAlternatingAttachment n)
    (SSet.anodyneExtensions.horn_ι (n := n + 1) (0 : Fin (n + 2)))

theorem walkingIsoAlternatingStageInclusion_liftsLeftFibrations (n : ℕ)
    {X D : SSet.{u}} (p : X ⟶ D) (h : LeftFibrationLifting p) :
    HasLiftingProperty (walkingIsoAlternatingStageInclusion n) p :=
  let := h n 0 (by change 0 < n + 1; omega)
  (walkingIsoAlternatingAttachment n).hasLiftingProperty p

/-- Every simplex of the walking isomorphism occurs in the sequence
starting at the forward edge. -/
theorem walkingIsoAlternatingStage_iSup :
    (⨆ n : ℕ, walkingIsoAlternatingStage.{u} (n + 1)) = ⊤ := by
  apply le_antisymm le_top
  intro d z _
  obtain ⟨⟨m⟩⟩ := d
  let bit (j : Fin (m + 1)) := if (Codiscrete.equivFun z j).down then 1 else 0
  have bit_bound (j) : bit j ≤ 1 := by
    dsimp [bit]
    split <;> omega
  let x : (Δ[2 * m + 1] : SSet.{u}) _⦋m⦌ :=
    SSet.stdSimplex.objMk
      ⟨fun j => ⟨2 * j.val + bit j, by
        change 2 * j.val + bit j < 2 * m + 2
        have hj : j.val < m + 1 := j.isLt
        have := bit_bound j
        omega⟩,
        fun i j hij => by
          change i.val ≤ j.val at hij
          change 2 * i.val + bit i ≤ 2 * j.val + bit j
          by_cases h : i = j
          · simp [h]
          · have hne : i.val ≠ j.val := fun e => h (Fin.ext e)
            have := bit_bound i
            omega⟩
  simp only [Subfunctor.iSup_obj, Set.mem_iUnion]
  refine ⟨2 * m, x, ?_⟩
  apply Codiscrete.equivFun.injective
  funext j
  apply ULift.ext
  rw [walkingIsoAlternatingMap_color]
  change decide ((2 * j.val + bit j) % 2 = 1) = (Codiscrete.equivFun z j).down
  cases h : (Codiscrete.equivFun z j).down
  · have hb : bit j = 0 := by simp [bit, h]
    have hm : (2 * j.val + bit j) % 2 = 0 := by omega
    simp [hm]
  · have hb : bit j = 1 := by simp [bit, h]
    have hm : (2 * j.val + bit j) % 2 = 1 := by omega
    simp [hm]

private theorem walkingIsoAlternatingStage_monotone :
    Monotone (fun n : ℕ => walkingIsoAlternatingStage.{u} (n + 1)) :=
  monotone_nat_of_le_succ fun n => walkingIsoAlternatingStage_le_succ (n + 1)

/-- The walking isomorphism is a sequential colimit of zeroth outer-horn
attachments starting at the forward edge. -/
noncomputable def walkingIsoAlternatingStage_transfiniteComposition :
    SSet.anodyneExtensions.TransfiniteCompositionOfShape ℕ
      (walkingIsoAlternatingStage.{u} 1).ι where
  F := walkingIsoAlternatingStage_monotone.{u}.functor ⋙ SSet.Subcomplex.toSSetFunctor
  isoBot := Iso.refl _
  incl.app n := (walkingIsoAlternatingStage (n + 1)).ι
  isColimit := IsColimit.ofIsoColimit (isColimitOfPreserves SSet.Subcomplex.toSSetFunctor
    (Preorder.colimitCoconeOfIsLUB walkingIsoAlternatingStage_monotone.functor (pt := ⊤)
      (by rw [← walkingIsoAlternatingStage_iSup]; apply isLUB_iSup)).isColimit)
    (Cocone.ext (SSet.Subcomplex.topIso _))
  map_mem n _ := walkingIsoAlternatingStageInclusion_anodyne (n + 1)

theorem walkingIsoAlternatingStageOne_anodyne :
    SSet.anodyneExtensions (walkingIsoAlternatingStage.{u} 1).ι :=
  MorphismProperty.transfiniteCompositionsOfShape_le SSet.anodyneExtensions ℕ _
    ⟨walkingIsoAlternatingStage_transfiniteComposition⟩

theorem walkingIsoAlternatingMap_one :
    walkingIsoAlternatingMap.{u} 1 = walkingIsoEdge := by
  change SSet.yonedaEquiv.symm (walkingIsoAlternatingSimplex.{u} 1) =
    SSet.yonedaEquiv.symm SSet.coherentIso.hom.edge
  congr 1
  apply Codiscrete.equivFun.injective
  funext j
  fin_cases j <;> rfl

private theorem walkingIsoAlternatingMap_mono_one : Mono (walkingIsoAlternatingMap.{u} 1) := by
  rw [NatTrans.mono_iff_mono_app]
  rintro ⟨⟨m⟩⟩
  rw [mono_iff_injective]
  intro x y h
  apply SSet.stdSimplex.ext
  intro j
  apply Fin.ext
  have hpar := (walkingIsoAlternatingMap_eq_iff x y).1 h j
  have hx := (x j).isLt
  have hy := (y j).isLt
  omega

/-- Rezk 38.7: the forward edge into the walking isomorphism is anodyne
for the ordinary all-horn class. -/
theorem walkingIsoEdge_anodyne : SSet.anodyneExtensions walkingIsoEdge.{u} := by
  let := walkingIsoAlternatingMap_mono_one.{u}
  rw [← walkingIsoAlternatingMap_one,
    ← SSet.Subcomplex.toRange_ι (walkingIsoAlternatingMap.{u} 1)]
  exact SSet.anodyneExtensions.comp_mem _ _
    (SSet.anodyneExtensions.of_isIso _) walkingIsoAlternatingStageOne_anodyne

/-- An edge that already factors through a Kan complex extends to the
walking isomorphism in the target. The Kan complex need not be a subcomplex. -/
theorem walkingIsoEdge_extends_of_kanFactor {K X : SSet.{u}} [SSet.KanComplex K]
    (e : (Δ[1] : SSet.{u}) ⟶ K) (incl : K ⟶ X) :
    ∃ g : SSet.coherentIso ⟶ X, walkingIsoEdge ≫ g = e ≫ incl := by
  have : HasLiftingProperty walkingIsoEdge (terminal.from K) :=
    walkingIsoEdge_anodyne _ (by rw [← HomotopicalAlgebra.fibration_iff]; infer_instance)
  have sq : CommSq e walkingIsoEdge (terminal.from K) (terminal.from _) := ⟨by simp⟩
  exact ⟨sq.lift ≫ incl, by rw [← Category.assoc, sq.fac_left]⟩

#print axioms walkingIsoEdge_anodyne
#print axioms walkingIsoEdge_extends_of_kanFactor
#print axioms walkingIsoAlternatingStage_iSup
#print axioms walkingIsoAlternatingStageOne_anodyne
#print axioms walkingIsoAlternatingAttachment
#print axioms walkingIsoAlternatingStageInclusion_anodyne
#print axioms walkingIsoAlternatingStageInclusion_liftsLeftFibrations

#print axioms walkingIsoAlternatingStage_preimage
#print axioms walkingIsoAlternatingMap_injective_off_initialHorn

#print axioms le_of_hitsPositive_of_mod_two_eq
#print axioms eq_of_hitsPositive_of_mod_two_eq

end HCF.RelativeSectionRestriction
