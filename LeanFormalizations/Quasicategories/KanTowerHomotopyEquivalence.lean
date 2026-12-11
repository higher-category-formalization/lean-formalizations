module

public import LeanFormalizations.Quasicategories.KanPullbackCospans
import LeanFormalizations.Quasicategories.CylinderMappingFiberKan
import LeanFormalizations.Quasicategories.TrivialFibrationIsoClasses
import Mathlib.CategoryTheory.Functor.OfSequence
import Mathlib.CategoryTheory.LiftingProperties.Limits

/-!
# Homotopy equivalences of countable inverse towers of Kan complexes

The limit step of HTT Lemma 2.4.5.1 (April 9, 2017, printed p. 135,
PDF p. 153) uses homotopy invariance of an inverse limit of Kan fibrations.
This file proves the countable case. A common tower has two relative trivial
Kan projections, and their inverse limit projections are trivial Kan by
successive compatible lifts. A section and the two cylinder homotopies then
give a homotopy inverse on the actual limit comparison.
-/

public section

open CategoryTheory Limits Opposite SSet HomotopicalAlgebra MorphismProperty
open scoped Simplicial SSet.modelCategoryQuillen
open MonoidalCategory

universe u v

namespace LeanFormalizations.Quasicategories

open KanHomotopyCategory
noncomputable section

section

variable {C : Type u} [Category.{v} C] [HasPullbacks C]

private abbrev towerArrow (n : ℕ) : (op (n + 1) : ℕᵒᵖ) ⟶ op n :=
  (homOfLE (Nat.le_add_right n 1)).op

private def towerRelativeComparison {F G : ℕᵒᵖ ⥤ C} (g : F ⟶ G) (n : ℕ) :
    F.obj (op (n + 1)) ⟶ pullback (g.app (op n)) (G.map (towerArrow n)) :=
  pullback.lift (F.map (towerArrow n)) (g.app (op (n + 1))) (g.naturality (towerArrow n))

private theorem hasLiftingProperty_limitMap_of_towerRelativeComparisons
    [HasLimitsOfShape ℕᵒᵖ C] {F G : ℕᵒᵖ ⥤ C} (g : F ⟶ G)
    {A B : C} (i : A ⟶ B) (h0 : HasLiftingProperty i (g.app (op 0)))
    (hn : ∀ n : ℕ, HasLiftingProperty i (towerRelativeComparison g n)) :
    HasLiftingProperty i (limMap g) where
  sq_hasLift {a b} sq := by
    let aₙ (n : ℕ) := a ≫ limit.π F (op n)
    let bₙ (n : ℕ) := b ≫ limit.π G (op n)
    have compatible (n : ℕ) : aₙ n ≫ g.app (op n) = i ≫ bₙ n := by
      dsimp only [aₙ, bₙ]
      rw [Category.assoc, ← limMap_π, ← Category.assoc, sq.w, Category.assoc]
    let W (n : ℕ) :=
      { f : B ⟶ F.obj (op n) // i ≫ f = aₙ n ∧ f ≫ g.app (op n) = bₙ n }
    let startSq : CommSq (aₙ 0) i (g.app (op 0)) (bₙ 0) := ⟨compatible 0⟩
    let : HasLiftingProperty i (g.app (op 0)) := h0
    let start : W 0 := ⟨startSq.lift, startSq.fac_left, startSq.fac_right⟩
    let step (n : ℕ) (w : W n) : { z : W (n + 1) // z.val ≫ F.map (towerArrow n) = w.val } := by
      let c : B ⟶ pullback (g.app (op n)) (G.map (towerArrow n)) :=
        pullback.lift w.val (bₙ (n + 1)) (by
          rw [w.property.2]
          exact ((Category.assoc _ _ _).trans (congrArg (b ≫ ·) (limit.w G (towerArrow n)))).symm)
      have hw : aₙ (n + 1) ≫ towerRelativeComparison g n = i ≫ c := by
        apply pullback.hom_ext
        · simp only [Category.assoc, towerRelativeComparison, c, pullback.lift_fst, w.property.1]
          change (a ≫ limit.π F (op (n + 1))) ≫ F.map (towerArrow n) = a ≫ limit.π F (op n)
          rw [Category.assoc, limit.w]
        · simp only [Category.assoc, towerRelativeComparison, c, pullback.lift_snd, compatible]
      let s : CommSq (aₙ (n + 1)) i (towerRelativeComparison g n) c := ⟨hw⟩
      let : s.HasLift := (hn n).sq_hasLift s
      have hs₁ : s.lift ≫ g.app (op (n + 1)) = bₙ (n + 1) := by
        have hh := congrArg (· ≫ pullback.snd (g.app (op n)) (G.map (towerArrow n))) s.fac_right
        simpa only [Category.assoc, towerRelativeComparison, c, pullback.lift_snd] using hh
      have hs₀ : s.lift ≫ F.map (towerArrow n) = w.val := by
        have hh := congrArg (· ≫ pullback.fst (g.app (op n)) (G.map (towerArrow n))) s.fac_right
        simpa only [Category.assoc, towerRelativeComparison, c, pullback.lift_fst] using hh
      exact ⟨⟨s.lift, s.fac_left, hs₁⟩, hs₀⟩
    let w : ∀ n, W n := Nat.rec start (fun n t => (step n t).val)
    let c : Cone F := ⟨B, NatTrans.ofOpSequence (fun n => (w n).val) (by
      intro n
      change 𝟙 B ≫ (w n).val = (w (n + 1)).val ≫ F.map (towerArrow n)
      rw [Category.id_comp]
      exact (step n (w n)).property.symm)⟩
    refine ⟨⟨{ l := limit.lift F c, fac_left := ?_, fac_right := ?_ }⟩⟩
    · apply limit.hom_ext
      intro j
      rw [Category.assoc, limit.lift_π]
      exact (w j.unop).property.1
    · apply limit.hom_ext
      intro j
      rw [Category.assoc, limMap_π, ← Category.assoc, limit.lift_π]
      exact (w j.unop).property.2

end

private theorem rlp_of_anodyne_comp
    {A B C : SSet.{u}} [A.KanComplex] [B.KanComplex] [C.KanComplex]
    (i : A ⟶ B) (p : B ⟶ C) [Fibration p]
    (hi : anodyneExtensions i) (h : HasSimplicialHomotopyInverse (i ≫ p)) :
    (monomorphisms SSet.{u}).rlp p := by
  obtain ⟨r, hr, H, h₀, h₁, _⟩ := exists_relativeDeformationRetraction_of_anodyne i hi
  have hInv := hasSimplicialHomotopyInverse_of_strictRetraction i r hr H h₀ h₁
  let X : KanHomotopyCategory.{u} := ⟨A, inferInstance⟩
  let Y : KanHomotopyCategory.{u} := ⟨B, inferInstance⟩
  let Z : KanHomotopyCategory.{u} := ⟨C, inferInstance⟩
  let : IsIso (classOf (X := X) (Y := Y) i) :=
    (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 hInv
  let : IsIso (classOf (X := X) (Y := Y) i ≫ classOf (Y := Z) p) := by
    rw [← classOf_comp]
    exact (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2 h
  let : IsIso (classOf (X := Y) (Y := Z) p) :=
    IsIso.of_isIso_comp_left (classOf (X := X) (Y := Y) i) _
  obtain ⟨s, ⟨K⟩, ⟨L⟩⟩ :=
    (isIso_classOf_iff_hasSimplicialHomotopyInverse (X := Y) (Y := Z) p).1 inferInstance
  exact rlp_monomorphisms_of_fibration_of_homotopyInverse p s K L

private theorem fibration_of_rlp_mono {A B : SSet.{u}} {p : A ⟶ B}
    (hp : (monomorphisms SSet.{u}).rlp p) : Fibration p :=
  (SSet.modelCategoryQuillen.fibration_iff _).2
    ((MorphismProperty.antitone_rlp SSet.modelCategoryQuillen.J_le_monomorphisms) _ hp)

private abbrev TrivialKan {A B : SSet.{u}} (f : A ⟶ B) :=
  (monomorphisms SSet.{u}).rlp f

private theorem rlp_of_comp_rlp
    {A B C : SSet.{u}} [A.KanComplex] [B.KanComplex] [C.KanComplex]
    (q : A ⟶ B) (p : B ⟶ C) [Fibration q]
    (hp : TrivialKan p) (h : TrivialKan (q ≫ p)) : TrivialKan q := by
  let X : KanHomotopyCategory.{u} := ⟨A, inferInstance⟩
  let Y : KanHomotopyCategory.{u} := ⟨B, inferInstance⟩
  let Z : KanHomotopyCategory.{u} := ⟨C, inferInstance⟩
  let : IsIso (classOf (X := Y) (Y := Z) p) := (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2
    (hasSimplicialHomotopyInverse_of_rlp_monomorphisms p hp)
  let : IsIso (classOf (X := X) (Y := Y) q ≫ classOf (Y := Z) p) := by
    rw [← classOf_comp]
    exact (isIso_classOf_iff_hasSimplicialHomotopyInverse _).2
      (hasSimplicialHomotopyInverse_of_rlp_monomorphisms (q ≫ p) h)
  let : IsIso (classOf (X := X) (Y := Y) q) := IsIso.of_isIso_comp_right _ (classOf (X := Y) (Y := Z) p)
  obtain ⟨s, ⟨K⟩, ⟨H⟩⟩ :=
    (isIso_classOf_iff_hasSimplicialHomotopyInverse (X := X) (Y := Y) q).1 inferInstance
  exact rlp_monomorphisms_of_fibration_of_homotopyInverse q s K H

/-- A level of the common tower with two trivial Kan projections. -/
private structure Stage {A B : SSet.{u}} (g : A ⟶ B) where
  obj : SSet.{u}
  kan : obj.KanComplex
  ins : A ⟶ obj
  left : obj ⟶ A
  right : obj ⟶ B
  ins_left : ins ≫ left = 𝟙 A
  ins_right : ins ≫ right = g
  left_trivial : TrivialKan left
  right_trivial : TrivialKan right

/-- A successor level with its transition and the two relative matching maps. -/
private structure Step {A B A' B' : SSet.{u}} {g : A ⟶ B} {g' : A' ⟶ B'}
    (s : Stage g) (a : A' ⟶ A) (b : B' ⟶ B) where
  stage : Stage g'
  transition : stage.obj ⟶ s.obj
  leftRel : stage.obj ⟶ pullback s.left a
  rightRel : stage.obj ⟶ pullback s.right b
  left_first : leftRel ≫ pullback.fst s.left a = transition
  right_first : rightRel ≫ pullback.fst s.right b = transition
  left_second : leftRel ≫ pullback.snd s.left a = stage.left
  right_second : rightRel ≫ pullback.snd s.right b = stage.right
  ins_transition : stage.ins ≫ transition = a ≫ s.ins
  leftRel_trivial : TrivialKan leftRel
  rightRel_trivial : TrivialKan rightRel

/-- Factor the graph into the pullback of the two relative matching objects. -/
private def replacementStep {A B A' B' : SSet.{u}} [A'.KanComplex] [B'.KanComplex]
    {g : A ⟶ B} {g' : A' ⟶ B'} (s : Stage g)
    (a : A' ⟶ A) (b : B' ⟶ B) [Fibration a] [Fibration b] (w : a ≫ g = g' ≫ b)
    (h : HasSimplicialHomotopyInverse g') :
    Step (g' := g') s a b := by
  let P := pullback s.left a
  let Q := pullback s.right b
  let pl := pullback.fst s.left a
  let ql := pullback.fst s.right b
  let pr := pullback.snd s.left a
  let qr := pullback.snd s.right b
  let : s.obj.KanComplex := s.kan
  let : Fibration pl := kanFibration_pullback_fst s.left a
  let : Fibration ql := kanFibration_pullback_fst s.right b
  let : P.KanComplex := isFibrant_of_fibration pl
  let : Q.KanComplex := isFibrant_of_fibration ql
  let T := pullback pl ql
  let l := pullback.fst pl ql
  let r := pullback.snd pl ql
  let : Fibration l := kanFibration_pullback_fst pl ql
  let : Fibration r := kanFibration_pullback_snd pl ql
  let : T.KanComplex := isFibrant_of_fibration l
  let f : A' ⟶ P := pullback.lift (a ≫ s.ins) (𝟙 A') (by rw [Category.assoc, s.ins_left, Category.comp_id, Category.id_comp])
  let k : A' ⟶ Q := pullback.lift (a ≫ s.ins) g' (by rw [Category.assoc, s.ins_right, w])
  let graph : A' ⟶ T := pullback.lift f k (by
    exact (pullback.lift_fst _ _ _).trans (pullback.lift_fst _ _ _).symm)
  let J := SSet.modelCategoryQuillen.J.{u}
  let d := factorizationData J.rlp.llp J.rlp graph
  let : Fibration d.p := (SSet.modelCategoryQuillen.fibration_iff _).2 d.hp
  let : d.Z.KanComplex := isFibrant_of_fibration d.p
  let lp := d.p ≫ l
  let rp := d.p ≫ r
  let L := lp ≫ pr
  let R := rp ≫ qr
  have hl₀ : d.i ≫ lp = f := by
    rw [show lp = d.p ≫ l from rfl, ← Category.assoc, d.fac]
    exact pullback.lift_fst _ _ _
  have hr₀ : d.i ≫ rp = k := by
    rw [show rp = d.p ≫ r from rfl, ← Category.assoc, d.fac]
    exact pullback.lift_snd _ _ _
  have hl : d.i ≫ L = 𝟙 A' := by
    rw [show L = lp ≫ pr from rfl, ← Category.assoc, hl₀]
    exact pullback.lift_snd _ _ _
  have hr : d.i ≫ R = g' := by
    rw [show R = rp ≫ qr from rfl, ← Category.assoc, hr₀]
    exact pullback.lift_snd _ _ _
  have hpr : TrivialKan pr := (monomorphisms SSet.{u}).rlp.of_isPullback
    (IsPullback.of_hasPullback s.left a) s.left_trivial
  have hqr : TrivialKan qr := (monomorphisms SSet.{u}).rlp.of_isPullback
    (IsPullback.of_hasPullback s.right b) s.right_trivial
  let : Fibration pr := fibration_of_rlp_mono hpr
  let : Fibration qr := fibration_of_rlp_mono hqr
  let : Fibration lp := show Fibration (d.p ≫ l) from inferInstance
  let : Fibration rp := show Fibration (d.p ≫ r) from inferInstance
  let : Fibration L := show Fibration (lp ≫ pr) from inferInstance
  let : Fibration R := show Fibration (rp ≫ qr) from inferInstance
  have hlTriv : TrivialKan L := rlp_of_anodyne_comp d.i L d.hi
    (hl ▸ (hasSimplicialHomotopyInverse_of_rlp_monomorphisms (𝟙 A')
      (fun _ _ _ _ => inferInstance)))
  have hrTriv : TrivialKan R := rlp_of_anodyne_comp d.i R d.hi (hr ▸ h)
  have hcomm : lp ≫ pl = rp ≫ ql := by
    dsimp only [lp, rp, l, r]
    rw [Category.assoc, Category.assoc, pullback.condition]
  exact ⟨⟨d.Z, inferInstance, d.i, L, R, hl, hr, hlTriv, hrTriv⟩, lp ≫ pl, lp, rp,
    rfl, hcomm.symm, rfl, rfl, by rw [← Category.assoc, hl₀]; exact pullback.lift_fst _ _ _,
    rlp_of_comp_rlp lp pr hpr hlTriv, rlp_of_comp_rlp rp qr hqr hrTriv⟩

/-- The first level uses the same construction over the terminal complex. -/
private def replacementStart {A B : SSet.{u}} [A.KanComplex] [B.KanComplex] {g : A ⟶ B}
    (h : HasSimplicialHomotopyInverse g) : Stage g := by
  let T := ⊤_ SSet.{u}
  let idT : T ⟶ T := 𝟙 T
  have hT : T.KanComplex := by
    apply (isFibrant_iff _).2
    rw [show terminal.from T = 𝟙 T from terminal.hom_ext _ _]
    infer_instance
  have htriv : TrivialKan idT := fun _ _ _ _ => inferInstance
  let s : Stage idT := ⟨T, hT, idT, idT, idT, Category.id_comp _, Category.id_comp _, htriv, htriv⟩
  let : Fibration (terminal.from A) := (isFibrant_iff _).1 inferInstance
  let : Fibration (terminal.from B) := (isFibrant_iff _).1 inferInstance
  exact (replacementStep s (terminal.from A) (terminal.from B) (terminal.hom_ext _ _) h).stage

private theorem hasInverse_comp_of_sections {X Y Z : SSet.{u}} (j : X ⟶ Z)
    {l : Z ⟶ X} {r : Z ⟶ Y} (hj : j ≫ l = 𝟙 X) (hl : TrivialKan l) (hr : TrivialKan r) :
    HasSimplicialHomotopyInverse (j ≫ r) := by
  obtain ⟨t, H, ht, H₀, H₁, _⟩ := exists_coherentSection_of_rlp_monomorphisms hr
  obtain ⟨K, K₀, K₁, _⟩ := exists_coherentHomotopy_over_of_rlp_monomorphisms hl
    (f := l ≫ j) (g := 𝟙 Z) (b := l)
    (by rw [Category.assoc, hj, Category.comp_id]) (Category.id_comp l)
  let P := homotopyOfCoherentCylinder H H₀ H₁
  let Q := homotopyOfCoherentCylinder K K₀ K₁
  refine ⟨t ≫ l,
    ⟨simplicialHomotopyOfCylinder ((j ▷ Δ[1]) ≫ P.h ≫ l) ?_ ?_⟩,
    ⟨simplicialHomotopyOfCylinder ((t ▷ Δ[1]) ≫ Q.h ≫ r) ?_ ?_⟩⟩
  · rw [SSet.ι₀_comp_assoc, P.h₀_assoc]
    simp only [Category.assoc]
  · rw [SSet.ι₁_comp_assoc, P.h₁_assoc, Category.id_comp, hj]
  · rw [SSet.ι₀_comp_assoc, Q.h₀_assoc]
    simp only [Category.assoc]
  · rw [SSet.ι₁_comp_assoc, Q.h₁_assoc, Category.id_comp, ht]

/-- A levelwise simplicial homotopy equivalence of countable towers of Kan fibrations
induces a simplicial homotopy equivalence on the actual inverse limits. -/
theorem hasSimplicialHomotopyInverse_limMap_of_kanTowers
    {F G : ℕᵒᵖ ⥤ SSet.{u}} (g : F ⟶ G)
    (hF : ∀ n, (F.obj (op n)).KanComplex)
    (hG : ∀ n, (G.obj (op n)).KanComplex)
    (hFfib : ∀ n, Fibration (F.map (homOfLE (Nat.le_add_right n 1)).op))
    (hGfib : ∀ n, Fibration (G.map (homOfLE (Nat.le_add_right n 1)).op))
    (hg : ∀ n, HasSimplicialHomotopyInverse (g.app (op n))) :
    HasSimplicialHomotopyInverse (limMap g) := by
  let step (n : ℕ) (s : Stage (g.app (op n))) :
      Step (g' := g.app (op (n + 1))) s (F.map (towerArrow n)) (G.map (towerArrow n)) := by
    let : (F.obj (op (n + 1))).KanComplex := hF (n + 1)
    let : (G.obj (op (n + 1))).KanComplex := hG (n + 1)
    let : Fibration (F.map (towerArrow n)) := hFfib n
    let : Fibration (G.map (towerArrow n)) := hGfib n
    exact replacementStep s _ _ (g.naturality (towerArrow n)) (hg (n + 1))
  let start : Stage (g.app (op 0)) := by
    let : (F.obj (op 0)).KanComplex := hF 0
    let : (G.obj (op 0)).KanComplex := hG 0
    exact replacementStart (hg 0)
  let s : ∀ n, Stage (g.app (op n)) := Nat.rec start (fun n prev => (step n prev).stage)
  let d (n : ℕ) := step n (s n)
  let transition (n : ℕ) : (s (n + 1)).obj ⟶ (s n).obj := (d n).transition
  let Z : ℕᵒᵖ ⥤ SSet.{u} := Functor.ofOpSequence (X := fun n => (s n).obj) transition
  have hz (n : ℕ) : Z.map (towerArrow n) = (d n).transition :=
    Functor.ofOpSequence_map_homOfLE_succ _ n
  let l : Z ⟶ F := NatTrans.ofOpSequence (fun n => (s n).left) (by
    intro n
    change Z.map (towerArrow n) ≫ (s n).left = (s (n + 1)).left ≫ F.map (towerArrow n)
    rw [hz]
    change (d n).transition ≫ (s n).left = (d n).stage.left ≫ F.map (towerArrow n)
    rw [← (d n).left_first, Category.assoc, pullback.condition, ← Category.assoc, (d n).left_second])
  let r : Z ⟶ G := NatTrans.ofOpSequence (fun n => (s n).right) (by
    intro n
    change Z.map (towerArrow n) ≫ (s n).right = (s (n + 1)).right ≫ G.map (towerArrow n)
    rw [hz]
    change (d n).transition ≫ (s n).right = (d n).stage.right ≫ G.map (towerArrow n)
    rw [← (d n).right_first, Category.assoc, pullback.condition, ← Category.assoc, (d n).right_second])
  let j : F ⟶ Z := NatTrans.ofOpSequence (fun n => (s n).ins) (by
    intro n
    change F.map (towerArrow n) ≫ (s n).ins = (s (n + 1)).ins ≫ Z.map (towerArrow n)
    rw [hz]
    exact (d n).ins_transition.symm)
  have h0 : j ≫ l = 𝟙 F := by
    apply NatTrans.ext
    funext x
    exact (s x.unop).ins_left
  have h1 : j ≫ r = g := by
    apply NatTrans.ext
    funext x
    exact (s x.unop).ins_right
  have hlRel (n : ℕ) : towerRelativeComparison l n = (d n).leftRel := by
    apply pullback.hom_ext
    · exact (pullback.lift_fst _ _ _).trans ((hz n).trans (d n).left_first.symm)
    · exact (pullback.lift_snd _ _ _).trans (d n).left_second.symm
  have hrRel (n : ℕ) : towerRelativeComparison r n = (d n).rightRel := by
    apply pullback.hom_ext
    · exact (pullback.lift_fst _ _ _).trans ((hz n).trans (d n).right_first.symm)
    · exact (pullback.lift_snd _ _ _).trans (d n).right_second.symm
  have hl : TrivialKan (limMap l) := fun _ _ i hi =>
    hasLiftingProperty_limitMap_of_towerRelativeComparisons l i ((s 0).left_trivial i hi)
      (fun n => by rw [hlRel]; exact (d n).leftRel_trivial i hi)
  have hr : TrivialKan (limMap r) := fun _ _ i hi =>
    hasLiftingProperty_limitMap_of_towerRelativeComparisons r i ((s 0).right_trivial i hi)
      (fun n => by rw [hrRel]; exact (d n).rightRel_trivial i hi)
  have hsplit : limMap j ≫ limMap l = 𝟙 _ := by
    change lim.map j ≫ lim.map l = _
    rw [← Functor.map_comp, h0, CategoryTheory.Functor.map_id]
    rfl
  have hfac : limMap j ≫ limMap r = limMap g := by
    change lim.map j ≫ lim.map r = lim.map g
    rw [← Functor.map_comp, h1]
  rw [← hfac]
  exact hasInverse_comp_of_sections (limMap j) hsplit hl hr

end
end LeanFormalizations.Quasicategories
