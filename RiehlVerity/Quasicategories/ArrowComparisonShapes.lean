module

public import LeanFormalizations.Quasicategories.ArrowHomotopySmothering

@[expose] public section

open CategoryTheory MonoidalCategory MonoidalClosed SSet Opposite
open scoped Simplicial

namespace LeanFormalizations.Quasicategories.ArrowComparisonCounterexample

noncomputable section

/-- Colors mark the two ends. An ordered pair has a freely chosen tag.
The triangle labels are normalized and satisfy the additive tetrahedron law. -/
@[ext] structure Data (V : Type) [LinearOrder V] where
  color : V →o Fin 2
  tag : V → V → Bool
  diag : ∀ i, tag i i = false
  area : V → V → V → ℤ
  left : ∀ i j, area i i j = 0
  right : ∀ i j, area i j j = 0
  pure : ∀ i j k, color i = color j → color j = color k → area i j k = 0
  cocycle : ∀ i j k l, area i j k + area i k l = area i j l + area j k l

def Data.reindex {V W : Type} [LinearOrder V] [LinearOrder W] (s : Data V) (f : W →o V) :
    Data W where
  color := s.color.comp f
  tag i j := s.tag (f i) (f j)
  diag := fun i ↦ s.diag (f i)
  area i j k := s.area (f i) (f j) (f k)
  left := fun i j ↦ s.left (f i) (f j)
  right := fun i j ↦ s.right (f i) (f j)
  pure := fun i j k ↦ s.pure (f i) (f j) (f k)
  cocycle := fun i j k l ↦ s.cocycle (f i) (f j) (f k) (f l)

def Q : SSet.{0} where
  obj n := Data (Fin (n.unop.len + 1))
  map f := ↾fun s ↦ s.reindex f.unop.toOrderHom
  map_id _ := rfl
  map_comp _ _ := rfl


section Horn

variable {n : ℕ}
local notation "V" => Fin (n + 1)

private theorem retract (s : Finset V) (hs : s.Nonempty) :
    ∃ f : V →o V, (∀ x, f x ∈ s) ∧ ∀ x ∈ s, f x = x := by
  let t (x : V) := s.filter (· ≤ x)
  let f (x : V) := if h : (t x).Nonempty then (t x).max' h else s.min' hs
  have hf (x : V) : f x ∈ s := by
    unfold f
    split
    · exact (Finset.mem_filter.mp (Finset.max'_mem _ _)).1
    · exact Finset.min'_mem _ _
  have mono : Monotone f := by
    intro x y h
    by_cases ht : (t x).Nonempty
    · obtain ⟨hm, hl⟩ := Finset.mem_filter.mp ((t x).max'_mem ht)
      have hy : (t x).max' ht ∈ t y := Finset.mem_filter.mpr ⟨hm, hl.trans h⟩
      simp only [f, dite_eq_left ht, dite_eq_left (show (t y).Nonempty from ⟨_, hy⟩)]
      exact Finset.le_max' _ _ hy
    · rw [show f x = _ from dite_eq_right ht]
      exact Finset.min'_le _ _ (hf y)
  refine ⟨⟨f, mono⟩, hf, fun x hx ↦ ?_⟩
  have ht : x ∈ t x := Finset.mem_filter.mpr ⟨hx, le_rfl⟩
  change f x = x
  rw [show f x = _ from dite_eq_left (show (t x).Nonempty from ⟨_, ht⟩)]
  exact le_antisymm (Finset.mem_filter.mp ((t x).max'_mem ⟨_, ht⟩)).2 (Finset.le_max' _ _ ht)

private theorem faceData (k : V) (σ : (Λ[n, k] : SSet.{0}) ⟶ Q) (j : V) (hj : j ≠ k) :
    ∃ d : Data V, ∀ {m : ℕ} (x : (Λ[n, k] : SSet.{0}) _⦋m⦌), j ∉ Set.range ⇑x.val →
      σ.app _ x = d.reindex (stdSimplex.asOrderHom x.val) := by
  obtain ⟨f, hf, fix⟩ := retract (Finset.univ.erase j) ⟨k, Finset.mem_erase.mpr
    ⟨hj.symm, Finset.mem_univ _⟩⟩
  let y : (Λ[n, k] : SSet.{0}) _⦋n⦌ :=
    ⟨stdSimplex.objEquiv.symm (SimplexCategory.mkHom f),
      (mem_horn_iff_notMem_range _ _).mpr ⟨j, hj, by
        rintro ⟨i, hi⟩
        exact (Finset.mem_erase.mp (hf i)).1 hi⟩⟩
  refine ⟨σ.app _ y, fun {_} x hx ↦ ?_⟩
  have h := ConcreteCategory.congr_hom (σ.naturality (stdSimplex.objEquiv x.val).op) y
  have he : (Λ[n, k] : SSet.{0}).map (stdSimplex.objEquiv x.val).op y = x := by
    apply Subtype.ext
    ext i : 1
    exact fix (x.val i) (Finset.mem_erase.mpr ⟨fun e ↦ hx ⟨i,e⟩, Finset.mem_univ _⟩)
  simp only [types_comp_apply, he] at h
  exact h

/-- The data on all faces containing k determine consistent edge tags,
vertex colors and potentials based at k. Unspecified pairs can be set to zero. -/
private theorem pairs (k : V) (σ : (Λ[n, k] : SSet.{0}) ⟶ Q) :
    ∃ (c : V → Fin 2) (t : V → V → Bool) (b : V → V → ℤ),
      (∀ i, t i i = false) ∧ (∀ i j, c i = c k → c k = c j → b i j = 0) ∧
      (∀ i, b i i = 0) ∧
      ∀ j, j ≠ k → ∃ d : Data V,
        (∀ {m : ℕ} (x : (Λ[n, k] : SSet.{0}) _⦋m⦌), j ∉ Set.range ⇑x.val →
          σ.app _ x = d.reindex (stdSimplex.asOrderHom x.val)) ∧
        (∀ u, u ≠ j → c u = d.color u) ∧
        ∀ u v, u ≠ j → v ≠ j → t u v = d.tag u v ∧ b u v = d.area k u v := by
  classical
  choose d hd using faceData k σ
  let P (u v j : V) := j ≠ k ∧ u ≠ j ∧ v ≠ j
  let read (u v : V) : Fin 2 × Bool × ℤ :=
    if h : ∃ j, P u v j then
      let a := d h.choose h.choose_spec.1
      (a.color u, a.tag u v, a.area k u v)
    else (0, false, 0)
  have agree (u v j : V) (h : P u v j) :
      read u v = ((d j h.1).color u, (d j h.1).tag u v, (d j h.1).area k u v) := by
    have ex : ∃ i, P u v i := ⟨j, h⟩
    rw [show read u v = _ from dite_eq_left ex]
    let i := ex.choose
    have hi : P u v i := ex.choose_spec
    let s := (Finset.univ.erase j).erase i
    have mem (w : V) (a : w ≠ j) (b : w ≠ i) : w ∈ s :=
      Finset.mem_erase.mpr ⟨b, Finset.mem_erase.mpr ⟨a, Finset.mem_univ _⟩⟩
    obtain ⟨f,hf,fix⟩ := retract s ⟨k, mem k h.1.symm hi.1.symm⟩
    let y : Δ[n] _⦋n⦌ := stdSimplex.objEquiv.symm (SimplexCategory.mkHom f)
    have oi : i ∉ Set.range ⇑y := by
      rintro ⟨w,hw⟩
      exact (Finset.mem_erase.mp (hf w)).1 hw
    have oj : j ∉ Set.range ⇑y := by
      rintro ⟨w,hw⟩
      exact (Finset.mem_erase.mp (Finset.mem_erase.mp (hf w)).2).1 hw
    let x : (Λ[n,k] : SSet.{0}) _⦋n⦌ :=
      ⟨y, (mem_horn_iff_notMem_range _ _).mpr ⟨i,hi.1,oi⟩⟩
    have e : (d i hi.1).reindex f = (d j h.1).reindex f :=
      (hd i hi.1 x oi).symm.trans (hd j h.1 x oj)
    have a := congrArg (fun z : Data V ↦ (z.color u, z.tag u v, z.area k u v)) e
    change ((d i hi.1).color (f u), (d i hi.1).tag (f u) (f v),
        (d i hi.1).area (f k) (f u) (f v)) =
      ((d j h.1).color (f u), (d j h.1).tag (f u) (f v),
        (d j h.1).area (f k) (f u) (f v)) at a
    rw [fix k (mem _ h.1.symm hi.1.symm),
      fix u (mem _ h.2.1 hi.2.1), fix v (mem _ h.2.2 hi.2.2)] at a
    exact a
  have hc (u j : V) (hj : j ≠ k) (hu : u ≠ j) : (read u u).1 = (d j hj).color u :=
    congrArg Prod.fst (agree u u j ⟨hj,hu,hu⟩)
  refine ⟨fun u ↦ (read u u).1, fun u v ↦ (read u v).2.1, fun u v ↦ (read u v).2.2,
    ?_, ?_, ?_, fun j hj ↦ ⟨d j hj, hd j hj, fun u ↦ hc u j hj, ?_⟩⟩
  · intro u
    change (read u u).2.1 = false
    unfold read
    split
    · exact Data.diag _ _
    · rfl
  · intro u v a b
    dsimp only at a b ⊢
    by_cases h : ∃ j, P u v j
    · obtain ⟨j,hj,hu,hv⟩ := h
      rw [agree u v j ⟨hj,hu,hv⟩]
      rw [hc u j hj hu, hc k j hj hj.symm] at a
      rw [hc k j hj hj.symm, hc v j hj hv] at b
      exact (d j hj).pure _ _ _ a.symm (a.trans b)
    · simp only [read, dite_eq_right h]
  · intro u
    change (read u u).2.2 = 0
    unfold read
    split
    · exact Data.right _ _ _
    · rfl
  · intro u v hu hv
    dsimp only
    rw [agree u v j ⟨hj,hu,hv⟩]
    exact ⟨rfl,rfl⟩

/-- Cone the cocycle to the missing vertex. If a monochromatic triangle
has a different color from k, it misses one endpoint and is already in the horn. -/
instance : Quasicategory Q where
  hornFilling' := by
    intro m k σ h₀ h₁
    obtain ⟨c,t,b,dt,p,db,face⟩ := pairs k σ
    have localMono (i j l : Fin (m + 3)) (hl : l ≠ k) (hi : i ≠ l) (hj : j ≠ l)
        (h : i ≤ j) : c i ≤ c j := by
      obtain ⟨d,_,hc,_⟩ := face l hl
      rw [hc i hi, hc j hj]
      exact d.color.monotone h
    have mono : Monotone c := by
      intro i j h
      by_cases hi : i = 0
      · by_cases hj : j = Fin.last (m + 2)
        · subst i j
          exact (localMono _ k _ h₁.ne' (by omega) h₁.ne h₀.le).trans
            (localMono k _ _ h₀.ne h₀.ne' (by omega) h₁.le)
        · exact localMono _ _ _ h₁.ne' (by rw [hi]; omega) hj h
      · exact localMono _ _ _ h₀.ne hi ((Fin.pos_of_ne_zero hi).trans_le h).ne' h
    let a (u v w : Fin (m + 3)) := b u v + b v w - b u w
    have recover (l : Fin (m + 3)) (d : Data (Fin (m + 3)))
        (hb : ∀ u v, u ≠ l → v ≠ l → t u v = d.tag u v ∧ b u v = d.area k u v)
        (u v w) (hu : u ≠ l) (hv : v ≠ l) (hw : w ≠ l) : a u v w = d.area u v w := by
      unfold a
      rw [(hb u v hu hv).2, (hb v w hv hw).2, (hb u w hu hw).2, d.cocycle]
      omega
    have pure (u v w) (h : c u = c v) (h' : c v = c w) : a u v w = 0 := by
      rcases lt_trichotomy (c u) (c k) with hl | he | hg
      · obtain ⟨d,_,hc,hb⟩ := face _ h₁.ne'
        have e (x) (hx : c x = c u) : x ≠ Fin.last (m + 2) :=
          fun eq ↦ (not_le.mpr hl) (hx ▸ mono (eq.symm ▸ h₁.le))
        have hu := e u rfl
        have hv := e v h.symm
        have hw := e w (h.trans h').symm
        rw [recover _ d hb _ _ _ hu hv hw]
        rw [hc u hu,hc v hv] at h
        rw [hc v hv,hc w hw] at h'
        exact d.pure _ _ _ h h'
      · have hv := h.symm.trans he
        have hw := h'.symm.trans hv
        simp only [a, p u v he hv.symm, p v w hv hw.symm, p u w he hw.symm, add_zero, sub_zero]
      · obtain ⟨d,_,hc,hb⟩ := face _ h₀.ne
        have e (x) (hx : c x = c u) : x ≠ 0 :=
          fun eq ↦ (not_le.mpr hg) (hx ▸ mono (eq.symm ▸ h₀.le))
        have hu := e u rfl
        have hv := e v h.symm
        have hw := e w (h.trans h').symm
        rw [recover _ d hb _ _ _ hu hv hw]
        rw [hc u hu,hc v hv] at h
        rw [hc v hv,hc w hw] at h'
        exact d.pure _ _ _ h h'
    let z : Data (Fin (m + 3)) :=
      ⟨⟨c, mono⟩, t, dt, a, by intros; simp [a,db], by intros; simp [a,db], pure,
        by intros; unfold a; omega⟩
    let τ : Δ[m+2] ⟶ Q :=
      { app := fun _ ↦ ↾fun x ↦ z.reindex (stdSimplex.asOrderHom x)
        naturality := by intros; rfl }
    refine ⟨τ, ?_⟩
    ext s x
    obtain ⟨⟨s⟩⟩ := s
    obtain ⟨l,hl,hx⟩ := (mem_horn_iff_notMem_range x.val k).mp x.property
    obtain ⟨d,hd,hc,hb⟩ := face l hl
    have miss (u) : x.val u ≠ l := fun e ↦ hx ⟨u,e⟩
    refine (hd x hx).trans ?_
    change d.reindex (stdSimplex.asOrderHom x.val) = z.reindex (stdSimplex.asOrderHom x.val)
    apply Data.ext
    · exact OrderHom.ext _ _ <| funext fun u ↦ (hc _ (miss u)).symm
    · exact funext fun u ↦ funext fun v ↦ (hb _ _ (miss u) (miss v)).1.symm
    · exact funext fun u ↦ funext fun v ↦ funext fun w ↦
        (recover l d hb _ _ _ (miss u) (miss v) (miss w)).symm

end Horn

end

end LeanFormalizations.Quasicategories.ArrowComparisonCounterexample
