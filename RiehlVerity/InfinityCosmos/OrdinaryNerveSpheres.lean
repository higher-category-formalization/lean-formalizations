module

public import LeanFormalizations.Quasicategories.InnerHornOrdinaryNerve
public import LeanFormalizations.Quasicategories.HomotopyCategoryEdges
public import LeanFormalizations.Quasicategories.ArrowHomotopyFull
public import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
public import Mathlib.AlgebraicTopology.SimplicialSet.Boundary
public import Mathlib.AlgebraicTopology.SimplicialSet.Coskeletal

/-!
# Ordinary nerves and spheres

[Elements 1.1.5](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=19) and
[Exercise 1.1.iv](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=28).

For a quasicategory it suffices to test uniqueness at the **first inner**
horn in each dimension. First prove injectivity in every degree. Then use
the dimension bound on horns to lift into the range of this monomorphism.
Use the comparison with the homotopy category without a strict Segal hypothesis.

Mathlib [boundaries](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/Boundary.lean)
and [horns](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/Horn.lean)
by Johan Commelin, Kim Morrison, Adam Topaz (copyright 2021 Kim Morrison)
and, for horns, Joël Riou.
[Dimension](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/Dimension.lean)
and [nerves](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/Nerve.lean)
by Joël Riou (copyright 2025 and 2022, respectively).
[Coskeleta](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/Coskeletal.lean)
by Mario Carneiro, Emily Riehl and Joël Riou (copyright 2024 Emily Riehl).
[Nerve adjunction](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/NerveAdjunction.lean)
by Mario Carneiro, Emily Riehl and Joël Riou (copyright 2024 Mario Carneiro and Emily Riehl).
[Composable arrows](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/ComposableArrows/Basic.lean)
and [Kan extension](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Functor/KanExtension/Basic.lean)
by Joël Riou (copyright 2023 and 2024, respectively).
Apache-2.0, see `LICENSES/Mathlib-Apache-2.0.txt`.
-/

@[expose] public section

open CategoryTheory Opposite SSet
open scoped Simplicial

universe u v

namespace LeanFormalizations.Quasicategories.OrdinaryNerveSpheres

noncomputable section

variable {X : SSet.{u}}

/-- At most one filler for each first inner horn. -/
def Rigid (X : SSet.{u}) : Prop :=
  ∀ n : ℕ, Function.Injective (fun b : Δ[n + 2] ⟶ X ↦ (horn (n + 2) 1).ι ≫ b)

/-- The usual unique inner horn property in every dimension and at every inner index. -/
def UniqueInner (X : SSet.{u}) : Prop :=
  ∀ (n : ℕ) (i : Fin (n + 3)), 0 < i → i < Fin.last (n + 2) →
    ∀ a : (Λ[n + 2,i] : SSet.{u}) ⟶ X, ∃! b : Δ[n + 2] ⟶ X, (horn _ i).ι ≫ b = a

private theorem same_triangle (h : Rigid X) {p q : X _⦋2⦌}
    (h₀ : X.δ 0 p = X.δ 0 q) (h₂ : X.δ 2 p = X.δ 2 q) : p = q := by
  apply SSet.yonedaEquiv.symm.injective
  apply h 0
  apply horn.hom_ext
  intro j hj
  change (SSet.yonedaEquiv.symm p).app _ ((horn 2 1).ι.app _ (horn.face 1 j hj)) = _
  have w : (horn 2 1).ι.app _ (horn.face.{u} 1 j hj) = SSet.yonedaEquiv (stdSimplex.δ j) := by
    change (horn 2 1).ι.app _ (SSet.yonedaEquiv (horn.ι 1 j hj)) = _
    rw [← SSet.yonedaEquiv_comp, horn.ι_ι]
  change _ = (SSet.yonedaEquiv.symm q).app _ ((horn 2 1).ι.app _ (horn.face 1 j hj))
  rw [w, ← SSet.yonedaEquiv_comp, ← SSet.yonedaEquiv_comp]
  change SSet.yonedaEquiv (stdSimplex.map _ ≫ _) = SSet.yonedaEquiv (stdSimplex.map _ ≫ _)
  rw [SSet.yonedaEquiv_symm_naturality_left, SSet.yonedaEquiv_symm_naturality_left,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  rcases (show j = 0 ∨ j = 2 by
    fin_cases j <;> first | exact Or.inl rfl | exact Or.inr rfl | exact (hj rfl).elim) with rfl | rfl
  · exact h₀
  · exact h₂

private theorem same_edge [X.Quasicategory] (h : Rigid X) {a b : X _⦋0⦌}
    (e f : X.Edge a b) (w : HomotopyCategory.homMk e = HomotopyCategory.homMk f) :
    e.edge = f.edge := by
  obtain ⟨t⟩ : Nonempty (Edge.CompStruct (.id a) e f) :=
    ArrowHomotopyComparison.compStruct_of_homMk_comp_eq (by simpa using w)
  let s := Edge.CompStruct.idComp e
  have eq := same_triangle h (s.d₀.trans t.d₀.symm) (s.d₂.trans t.d₂.symm)
  exact s.d₁.symm.trans ((congrArg (X.δ 1) eq).trans t.d₁)

private theorem mono_of_rigid {Y : SSet.{u}} (h : Rigid X) (F : X ⟶ Y)
    (hv : Function.Injective (F.app (op ⦋0⦌))) (he : Function.Injective (F.app (op ⦋1⦌))) :
    Mono F := by
  have inj (n : ℕ) : Function.Injective (F.app (op ⦋n⦌)) := by
    induction n with
    | zero => exact hv
    | succ n ih =>
      cases n with
      | zero => exact he
      | succ n =>
        intro x y e
        apply SSet.yonedaEquiv.symm.injective
        apply h n
        have eq : SSet.yonedaEquiv.symm x ≫ F = SSet.yonedaEquiv.symm y ≫ F := by
          apply SSet.yonedaEquiv.injective
          simpa only [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] using e
        apply horn.hom_ext
        intro j hj
        apply ih
        exact ConcreteCategory.congr_hom
          (NatTrans.congr_app (congrArg ((horn _ 1).ι ≫ ·) eq) _) (horn.face 1 j hj)
  have inst (i) : Mono (F.app i) := (mono_iff_injective _).2 (inj i.unop.len)
  exact NatTrans.mono_of_mono_app F

private theorem covers [X.Quasicategory] (C : Type u) [SmallCategory C]
    (F : X ⟶ nerve C) [Mono F]
    (hv : Function.Surjective (F.app (op ⦋0⦌))) (he : Function.Surjective (F.app (op ⦋1⦌))) :
    ∀ n : ℕ, Function.Surjective (F.app (op ⦋n⦌)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => exact hv
    | 1 => exact he
    | n + 2 =>
      intro y
      let b := SSet.yonedaEquiv.symm y
      let i : Fin (n + 3) := 1
      have h₀ : 0 < i := by change (0 : ℕ) < 1; decide
      have hn : i < Fin.last (n + 2) := by change 1 < n + 2; omega
      let a := (horn (n + 2) i).ι ≫ b
      have ha : Subcomplex.range a ≤ Subcomplex.range F := by
        apply ((Subcomplex.range F).preimage_eq_top_iff a).1
        apply (Subcomplex.eq_top_iff_of_hasDimensionLT _ (n + 2)).2
        intro m hm z _
        exact ih m hm (a.app _ z)
      let l := Subcomplex.lift a ha ≫ inv (Subcomplex.toRange F)
      have hl : l ≫ F = a := by
        change (Subcomplex.lift a ha ≫ inv (Subcomplex.toRange F)) ≫
          (Subcomplex.toRange F ≫ (Subcomplex.range F).ι) = a
        rw [Category.assoc, IsIso.inv_hom_id_assoc, Subcomplex.lift_ι]
      obtain ⟨g, hg⟩ := Quasicategory.hornFilling h₀ hn l
      have e : g ≫ F = b := by
        apply (ordinaryNerve_innerHorn_restriction_bijective C i h₀ hn).injective
        exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ F) hg.symm).trans hl)
      exact ⟨SSet.yonedaEquiv g, by
        rw [← SSet.yonedaEquiv_comp, e]
        exact Equiv.apply_symm_apply _ y⟩

private theorem truncate {A B : Type*} [Category A] [Category B]
    {L : A ⥤ B} {R : B ⥤ A} (a : L ⊣ R) {x y : A}
    (e : y ≅ R.obj (L.obj y)) (h : e.hom = a.unit.app y)
    (f : L.obj x ⟶ L.obj y) :
    L.map ((a.unit.app x ≫ R.map f) ≫ e.inv) = f := by
  have eq : L.map e.inv = a.counit.app (L.obj y) := by
    apply (cancel_epi (L.map e.hom)).1
    rw [← Functor.map_comp, e.hom_inv_id, L.map_id, h]
    exact (a.left_triangle_components y).symm
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, eq]
  have w : L.map (R.map f) ≫ a.counit.app (L.obj y) = a.counit.app (L.obj x) ≫ f :=
    a.counit.naturality f
  rw [w, ← Category.assoc]
  exact (congrArg (· ≫ f) (a.left_triangle_components x)).trans (Category.id_comp _)

/-- Restriction of the actual nerve adjunction unit agrees with the
unit for truncated simplicial sets. -/
theorem unit_truncated (X : SSet.{u}) :
    (truncation 2).map (nerveAdjunction.unit.app X) =
      Truncated.HomotopyCategory.homToNerveMk (𝟭 X.HomotopyCategory) :=
  truncate (SSet.coskAdj 2) (x := X) (y := nerve X.HomotopyCategory)
    (Nerve.cosk₂Iso.app (hoFunctor.obj X)) rfl
    (Truncated.nerve₂Adj.unit.app ((truncation 2).obj X))


abbrev comparison (X : SSet.{u}) : X ⟶ nerve X.HomotopyCategory :=
  nerveAdjunction.unit.app X

theorem vertex (x : X _⦋0⦌) :
    (comparison X).app _ x = nerveEquiv.symm (HomotopyCategory.mk x) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (unit_truncated X)
    (op ⟨⦋0⦌, by decide⟩)) x

theorem edge {a b : X _⦋0⦌} (e : X.Edge a b) :
    (comparison X).app _ e.edge = ComposableArrows.mk₁ (HomotopyCategory.homMk e) :=
  (ConcreteCategory.congr_hom (NatTrans.congr_app (unit_truncated X)
    (op ⟨⦋1⦌, by decide⟩)) e.edge).trans
      (Truncated.HomotopyCategory.homToNerveMk_app_edge (𝟭 _) e.toTruncated)

/-- Exercise 1.1.iv, with uniqueness needed only at index one. -/
theorem isIso_comparison [X.Quasicategory] (h : Rigid X) : IsIso (comparison X) := by
  have hv : Function.Bijective ((comparison X).app (op ⦋0⦌)) := by
    rw [show ((comparison X).app (op ⦋0⦌) : _ → _) =
      (HomotopyCategory.objEquiv (X := X)).symm.trans nerveEquiv.symm from funext vertex]
    exact Equiv.bijective _
  have hi : Function.Injective ((comparison X).app (op ⦋1⦌)) := by
    intro p q w
    have hs (i : Fin 2) : X.δ i p = X.δ i q := by
      apply hv.injective
      rw [SimplicialObject.δ_def, (comparison X).naturality_apply,
        (comparison X).naturality_apply, w]
    let e := Edge.mk' p
    let f := Edge.mk q (hs 1).symm (hs 0).symm
    apply same_edge h e f
    apply (nerve.homEquiv (x := ComposableArrows.mk₀ (HomotopyCategory.mk _))
      (y := ComposableArrows.mk₀ (HomotopyCategory.mk _))).symm.injective
    apply Truncated.Edge.ext
    exact (edge e).symm.trans (w.trans (edge f))
  have he : Function.Surjective ((comparison X).app (op ⦋1⦌)) := by
    intro a
    obtain ⟨_, _, f, rfl⟩ := ComposableArrows.mk₁_surjective a
    obtain ⟨e, rfl⟩ := exists_edge_of_homotopyCategory_hom (X := X) f
    exact ⟨e.edge, edge e⟩
  let _ := mono_of_rigid h (comparison X) hv.injective hi
  have inst (d) : IsIso ((comparison X).app d) := (isIso_iff_bijective _).2
    ⟨(mono_iff_injective _).1 inferInstance,
      covers _ (comparison X) hv.surjective he d.unop.len⟩
  exact NatIso.isIso_of_isIso_app _

theorem rigid_of_unique (h : UniqueInner X) : Rigid X := by
  intro n a b e
  have h₀ : (0 : Fin (n + 3)) < 1 := by change (0 : ℕ) < 1; decide
  have hn : 1 < Fin.last (n + 2) := by change 1 < n + 2; omega
  exact (h n 1 h₀ hn _).unique rfl e.symm

theorem quasi_of_unique (h : UniqueInner X) : X.Quasicategory := by
  constructor
  intro n i a h₀ hn
  obtain ⟨b, hb, _⟩ := h n i h₀ hn a
  exact ⟨b, hb.symm⟩

/-- In particular, the comparison with the nerve of the homotopy category
is an isomorphism under the standard unique inner horn condition. -/
def nerveIso (h : UniqueInner X) : X ≅ nerve X.HomotopyCategory :=
  let _ := quasi_of_unique h
  let _ := isIso_comparison (rigid_of_unique h)
  asIso (comparison X)

theorem nerveIso_hom (h : UniqueInner X) : (nerveIso h).hom = nerveAdjunction.unit.app X := rfl

variable {C : Type u} [Category.{v} C]

theorem unique_of_nerve (C : Type u) [Category.{v} C] : UniqueInner (nerve C) := by
  intro n i h₀ hn a
  exact (Function.bijective_iff_existsUnique _).1
    (ordinaryNerve_innerHorn_restriction_bijective C i h₀ hn) a

/-- A sphere in any dimension ≥ 2 has at most one filler in an ordinary nerve. -/
theorem at_most_one (n : ℕ) :
    Function.Injective (fun b : Δ[n + 2] ⟶ nerve C ↦ (boundary (n + 2)).ι ≫ b) := by
  have h : horn.{max u v} (n + 2) 1 ≤ boundary (n + 2) := by
    rw [horn_eq_iSup]
    exact iSup_le fun j ↦ face_singleton_compl_le_boundary _
  intro a b e
  apply rigid_of_unique (unique_of_nerve C) n
  exact (Category.assoc _ _ _).trans
    ((congrArg (Subcomplex.homOfLE h ≫ ·) e).trans (Category.assoc _ _ _).symm)

private theorem face {n : ℕ} (i : Fin (n + 2)) (b : Δ[n + 1] ⟶ nerve C) :
    SSet.yonedaEquiv (boundary.ι i ≫ (boundary (n + 1)).ι ≫ b) =
      (nerve C).δ i (SSet.yonedaEquiv b) := by
  rw [← Category.assoc, boundary.ι_ι]
  exact (SSet.yonedaEquiv_naturality (SimplexCategory.δ i) b).symm

/-- The diagonal is the composite of the two consecutive edges of the
given boundary, as an equation in C. -/
theorem triangle (a : (∂Δ[2] : SSet) ⟶ nerve C) :
    (∃ b : Δ[2] ⟶ nerve C, (boundary 2).ι ≫ b = a) ↔
      ∃ (x y z : C) (f : x ⟶ y) (g : y ⟶ z),
        SSet.yonedaEquiv (boundary.ι 2 ≫ a) = ComposableArrows.mk₁ f ∧
        SSet.yonedaEquiv (boundary.ι 0 ≫ a) = ComposableArrows.mk₁ g ∧
        SSet.yonedaEquiv (boundary.ι 1 ≫ a) = ComposableArrows.mk₁ (f ≫ g) := by
  constructor
  · rintro ⟨b, rfl⟩
    obtain ⟨x, y, z, f, g, h⟩ := ComposableArrows.mk₂_surjective (SSet.yonedaEquiv b)
    have d (i : Fin 3) := (face i b).trans (congrArg ((nerve C).δ i) h)
    exact ⟨x, y, z, f, g, (d 2).trans (nerve.δ₂_mk₂_eq f g),
      (d 0).trans (nerve.δ₀_mk₂_eq f g), (d 1).trans (nerve.δ₁_mk₂_eq f g)⟩
  · rintro ⟨x, y, z, f, g, h₂,h₀,h₁⟩
    refine ⟨SSet.yonedaEquiv.symm (ComposableArrows.mk₂ f g), boundary.hom_ext ?_⟩
    intro i
    apply SSet.yonedaEquiv.injective
    erw [face, Equiv.apply_symm_apply]
    fin_cases i
    · exact (nerve.δ₀_mk₂_eq f g).trans h₀.symm
    · exact (nerve.δ₁_mk₂_eq f g).trans h₁.symm
    · exact (nerve.δ₂_mk₂_eq f g).trans h₂.symm

/-- Every sphere above dimension two is uniquely filled. The inclusion
is invertible on 2-truncations, and the nerve is a right Kan extension. -/
theorem sphere (n : ℕ) (a : (∂Δ[n + 3] : SSet) ⟶ nerve C) :
    ∃! b : Δ[n + 3] ⟶ nerve C, (boundary (n + 3)).ι ≫ b = a := by
  let T := SSet.truncation.{max u v} 2
  let j := (boundary.{max u v} (n + 3)).ι
  have h (d) : IsIso ((T.map j).app d) := by
    apply (isIso_iff_bijective _).2
    constructor
    · exact Subtype.val_injective
    · intro x
      refine ⟨⟨x, ?_⟩, rfl⟩
      obtain ⟨⟨⟨m⟩, hm⟩⟩ := d
      change m ≤ 2 at hm
      change x ∈ (boundary (n + 3)).obj (op ⦋m⦌)
      rw [boundary_obj_eq_univ m (n + 3) (by omega)]
      trivial
  let _ := NatIso.isIso_of_isIso_app (T.map j)
  let L := (SimplexCategory.Truncated.inclusion 2).op
  let Y := nerve C
  let E (B : SSet.{max u v}) : (B ⟶ Y) ≃ (T.obj B ⟶ T.obj Y) :=
    Y.homEquivOfIsRightKanExtension (𝟙 (L ⋙ Y)) B
  have he {B : SSet.{max u v}} (b : B ⟶ Y) : E B b = T.map b := Category.comp_id (T.map b)
  let b := (E _).symm (inv (T.map j) ≫ T.map a)
  have hb : j ≫ b = a := by
    apply (E _).injective
    rw [he, he, T.map_comp, ← he, Equiv.apply_symm_apply, IsIso.hom_inv_id_assoc]
  exact ⟨b, hb, fun c hc ↦ at_most_one (n + 1) (hc.trans hb.symm)⟩

/-- An arbitrary parenthesized composite of consecutive spine arrows. -/
inductive SpineComposite {n : ℕ} (s : ComposableArrows C n) :
    ∀ {i j : Fin (n + 1)}, (s.obj i ⟶ s.obj j) → Prop
  | nil (i : Fin (n + 1)) : SpineComposite s (𝟙 (s.obj i))
  | step (i : Fin n) :
      SpineComposite s (s.map (homOfLE (Fin.castSucc_le_succ i)))
  | join {i j k : Fin (n + 1)} {f : s.obj i ⟶ s.obj j} {g : s.obj j ⟶ s.obj k} :
      SpineComposite s f → SpineComposite s g → SpineComposite s (f ≫ g)

/-- Any parenthesization on any interval in a nerve simplex gives the actual
edge of the simplex, and that edge can always be obtained from the spine. -/
theorem spine {n : ℕ} (s : ComposableArrows C n) {i j : Fin (n + 1)}
    (h : i ≤ j) (f : s.obj i ⟶ s.obj j) :
    SpineComposite s f ↔ f = s.map (homOfLE h) := by
  constructor
  · intro p
    have aux {a b : Fin (n + 1)} {g : s.obj a ⟶ s.obj b} (q : SpineComposite s g) :
        ∃ e : a ≤ b, g = s.map (homOfLE e) := by
      induction q with
      | nil a => exact ⟨le_rfl, (s.map_id a).symm⟩
      | step a => exact ⟨_, rfl⟩
      | join _ _ l r =>
        obtain ⟨e, rfl⟩ := l
        obtain ⟨d, rfl⟩ := r
        exact ⟨le_trans e d, (s.map_comp _ _).symm⟩
    exact (aux p).choose_spec
  · rintro rfl
    obtain ⟨j, hj⟩ := j
    induction j with
    | zero =>
      have e : i = ⟨0, hj⟩ := le_antisymm h (Fin.zero_le _)
      subst i
      exact (s.map_id _).symm ▸ SpineComposite.nil _
    | succ j ih =>
      by_cases e : i = ⟨j + 1, hj⟩
      · subst i
        exact (s.map_id _).symm ▸ SpineComposite.nil _
      let k : Fin n := ⟨j, by omega⟩
      have l : i ≤ k.castSucc := by
        have hl : i.val < j + 1 := lt_of_le_of_ne h (fun he ↦ e (Fin.ext he))
        exact Nat.le_of_lt_succ hl
      have p : SpineComposite s (s.map (homOfLE l)) := ih _ l
      exact (s.map_comp _ _).symm ▸ p.join (.step k)

/-- Ordinals give the standard simplices. -/
abbrev ordinal (n : ℕ) : Δ[n] ≅ nerve (ULift.{u} (Fin (n + 1))) :=
  stdSimplex.isoNerve n

end

end LeanFormalizations.Quasicategories.OrdinaryNerveSpheres
