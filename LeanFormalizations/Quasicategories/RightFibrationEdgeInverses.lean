module

public import LeanFormalizations.Quasicategories.LeftRightFibrations

import LeanFormalizations.Quasicategories.Isofibrations
import Mathlib.AlgebraicTopology.Quasicategory.TwoTruncatedQuasicategory
public import Mathlib.AlgebraicTopology.SimplicialSet.HornColimits

/-!
# Right fibrations and inverse edges

Right horn lifting gives the missing edge of an inverse triangle over a
specified simplex in the base. Two such triangles show that a right
fibration with quasicategory source reflects inverse edges. Lifting the
inverse at its target and then lifting the triangle produces the lift
of the original edge at its prescribed source.

The relative triangle and edge arguments follow Brendan Murphy's
[Apache-2.0 atoms-formal development](https://github.com/Shamrock-Frost/atoms-formal/blob/e37fd87c8cbf74b8447e5bdc11080afe75447019/Atoms/ForMathlib/AlgebraicTopology/SimplicialSet/AnodyneExtensions/Right.lean)
at commit `e37fd87c8cbf74b8447e5bdc11080afe75447019`.
-/

public section

open CategoryTheory
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

open SSet

/-- Filling the last outer two-horn with prescribed final edge produces a
backward edge over the third face of the prescribed base triangle. -/
theorem exists_backwardEdge_of_lift_markedHorn₂₂ {X Y : SSet.{u}} (p : X ⟶ Y)
    {x y : X _⦋0⦌} (e : Edge x y)
    (lift : ∀ {a : (Λ[2, (2 : Fin 3)] : SSet.{u}) ⟶ X} {b : (Δ[2] : SSet.{u}) ⟶ Y}
      (sq : CommSq a Λ[2, (2 : Fin 3)].ι p b),
        horn₂₂.ι₁₂ ≫ a = yonedaEquiv.symm e.edge → sq.HasLift)
    (τ : Y _⦋2⦌) (h₀ : Y.δ 0 τ = p.app _ e.edge)
    (h₁ : Y.δ 1 τ = p.app _ (Edge.id y).edge) :
    ∃ inv : Edge y x, Nonempty (Edge.CompStruct inv e (Edge.id y)) ∧
      p.app _ inv.edge = Y.δ 2 τ := by
  obtain ⟨a, ha₁, ha₀⟩ := horn₂₂.isPushout.exists_desc
    (yonedaEquiv.symm (Edge.id y).edge) (yonedaEquiv.symm e.edge)
    (by rw [stdSimplex.δ_comp_yonedaEquiv_symm, Edge.tgt_eq,
      stdSimplex.δ_comp_yonedaEquiv_symm, Edge.tgt_eq])
  let b := yonedaEquiv.symm τ
  have sq : CommSq a Λ[2, (2 : Fin 3)].ι p b := ⟨by
    apply horn₂₂.isPushout.hom_ext
    · rw [← Category.assoc, ha₁, ← Category.assoc, horn.ι_ι,
        stdSimplex.δ_comp_yonedaEquiv_symm, h₁, yonedaEquiv_symm_comp]
    · rw [← Category.assoc, ha₀, ← Category.assoc, horn.ι_ι,
        stdSimplex.δ_comp_yonedaEquiv_symm, h₀, yonedaEquiv_symm_comp]⟩
  obtain ⟨l⟩ := (lift sq ha₀).exists_lift
  let s := yonedaEquiv l.l
  have hs₀ : X.δ 0 s = e.edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp,
      ← horn.ι_ι_assoc (2 : Fin 3) 0 (by decide) l.l, l.fac_left, ha₀,
      Equiv.apply_symm_apply]
  have hs₁ : X.δ 1 s = (Edge.id y).edge := by
    rw [← stdSimplex.yonedaEquiv_δ_comp,
      ← horn.ι_ι_assoc (2 : Fin 3) 1 (by decide) l.l, l.fac_left, ha₁,
      Equiv.apply_symm_apply]
  have hps : p.app _ s = τ := by rw [← yonedaEquiv_comp, l.fac_right]; exact Equiv.apply_symm_apply _ _
  let g : Edge y x := Edge.mk (X.δ 2 s)
    ((δ_comp_δ_self_apply (i := 1) s).symm.trans
      ((congrArg _ hs₁).trans (Edge.src_eq (Edge.id y))))
    ((δ_comp_δ_apply (i := 0) (j := 1) (by decide) s).trans
      ((congrArg _ hs₀).trans (Edge.src_eq e)))
  exact ⟨g, ⟨Edge.CompStruct.mk s rfl hs₀ hs₁⟩,
      (δ_naturality_apply p 2 s).trans (congrArg (Y.δ 2) hps)⟩

private theorem rightHorn₂₂_lift_leftInverse {X Y : SSet.{u}} (p : X ⟶ Y)
    (hp : HasLiftingProperty Λ[2, (2 : Fin 3)].ι p)
    {x y : X _⦋0⦌} (e : Edge x y) (τ : Y _⦋2⦌)
    (h₀ : Y.δ 0 τ = p.app _ e.edge)
    (h₁ : Y.δ 1 τ = p.app _ (Edge.id y).edge) :
    ∃ inv : Edge y x, Nonempty (Edge.CompStruct inv e (Edge.id y)) ∧
      p.app _ inv.edge = Y.δ 2 τ :=
  exists_backwardEdge_of_lift_markedHorn₂₂ p e (fun sq _ ↦ hp.sq_hasLift sq) τ h₀ h₁

open Truncated.HomotopyCategory₂ in
/-- A right fibration with quasicategory source reflects the existence of
a backward edge and both inverse triangles. -/
theorem rightFibrations_reflect_edgeInvStruct {X Y : SSet.{u}} {p : X ⟶ Y}
    (hp : rightFibrations p) [X.Quasicategory] {x y : X _⦋0⦌} (e : Edge x y)
    (h : Nonempty (e.map p).InvStruct) : Nonempty e.InvStruct := by
  obtain ⟨I⟩ := h
  have hh : HasLiftingProperty Λ[2, (2 : Fin 3)].ι p := hp _ (.intro 2 (by decide))
  obtain ⟨g, ⟨c₁⟩, hg⟩ := rightHorn₂₂_lift_leftInverse p hh e I.invHomId.simplex
    I.invHomId.d₀ (I.invHomId.d₁.trans (σ_naturality_apply p 0 y).symm)
  obtain ⟨t, ⟨c₂⟩, _⟩ := rightHorn₂₂_lift_leftInverse p hh g I.homInvId.simplex
    (I.homInvId.d₀.trans (hg.trans I.invHomId.d₂).symm)
    (I.homInvId.d₁.trans (σ_naturality_apply p 0 x).symm)
  have h₁ : homMk g.toTruncated ≫ homMk e.toTruncated = 𝟙 _ :=
    c₁.toTruncated.homotopyCategory₂_fac.trans (homMk_id _)
  have h₂ : homMk t.toTruncated ≫ homMk g.toTruncated = 𝟙 _ :=
    c₂.toTruncated.homotopyCategory₂_fac.trans (homMk_id _)
  have he : homMk e.toTruncated = homMk t.toTruncated := calc
    _ = (homMk t.toTruncated ≫ homMk g.toTruncated) ≫ homMk e.toTruncated := by
      rw [h₂, Category.id_comp]
    _ = _ := by rw [Category.assoc, h₁, Category.comp_id]
  have h₃ : homMk e.toTruncated ≫ homMk g.toTruncated = homMk (Edge.id x).toTruncated :=
    he.symm ▸ h₂
  exact ⟨⟨g, .ofTruncated (.ofHomotopyCategory₂Fac h₃), c₁⟩⟩

/-- A right fibration lifts an invertible edge from any prescribed source
above its source vertex. -/
theorem rightFibrations_lift_invEdge {X Y : SSet.{u}} {p : X ⟶ Y}
    (hp : rightFibrations p) {x : X _⦋0⦌} {y : Y _⦋0⦌}
    (e : Edge (p.app _ x) y) (h : Nonempty e.InvStruct) :
    ∃ (x' : X _⦋0⦌) (f : Edge x x'), (f.map p).edge = e.edge := by
  obtain ⟨I⟩ := h
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  let a : (Λ[1, (1 : Fin 2)] : SSet.{u}) ⟶ X := SSet.const x
  let b := yonedaEquiv.symm I.inv.edge
  have sq : CommSq a Λ[1, (1 : Fin 2)].ι p b := ⟨by
    apply horn.hom_ext'
    intro i hi
    have hi' : i = 0 := by
      fin_cases i
      · rfl
      · exact (hi rfl).elim
    subst i
    rw [horn.ι_ι_assoc,
      stdSimplex.δ_comp_yonedaEquiv_symm, I.inv.tgt_eq]
    change horn.ι 1 0 h01 ≫ SSet.const x ≫ p = yonedaEquiv.symm (p.app _ x)
    rw [← Category.assoc, SSet.comp_const, SSet.const_comp, yonedaEquiv_symm_zero]
  ⟩
  have hh : HasLiftingProperty Λ[1, (1 : Fin 2)].ι p := hp _ (.intro 1 (by decide))
  obtain ⟨l⟩ := (hh.sq_hasLift sq).exists_lift
  let s := yonedaEquiv l.l
  have hs : X.δ 0 s = x := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, ← horn.ι_ι_assoc 1 0 h01, l.fac_left]
    change SSet.yonedaEquiv (horn.ι 1 0 h01 ≫ SSet.const x) = x
    rw [SSet.comp_const, ← SSet.yonedaEquiv_symm_zero, Equiv.apply_symm_apply]
  let g : Edge (X.δ 1 s) x := Edge.mk s rfl hs
  have hg : p.app _ g.edge = I.inv.edge := by
    change p.app _ (yonedaEquiv l.l) = _
    rw [← SSet.yonedaEquiv_comp, l.fac_right]
    exact Equiv.apply_symm_apply _ _
  have hh₂ : HasLiftingProperty Λ[2, (2 : Fin 3)].ι p := hp _ (.intro 2 (by decide))
  obtain ⟨f, -, hf⟩ := rightHorn₂₂_lift_leftInverse p hh₂ g I.homInvId.simplex
    (I.homInvId.d₀.trans hg.symm)
    (I.homInvId.d₁.trans (σ_naturality_apply p 0 x).symm)
  exact ⟨_, f, hf.trans I.homInvId.d₂⟩

/-- A right fibration fills an outer one-horn at its source when the
bottom edge admits both inverse triangles. -/
theorem rightFibrations_hasLift_hornOneZero_of_edgeInvStruct {X Y : SSet.{u}} {p : X ⟶ Y}
    (hp : rightFibrations p) {a : (Λ[1, 0] : SSet.{u}) ⟶ X} {b : Δ[1] ⟶ Y}
    (sq : CommSq a Λ[1, 0].ι p b) (hb : Nonempty (Edge.mk' (SSet.yonedaEquiv b)).InvStruct) :
    sq.HasLift := by
  have h10 : (1 : Fin 2) ≠ 0 := by decide
  let x := SSet.yonedaEquiv (horn.ι 0 1 h10 ≫ a)
  have hsrc : Y.δ 1 (SSet.yonedaEquiv b) = p.app _ x := by
    dsimp only [x]
    rw [← SSet.yonedaEquiv_comp, Category.assoc, sq.w, horn.ι_ι_assoc,
      stdSimplex.yonedaEquiv_δ_comp]
  let e : Edge (p.app _ x) (Y.δ 0 (SSet.yonedaEquiv b)) :=
    Edge.mk (SSet.yonedaEquiv b) hsrc rfl
  obtain ⟨x', f, hf⟩ := rightFibrations_lift_invEdge hp e ⟨hb.some.ofEq rfl⟩
  refine ⟨⟨⟨SSet.yonedaEquiv.symm f.edge, ?_, ?_⟩⟩⟩
  · apply horn.hom_ext'
    intro i hi
    have hi' : i = 1 := by
      fin_cases i
      · exact (hi rfl).elim
      · rfl
    subst i
    rw [horn.ι_ι_assoc, stdSimplex.δ_comp_yonedaEquiv_symm, f.src_eq]
    exact Equiv.symm_apply_apply _ _
  · apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact hf

-- The nonidentity arrow of the walking isomorphism lifts from a chosen
-- vertex in the product, along the first projection.
open Limits in
example :
    let A := coherentIso.{0}
    let p : A ⨯ A ⟶ A := prod.fst
    let s : A ⟶ A ⨯ A := prod.lift (𝟙 A) (SSet.const coherentIso.x₀)
    ∃ (y : (A ⨯ A) _⦋0⦌) (e : Edge (s.app _ coherentIso.x₀) y),
      (e.map p).edge = coherentIso.hom.edge := by
  intro A p s
  have hA : rightFibrations (terminal.from A) := by
    intro U V i hi
    obtain ⟨_, _⟩ := hi
    exact coherentIso.rlp_terminal_from _ inferInstance
  have hp : rightFibrations p :=
    rightFibrations.of_isPullback (IsPullback.of_hasBinaryProduct' A A).flip hA
  have hs : s ≫ p = 𝟙 A := prod.lift_fst _ _
  have hx : p.app _ (s.app _ coherentIso.x₀) = coherentIso.x₀ :=
    ConcreteCategory.congr_hom (NatTrans.congr_app hs (Opposite.op ⦋0⦌)) _
  let f := coherentIso.hom.ofEq hx.symm rfl
  exact rightFibrations_lift_invEdge hp f ⟨coherentIso.invStructHom.ofEq rfl⟩

end LeanFormalizations.Quasicategories
