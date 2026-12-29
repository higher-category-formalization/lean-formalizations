module

public import RiehlVerity.InfinityCosmos.TerminalCriteria
public import RiehlVerity.Quasicategories.RelativeTerminalLift

/-!
# Terminal-preserving isofibrations and strict fibers

[Riehl–Verity, *Elements*, Lemma F.1.2, p.553](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=567).

Use the relative boundary filler of `RelativeTerminalLift` (Hub #4739)
with F.1.1 to pass between right adjoints and final vertices. Given a
compatible pair of terminal points, fill in the second factor first.
Its image is the prescribed simplex downstairs. The relative lift then
has exactly that image, so the two fillers glue in the created pullback.
For the fiber over the image of the terminal point, the second factor
is the point itself. No lifting statement for arbitrary functors is used.

Mathlib [pullback lifts](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/IsPullback/Defs.lean#L106-L127)
and [pullback preservation](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/IsPullback/Basic.lean#L794-L801)
by Kim Morrison, Joël Riou and Calle Sönne (copyright 2022 Kim Morrison),
[identity adjunction](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Adjunction/Basic.lean#L106-L110)
by Yuma Mizuno and Fernando Chu (copyright 2023 Yuma Mizuno).
Apache-2.0, see `LICENSES/Mathlib-Apache-2.0.txt`.
-/

public section

open CategoryTheory Limits SimplicialCategory SSet Opposite
open scoped Simplicial

universe u

namespace LeanFormalizations.InfinityCosmos.RelativeTerminal

open Quasicategories HomotopyTwoCategory TerminalSlice

variable {E B : QCat.{u}} (p : E ⟶ B) (hp : quasicategoryInfinityCosmos.isofibrations p)
  (preserves : ∀ x : point ⟶ E, IsTerminalElement pt (ofHom x) →
    IsTerminalElement pt (ofHom (x ≫ p)))

private theorem pick_map (x : E.obj _⦋0⦌) :
    pick E x ≫ p = pick B (p.hom.app _ x) := by
  apply ObjectProperty.hom_ext
  apply SSet.yonedaEquiv.injective
  change SSet.yonedaEquiv ((SSet.const x : Δ[0] ⟶ E.obj) ≫ p.hom) =
    SSet.yonedaEquiv (SSet.const (p.hom.app _ x))
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_const, SSet.yonedaEquiv_const]

private theorem final_map (x : point ⟶ E) :
    IsTerminalElement pt (ofHom x) ↔ IsFinal E.obj (SSet.yonedaEquiv x.hom) := by
  have h : pick E (SSet.yonedaEquiv x.hom) = x := by
    apply ObjectProperty.hom_ext
    change (SSet.const (SSet.yonedaEquiv x.hom) : Δ[0] ⟶ E.obj) = x.hom
    rw [← SSet.yonedaEquiv_symm_zero, Equiv.symm_apply_apply]
  rw [← terminal_iff_final, h]

include hp preserves in
/-- Lift the exact bottom simplex while keeping the entire upper boundary. -/
theorem lift {n : ℕ} (u : (∂Δ[n + 1] : SSet) ⟶ E.obj) (v : Δ[n + 1] ⟶ B.obj)
    (e : u ≫ p.hom = (boundary (n + 1)).ι ≫ v)
    (h : IsTerminalElement pt (ofHom (pick E (u.app _ (boundaryLastVertex n))))) :
    ∃ l : Δ[n + 1] ⟶ E.obj, (boundary (n + 1)).ι ≫ l = u ∧ l ≫ p.hom = v := by
  refine relative_terminal_lift p.hom hp ?_ u v e ((terminal_iff_final E _).mp h)
  intro x hx
  apply (terminal_iff_final B _).mp
  rw [← pick_map]
  exact preserves _ ((terminal_iff_final E x).mpr hx)

include hp preserves in
/-- Compatible terminal elements glue to a terminal element of the pullback.
Only the isofibration leg is required to preserve terminal elements. -/
theorem glue {X P : QCat.{u}} {q : X ⟶ B} {i : P ⟶ E} {j : P ⟶ X}
    (s : IsPullback i j p q) (t : point ⟶ E) (x : point ⟶ X)
    (ht : IsTerminalElement pt (ofHom t)) (hx : IsTerminalElement pt (ofHom x))
    (c : t ≫ p = x ≫ q) : IsTerminalElement pt (ofHom (s.lift t x c)) := by
  let F : QCat.{u} ⥤ SSet.{u} := ObjectProperty.ι Quasicategory
  let : CreatesLimit (cospan p q) F := QCat.createsPullbackOfIsofibration p q hp
  let : HasLimit (cospan p q ⋙ F) := hasLimit_of_iso (cospanCompIso F _ _).symm
  have sq : IsPullback i.hom j.hom p.hom q.hom := F.map_isPullback s
  apply (final_map _).mpr
  intro n u hu
  have hj : (u ≫ j.hom).app _ (boundaryLastVertex n) = SSet.yonedaEquiv x.hom := by
    rw [NatTrans.comp_app, comp_apply, hu, ← SSet.yonedaEquiv_comp]
    exact congrArg (fun f : point ⟶ X ↦ SSet.yonedaEquiv f.hom) (s.lift_snd t x c)
  have hi : (u ≫ i.hom).app _ (boundaryLastVertex n) = SSet.yonedaEquiv t.hom := by
    rw [NatTrans.comp_app, comp_apply, hu, ← SSet.yonedaEquiv_comp]
    exact congrArg (fun f : point ⟶ E ↦ SSet.yonedaEquiv f.hom) (s.lift_fst t x c)
  obtain ⟨v, hv⟩ := (final_map x).mp hx n _ hj
  have h : (u ≫ i.hom) ≫ p.hom = (boundary (n + 1)).ι ≫ v ≫ q.hom := by
    rw [← Category.assoc (boundary (n + 1)).ι, hv, Category.assoc, Category.assoc, sq.w]
  obtain ⟨l, hl, hl'⟩ := lift p hp preserves _ _ h
    ((terminal_iff_final E _).mpr (hi.symm ▸ (final_map t).mp ht))
  refine ⟨sq.lift l v hl', ?_⟩
  apply sq.hom_ext
  · rw [Category.assoc, IsPullback.lift_fst, hl]
  · rw [Category.assoc, IsPullback.lift_snd, hv]

include hp preserves in
/-- The point over its image is terminal in any chosen strict fiber. -/
theorem fiber {P : QCat.{u}} {i : P ⟶ E} {j : P ⟶ point} (t : point ⟶ E)
    (ht : IsTerminalElement pt (ofHom t)) (s : IsPullback i j p (t ≫ p)) :
    ∃ y : point ⟶ P, y ≫ i = t ∧ y ≫ j = 𝟙 point ∧ IsTerminalElement pt (ofHom y) := by
  have h : IsTerminalElement pt (ofHom (𝟙 point.{u})) := by
    unfold IsTerminalElement
    rw [show pt.from point.{u} = 𝟙 point from pt.hom_ext _ _]
    exact ⟨Bicategory.Adjunction.id _⟩
  have c := (Category.id_comp (t ≫ p)).symm
  exact ⟨s.lift t (𝟙 point) c, s.lift_fst _ _ _, s.lift_snd _ _ _,
    glue p hp preserves s t (𝟙 point) ht h c⟩

end LeanFormalizations.InfinityCosmos.RelativeTerminal
