import LeanFormalizations.Quasicategories.JoyalMarkedJoinLifting
import LeanFormalizations.Quasicategories.SimplicialJoinSubcomplexPushout
import LeanFormalizations.Quasicategories.SimplicialJoinUnit

/-!
# Regression tests for Joyal lifting with a prescribed invertible edge
-/

open CategoryTheory Limits SSet
open scoped CategoryTheory.Prod Simplicial

universe u

namespace LeanFormalizations.Quasicategories

example {S T : SSet.{u}} (j : S ⟶ T) [Mono j]
    (P : (CategoryTheory.Functor.curry.obj simplicialJoinBifunctor).PushoutObjObj
      (stdSimplex.δ (1 : Fin 2)) j) :
    let U := Subcomplex.range (simplicialJoinBifunctor.map (stdSimplex.δ (1 : Fin 2) ×ₘ 𝟙 T)) ⊔
      Subcomplex.range (simplicialJoinBifunctor.map (𝟙 (Δ[1] : SSet.{u}) ×ₘ j))
    ∃ e : P.pt ≅ (U : SSet.{u}), e.hom ≫ U.ι = P.ι := by
  intro U
  let : Mono P.ι :=
    mono_of_isPushout_join (stdSimplex.δ (1 : Fin 2)) j P.isPushout.flip P.inr_ι P.inl_ι
  let e := asIso (Subcomplex.toRange P.ι) ≪≫
    Subcomplex.eqToIso (simplicialJoin_pushoutObjObj_range (stdSimplex.δ (1 : Fin 2)) j P)
  refine ⟨e, ?_⟩
  rw [Iso.trans_hom, Category.assoc, Subcomplex.eqToIso_hom, Subcomplex.homOfLE_ι]
  exact Subcomplex.toRange_ι _

example {S T : SSet.{u}} (j : S ⟶ T)
    (P : (CategoryTheory.Functor.curry.obj simplicialJoinBifunctor).PushoutObjObj
      (stdSimplex.δ (1 : Fin 2)) j) :
    (simplicialJoinInl Δ[1] S ≫ P.inl) ≫ P.ι = simplicialJoinInl Δ[1] T := by
  rw [Category.assoc, P.inl_ι]
  change simplicialJoinInl Δ[1] S ≫ simplicialJoinBifunctor.map (𝟙 Δ[1] ×ₘ j) = _
  rw [simplicialJoinInl_naturality, Category.id_comp]

example {S T : SSet.{u}} (j : S ⟶ T)
    (P : (CategoryTheory.Functor.curry.obj simplicialJoinBifunctor).PushoutObjObj
      (stdSimplex.δ (1 : Fin 2)) j) :
    IsIso (simplicialJoinInl (Δ[1] : SSet.{u}) (⊥_ SSet.{u})) ∧
      simplicialJoinInl Δ[1] (⊥_ SSet.{u}) ≫
          simplicialJoinBifunctor.map (𝟙 Δ[1] ×ₘ initial.to S) ≫ P.inl =
        simplicialJoinInl Δ[1] S ≫ P.inl := by
  refine ⟨isIso_simplicialJoinInl_initial Δ[1], ?_⟩
  rw [← Category.assoc, simplicialJoinInl_naturality, Category.id_comp]

example :
    firstOuterHornInitialEdge.{u} 0 ≫ (horn 2 0).ι =
      stdSimplex.map (SimplexCategory.mkOfLe (0 : Fin 3) 1 (by decide)) :=
  firstOuterHornInitialEdge_ι 0

example {X Y : SSet.{u}} [X.Quasicategory] [Y.Quasicategory] (p : X ⟶ Y) [InnerFibration p]
    {a : (Λ[2, 0] : SSet.{u}) ⟶ X} {b : Δ[2] ⟶ Y}
    (sq : CommSq a (horn 2 0).ι p b)
    (h : IsIso (HomotopyCategory.homMk
      (Edge.mk' (SSet.yonedaEquiv (firstOuterHornInitialEdge 0 ≫ a))))) :
    ∃ l : (Δ[2] : SSet.{u}) ⟶ X, (horn 2 0).ι ≫ l = a ∧ l ≫ p = b := by
  obtain ⟨lift⟩ := (hasLift_firstOuterHorn_of_isIso_homMk p 0 sq h).exists_lift
  exact ⟨lift.l, lift.fac_left, lift.fac_right⟩

-- The source shape inclusion can be monic while its map to the base collapses both vertices.
example {X : SSet.{u}} [X.Quasicategory] (x : X _⦋0⦌) :
    let j := stdSimplex.δ.{u} (1 : Fin 3)
    let P := CategoryTheory.Functor.PushoutObjObj.ofHasPushout
      (CategoryTheory.Functor.curry.obj simplicialJoinBifunctor) (stdSimplex.δ (1 : Fin 2)) j
    let a := SSet.const (X := P.pt) x
    let b := terminal.from (simplicialJoin (Δ[1] : SSet.{u}) Δ[2])
    ¬ Mono (j ≫ terminal.from (Δ[2] : SSet.{u})) ∧
      ∃ l : simplicialJoin (Δ[1] : SSet.{u}) Δ[2] ⟶ X,
        P.ι ≫ l = a ∧ l ≫ terminal.from X = b := by
  intro j P a b
  constructor
  · intro hj
    let : Mono (j ≫ terminal.from (Δ[2] : SSet.{u})) := hj
    have hδ : stdSimplex.δ.{u} (0 : Fin 2) = stdSimplex.δ (1 : Fin 2) :=
      (cancel_mono (j ≫ terminal.from (Δ[2] : SSet.{u}))).1 (terminal.hom_ext _ _)
    have h01 : (1 : Fin 2) = 0 := by
      have hv := congrArg
        (fun f : (Δ[0] : SSet.{u}) ⟶ Δ[1] ↦ stdSimplex.obj₀Equiv (SSet.yonedaEquiv f)) hδ
      simpa only [stdSimplex.δ_zero_eq_const, stdSimplex.δ_one_eq_const,
        SSet.yonedaEquiv_const, Equiv.apply_symm_apply] using hv
    exact (by decide : (1 : Fin 2) ≠ 0) h01
  · let : (⊤_ SSet.{u}).Quasicategory :=
      (quasicategory_iff_of_isTerminal (𝟙 _) terminalIsTerminal).2 ⟨innerFibrations.of_isIso _⟩
    let sq : CommSq a P.ι (terminal.from X) b := ⟨terminal.hom_ext _ _⟩
    have h : IsIso (HomotopyCategory.homMk
        (Edge.mk' (SSet.yonedaEquiv (simplicialJoinInl Δ[1] Δ[1] ≫ P.inl ≫ a)))) := by
      have he : simplicialJoinInl Δ[1] Δ[1] ≫ P.inl ≫ a = SSet.const (X := Δ[1]) x := by
        change simplicialJoinInl Δ[1] Δ[1] ≫ P.inl ≫ SSet.const x = _
        simp only [SSet.comp_const]
      rw [he]
      apply (edge_mem_equivalenceCore_iff_isIso_homMk _).mp
      apply edge_mem_equivalenceCore_iff.mpr
      refine ⟨(Edge.InvStruct.invStructId x).ofEq ?_⟩
      rw [Edge.mk'_edge, ← SSet.comp_const (stdSimplex.σ (0 : Fin 1)),
        stdSimplex.yonedaEquiv_σ_comp, SSet.yonedaEquiv_const]
      rfl
    obtain ⟨lift⟩ := (hasLift_joinInitialEndpoint_of_isIso_homMk j (terminal.from X) P sq h).exists_lift
    exact ⟨lift.l, lift.fac_left, lift.fac_right⟩

end LeanFormalizations.Quasicategories
