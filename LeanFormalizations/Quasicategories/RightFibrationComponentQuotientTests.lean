module

import LeanFormalizations.Quasicategories.RightFibrationComponentLocalization
import LeanFormalizations.Quasicategories.RightFibrationComponentQuotient
import LeanFormalizations.Quasicategories.Isofibrations
import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence

open CategoryTheory Limits MonoidalCategory MorphismProperty Opposite SSet
open CartesianMonoidalCategory (fst snd lift)
open scoped Simplicial

namespace LeanFormalizations.Quasicategories.RightFibrationComponentQuotientTests

open SimplicialComponents SectionEnrichedSlice RightFibrationCategory
noncomputable section

private abbrev I := (Δ[1] : SSet.{0})
private abbrev D := (Δ[0] : SSet.{0})
private abbrev J := coherentIso.{0}
private abbrev p : J ⟶ ⊤_ SSet.{0} := terminal.from _
private abbrev q : I ⟶ ⊤_ SSet.{0} := terminal.from _
private abbrev E := pullback p q
private abbrev A : RightFibrationCategory I := ⟨Over.mk (𝟙 I), rightFibrations.id_mem _⟩
private abbrev B : RightFibrationCategory I :=
  ⟨Over.mk (pullback.snd p q), rightFibrations.pullback_snd _ _ (by
    rintro _ _ _ @⟨n, i, _⟩
    exact coherentIso.rlp_terminal_from _ (monomorphisms.infer_property (horn (n+1) i).ι))⟩
private def sec (z : J _⦋0⦌) : A ⟶ B :=
  ⟨Over.homMk (pullback.lift (const z) (𝟙 I) (terminal.hom_ext _ _)) (pullback.lift_snd ..)⟩
private abbrev a := sec coherentIso.x₀
private abbrev b := sec coherentIso.x₁
private abbrev joinEnds : I ⟶ J := yonedaEquiv.symm coherentIso.hom.edge

-- Walk from the first section to the second, while keeping the entire base edge fixed.
private def walk : I ⊗ I ⟶ E := pullback.lift (snd I I ≫ joinEnds) (fst I I) (terminal.hom_ext _ _)

private theorem walk₀ : ι₀ ≫ walk = a.hom.left := by
  apply pullback.hom_ext
  · simp only [walk, Category.assoc, pullback.lift_fst, ι₀_snd_assoc, const_comp]
    change const _ = pullback.lift _ _ _ ≫ pullback.fst p q
    rw [pullback.lift_fst]
    congr 1
  · simp [walk, sec]

private theorem walk₁ : ι₁ ≫ walk = b.hom.left := by
  apply pullback.hom_ext
  · simp only [walk, Category.assoc, pullback.lift_fst, ι₁_snd_assoc, const_comp]
    change const _ = pullback.lift _ _ _ ≫ pullback.fst p q
    rw [pullback.lift_fst]
    congr 1
  · simp [walk, sec]

private theorem walk_over : HomotopicOver a.hom b.hom :=
  ⟨{ h := walk, h₀ := walk₀, h₁ := walk₁,
     rel := by ext n x; exact x.1.property.elim }, by simp [walk]⟩

example : a ≠ b ∧ (projection (RightFibrationCategory I)).map a = (projection _).map b := by
  refine ⟨fun h ↦ ?_, (projection_map_eq_iff a b).2 walk_over⟩
  have e := congrArg (fun f : A ⟶ B ↦ f.hom.left ≫ pullback.fst p q) h
  change pullback.lift _ _ _ ≫ pullback.fst p q = pullback.lift _ _ _ ≫ pullback.fst p q at e
  rw [pullback.lift_fst, pullback.lift_fst] at e
  exact Bool.false_ne_true (congrArg (fun m : I ⟶ J ↦ WalkingIso.equivBool
    ((m.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)).obj 0)) e)

-- These distinct sections also agree after any functor inverting strict fiber
-- equivalences, including Mathlib's formal localization.
example {C : Type*} [Category* C] (F : RightFibrationCategory I ⥤ C)
    (hF : (pointwiseEquivalences I).IsInvertedBy F) : F.map a = F.map b :=
  map_eq_of_homotopicOver F hF walk_over

example : (pointwiseEquivalences I).Q.map a = (pointwiseEquivalences I).Q.map b :=
  map_eq_of_homotopicOver _ (pointwiseEquivalences I).Q_inverts walk_over

-- Recover the formal localization functor by descent through the actual projection.
example : ∃ G : ComponentCategory (RightFibrationCategory I) ⥤
    (pointwiseEquivalences I).Localization,
    Nonempty (projection _ ⋙ G ≅ (pointwiseEquivalences I).Q) := by
  let W := pointwiseEquivalences I
  let P := projection (RightFibrationCategory I)
  let : P.IsLocalization W := projection_isLocalization I
  exact ⟨Localization.lift W.Q W.Q_inverts P, ⟨Localization.fac W.Q W.Q_inverts P⟩⟩

example : (componentFunctor (RightFibrationCategory.pullbackFunctor (stdSimplex.δ (1 : Fin 2)))).map
    ((projection _).map a) =
    (projection _).map ((pullbackOrdinary (stdSimplex.δ (1 : Fin 2))).map b) := by
  rw [(projection_map_eq_iff a b).2 walk_over, pullbackComponents_map_projection]

-- The collapse of the walking isomorphism gives an invertible component without a
-- strict inverse. Its two homotopies automatically lie over the terminal base here.
private abbrev J₀ : RightFibrationCategory (⊤_ SSet.{0}) := ⟨Over.mk p, by
  rintro _ _ _ @⟨n, i, _⟩
  exact coherentIso.rlp_terminal_from _ (monomorphisms.infer_property (horn (n+1) i).ι)⟩
private abbrev D₀ : RightFibrationCategory (⊤_ SSet.{0}) := ⟨Over.mk (𝟙 _), rightFibrations.id_mem _⟩
private abbrev forget : J₀ ⟶ D₀ := ⟨Over.homMk p (Category.comp_id _)⟩

example : ¬ IsIso p ∧ IsIso ((projection _).map forget) := by
  constructor
  · intro _
    have e : (const coherentIso.x₀ : D ⟶ J) = const coherentIso.x₁ :=
      (cancel_mono p).mp (terminal.hom_ext _ _)
    exact Bool.false_ne_true (congrArg (fun m : D ⟶ J ↦ WalkingIso.equivBool
      ((m.app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0)).obj 0)) e)
  · obtain ⟨r, ⟨hr⟩, ⟨hs⟩⟩ :=
      hasSimplicialHomotopyInverse_of_rlp_monomorphisms p coherentIso.rlp_terminal_from
    let g : D₀ ⟶ J₀ := ⟨Over.homMk r (terminal.hom_ext _ _)⟩
    exact (isIso_projection_map_iff forget).2
      ⟨g, ⟨hr, terminal.hom_ext _ _⟩, ⟨hs, terminal.hom_ext _ _⟩⟩

-- Over a point a non-Kan coefficient can have equal components without the specified
-- directed cylinder: Δ¹ has no edge from vertex 1 to vertex 0.
private abbrev pt (X : SSet.{0}) : Over (⊤_ SSet.{0}) := Over.mk (terminal.from X)
private abbrev zero : pt D ⟶ pt I := Over.homMk (stdSimplex.δ (1 : Fin 2)) (terminal.hom_ext _ _)
private abbrev one : pt D ⟶ pt I := Over.homMk (stdSimplex.δ (0 : Fin 2)) (terminal.hom_ext _ _)

private theorem forward : HomotopicOver zero one :=
  ⟨{ h := snd D I, h₀ := (ι₀_snd D).trans stdSimplex.δ_one_eq_const.symm,
     h₁ := (ι₁_snd D).trans stdSimplex.δ_zero_eq_const.symm,
     rel := by ext n x; exact x.1.property.elim }, terminal.hom_ext _ _⟩

example : π₀.mk (mapVertex one) = π₀.mk (mapVertex zero) ∧ ¬ HomotopicOver one zero := by
  refine ⟨(π₀.sound ((nonempty_edge_iff_homotopicOver zero one).2 forward).some).symm, ?_⟩
  rintro ⟨H, _⟩
  let v : I ⟶ D ⊗ I := lift (stdSimplex.isTerminalObj₀.from I) (𝟙 I)
  have v₀ : stdSimplex.δ (1 : Fin 2) ≫ v = ι₀ := by
    apply CartesianMonoidalCategory.hom_ext
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · simp [v, stdSimplex.δ_one_eq_const]
  have v₁ : stdSimplex.δ (0 : Fin 2) ≫ v = ι₁ := by
    apply CartesianMonoidalCategory.hom_ext
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
    · simp [v, stdSimplex.δ_zero_eq_const]
  let m := v ≫ H.h
  have h₀ : stdSimplex.δ (1 : Fin 2) ≫ m = one.left := by rw [← H.h₀, ← v₀, Category.assoc]
  have h₁ : stdSimplex.δ (0 : Fin 2) ≫ m = zero.left := by rw [← H.h₁, ← v₁, Category.assoc]
  let k := stdSimplex.preimage m
  have face (i : Fin 2) : stdSimplex.map (SimplexCategory.δ i ≫ k) = stdSimplex.δ i ≫ m := by
    rw [Functor.map_comp, stdSimplex.map_preimage]
    rfl
  have front := stdSimplex.{0}.map_injective ((face 1).trans h₀)
  have back := stdSimplex.{0}.map_injective ((face 0).trans h₁)
  have h := k.toOrderHom.monotone (show (0 : Fin 2) ≤ 1 by decide)
  have x : k.toOrderHom 0 = 1 := congrArg (fun j : ⦋0⦌ ⟶ ⦋1⦌ ↦ j.toOrderHom 0) front
  have y : k.toOrderHom 1 = 0 := congrArg (fun j : ⦋0⦌ ⟶ ⦋1⦌ ↦ j.toOrderHom 0) back
  rw [x, y] at h
  exact (by decide : ¬ (1 : Fin 2) ≤ 0) h

end
end LeanFormalizations.Quasicategories.RightFibrationComponentQuotientTests
