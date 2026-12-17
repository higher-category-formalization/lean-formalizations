module

public import LeanFormalizations.Quasicategories.KanReplacement
public import LeanFormalizations.Quasicategories.OneSidedFibrationKanFibers
import LeanFormalizations.Quasicategories.LeftFibrationSmooth
import LeanFormalizations.Quasicategories.OneSidedFactorizations
import LeanFormalizations.Quasicategories.TrivialVertexFiberCriterion
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting

/-!
# Fiberwise equivalences of one-sided fibrations

A map of left fibrations, or of right fibrations, over an arbitrary simplicial
set can be tested in the Kan homotopy category on its vertex fibers. Such a
comparison is inverted after every simplicial base change. A monomorphism
satisfying the tests is anodyne for the corresponding horn family.

These are the fiberwise and pullback steps used in the proof of
[Hebestreit–Heuts–Ruit, Proposition 5.5](https://arxiv.org/pdf/2111.00069#page=26).
-/

public section

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.Quasicategories

open SSet

private theorem kanIso_pullback_comparison {S T U : SSet.{u}} {t : T ⟶ S} {r : U ⟶ S}
    (j : Over.mk t ⟶ Over.mk r) {X Y : Over S} (i : X ⟶ Y)
    (hx : IsIso (toKanHomotopyCategory.map ((Over.pullback X.hom).map j).left))
    (hy : IsIso (toKanHomotopyCategory.map ((Over.pullback Y.hom).map j).left))
    (hi : IsIso (toKanHomotopyCategory.map ((Over.pullback r).map i).left)) :
    IsIso (toKanHomotopyCategory.map ((Over.pullback t).map i).left) := by
  let a := (pullbackSymmetry X.hom t).hom ≫ ((Over.pullback X.hom).map j).left ≫
    (pullbackSymmetry r X.hom).hom
  let b := (pullbackSymmetry Y.hom t).hom ≫ ((Over.pullback Y.hom).map j).left ≫
    (pullbackSymmetry r Y.hom).hom
  have h : ((Over.pullback t).map i).left ≫ b = a ≫ ((Over.pullback r).map i).left := by
    apply pullback.hom_ext <;> simp [a, b, Over.pullback_map_left]
  let : IsIso (toKanHomotopyCategory.map a) := by
    dsimp [a]
    simp only [Functor.map_comp]
    infer_instance
  let : IsIso (toKanHomotopyCategory.map b) := by
    dsimp [b]
    simp only [Functor.map_comp]
    infer_instance
  have : IsIso (toKanHomotopyCategory.map ((Over.pullback t).map i).left ≫
      toKanHomotopyCategory.map b) := by
    rw [← Functor.map_comp, h, Functor.map_comp]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (toKanHomotopyCategory.map b)

/-- A left-anodyne map between left fibrations remains invertible after
Kan replacement under arbitrary simplicial base change. -/
theorem kanIso_pullback_of_leftAnodyne_of_leftFibrations {S T : SSet.{u}}
    {X Y : Over S} (i : X ⟶ Y) (hx : leftFibrations X.hom) (hy : leftFibrations Y.hom)
    (hi : leftAnodyneExtensions i.left) (t : T ⟶ S) :
    IsIso (toKanHomotopyCategory.map ((Over.pullback t).map i).left) := by
  let F := factorizationData rightAnodyneExtensions rightFibrations t
  let j : Over.mk t ⟶ Over.mk F.p := Over.homMk F.i F.fac
  exact kanIso_pullback_comparison j i
    (isIso_toKanHomotopyCategory_map_of_anodyneExtensions
      (rightAnodyneExtensions_le_anodyneExtensions _ ((smoothMaps_of_leftFibrations hx) j F.hi)))
    (isIso_toKanHomotopyCategory_map_of_anodyneExtensions
      (rightAnodyneExtensions_le_anodyneExtensions _ ((smoothMaps_of_leftFibrations hy) j F.hi)))
    (isIso_toKanHomotopyCategory_map_of_anodyneExtensions
      (leftAnodyneExtensions_le_anodyneExtensions _ (leftAnodyne_pullback_of_rightFibrations F.hp i hi)))

/-- A right-anodyne map between right fibrations remains invertible after
Kan replacement under arbitrary simplicial base change. -/
theorem kanIso_pullback_of_rightAnodyne_of_rightFibrations {S T : SSet.{u}}
    {X Y : Over S} (i : X ⟶ Y) (hx : rightFibrations X.hom) (hy : rightFibrations Y.hom)
    (hi : rightAnodyneExtensions i.left) (t : T ⟶ S) :
    IsIso (toKanHomotopyCategory.map ((Over.pullback t).map i).left) := by
  let F := factorizationData leftAnodyneExtensions leftFibrations t
  let j : Over.mk t ⟶ Over.mk F.p := Over.homMk F.i F.fac
  exact kanIso_pullback_comparison j i
    (isIso_toKanHomotopyCategory_map_of_anodyneExtensions
      (leftAnodyneExtensions_le_anodyneExtensions _ (leftAnodyne_pullback_of_rightFibrations hx j F.hi)))
    (isIso_toKanHomotopyCategory_map_of_anodyneExtensions
      (leftAnodyneExtensions_le_anodyneExtensions _ (leftAnodyne_pullback_of_rightFibrations hy j F.hi)))
    (isIso_toKanHomotopyCategory_map_of_anodyneExtensions
      (rightAnodyneExtensions_le_anodyneExtensions _ ((smoothMaps_of_leftFibrations F.hp) i hi)))

private theorem pullback_comparison_isPullback {S T : SSet.{u}} (t : T ⟶ S)
    {X Y : Over S} (i : X ⟶ Y) :
    IsPullback ((Over.pullback t).map i).left (pullback.fst X.hom t)
      (pullback.fst Y.hom t) i.left := by
  have h : IsPullback (((Over.pullback t).map i).left ≫ pullback.snd Y.hom t)
      (pullback.fst X.hom t) t (i.left ≫ Y.hom) := by
    simpa [Over.pullback_map_left] using (IsPullback.of_hasPullback X.hom t).flip
  exact h.of_right (by simp [Over.pullback_map_left]) (IsPullback.of_hasPullback Y.hom t).flip

private theorem rlp_monomorphisms_vertexFiber_of_pullback {S : SSet.{u}} {X Y : Over S}
    (i : X ⟶ Y) (y : (Δ[0] : SSet.{u}) ⟶ Y.left)
    (hi : (monomorphisms SSet.{u}).rlp ((Over.pullback (y ≫ Y.hom)).map i).left) :
    (monomorphisms SSet.{u}).rlp (terminal.from (pullback i.left y)) := by
  let v := y ≫ Y.hom
  let m := ((Over.pullback v).map i).left
  let yv := pullback.lift y (𝟙 _) (by simp [v] : y ≫ Y.hom = 𝟙 _ ≫ v)
  have sq : IsPullback (pullback.fst m yv ≫ pullback.fst X.hom v)
      (pullback.snd m yv) i.left y := by
    simpa [yv] using (IsPullback.of_hasPullback m yv).paste_horiz
      (pullback_comparison_isPullback v i).flip
  let e := sq.isoPullback
  let point := stdSimplex.isTerminalObj₀.{u}.uniqueUpToIso terminalIsTerminal
  have h : terminal.from (pullback i.left y) = e.inv ≫ pullback.snd m yv ≫ point.hom :=
    terminalIsTerminal.hom_ext _ _
  rw [h]
  let M := (monomorphisms SSet.{u}).rlp
  exact M.comp_mem _ _ (M.of_isIso _)
    (M.comp_mem _ _ (M.of_isPullback (IsPullback.of_hasPullback m yv) hi) (M.of_isIso _))

private theorem rlp_monomorphisms_of_kanIso {X Y : SSet.{u}} [X.KanComplex] [Y.KanComplex]
    (p : X ⟶ Y) [Fibration p] (h : IsIso (toKanHomotopyCategory.map p)) :
    (monomorphisms SSet.{u}).rlp p := by
  obtain ⟨u, ⟨H⟩, ⟨K⟩⟩ := (isIso_toKanHomotopyCategory_map_iff_of_kan p).1 h
  exact rlp_monomorphisms_of_fibration_of_homotopyInverse p u H K

private theorem kanIso_pullback_cancel_left {S T : SSet.{u}} (t : T ⟶ S)
    {X M Y : Over S} (a : X ⟶ M) (p : M ⟶ Y)
    (ha : IsIso (toKanHomotopyCategory.map ((Over.pullback t).map a).left))
    (h : IsIso (toKanHomotopyCategory.map ((Over.pullback t).map (a ≫ p)).left)) :
    IsIso (toKanHomotopyCategory.map ((Over.pullback t).map p).left) := by
  let F := Over.pullback t ⋙ Over.forget T ⋙ toKanHomotopyCategory
  let : IsIso (F.map a) := ha
  have : IsIso (F.map a ≫ F.map p) := by
    rw [← F.map_comp]
    exact h
  exact IsIso.of_isIso_comp_left (F.map a) (F.map p)

private theorem rlp_monomorphisms_of_leftFibration_comparison {S : SSet.{u}}
    {X Y : Over S} (p : X ⟶ Y) (hp : leftFibrations p.left) (hy : leftFibrations Y.hom)
    (h : ∀ v : (Δ[0] : SSet.{u}) ⟶ S,
      IsIso (toKanHomotopyCategory.map ((Over.pullback v).map p).left)) :
    (monomorphisms SSet.{u}).rlp p.left := by
  apply rlp_monomorphisms_of_leftFibrations_of_trivial_vertexFibers _ hp
  intro y
  let v := y ≫ Y.hom
  have hx : leftFibrations X.hom := by
    rw [← Over.w p]
    exact leftFibrations.comp_mem _ _ hp hy
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  let : ((Over.pullback v).obj X).left.KanComplex := kanComplex_pullback_of_leftFibrations X.hom hx v
  let : ((Over.pullback v).obj Y).left.KanComplex := kanComplex_pullback_of_leftFibrations Y.hom hy v
  have hf := leftFibrations.of_isPullback (pullback_comparison_isPullback v p).flip hp
  let : Fibration ((Over.pullback v).map p).left :=
    fibration_of_leftFibrations_of_kanComplex _ hf
  have hm := rlp_monomorphisms_of_kanIso ((Over.pullback v).map p).left (h v)
  exact rlp_monomorphisms_vertexFiber_of_pullback p y hm

private theorem rlp_monomorphisms_of_rightFibration_comparison {S : SSet.{u}}
    {X Y : Over S} (p : X ⟶ Y) (hp : rightFibrations p.left) (hy : rightFibrations Y.hom)
    (h : ∀ v : (Δ[0] : SSet.{u}) ⟶ S,
      IsIso (toKanHomotopyCategory.map ((Over.pullback v).map p).left)) :
    (monomorphisms SSet.{u}).rlp p.left := by
  apply rlp_monomorphisms_of_rightFibrations_of_trivial_vertexFibers _ hp
  intro y
  let v := y ≫ Y.hom
  have hx : rightFibrations X.hom := by
    rw [← Over.w p]
    exact rightFibrations.comp_mem _ _ hp hy
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  let : ((Over.pullback v).obj X).left.KanComplex := kanComplex_pullback_of_rightFibrations X.hom hx v
  let : ((Over.pullback v).obj Y).left.KanComplex := kanComplex_pullback_of_rightFibrations Y.hom hy v
  have hf := rightFibrations.of_isPullback (pullback_comparison_isPullback v p).flip hp
  let : Fibration ((Over.pullback v).map p).left :=
    fibration_of_rightFibrations_of_kanComplex _ hf
  have hm := rlp_monomorphisms_of_kanIso ((Over.pullback v).map p).left (h v)
  exact rlp_monomorphisms_vertexFiber_of_pullback p y hm

private theorem factors_leftFibration_comparison {S : SSet.{u}} {X Y : Over S}
    (i : X ⟶ Y) (hx : leftFibrations X.hom) (hy : leftFibrations Y.hom)
    (h : ∀ v : (Δ[0] : SSet.{u}) ⟶ S,
      IsIso (toKanHomotopyCategory.map ((Over.pullback v).map i).left)) :
    ∃ (M : Over S) (a : X ⟶ M) (p : M ⟶ Y), a ≫ p = i ∧
      leftFibrations M.hom ∧ leftAnodyneExtensions a.left ∧
      (monomorphisms SSet.{u}).rlp p.left := by
  let F := factorizationData leftAnodyneExtensions leftFibrations i.left
  let M := Over.mk (F.p ≫ Y.hom)
  let a : X ⟶ M := Over.homMk F.i (by
    change F.i ≫ F.p ≫ Y.hom = X.hom
    rw [← Category.assoc, F.fac]
    exact Over.w i)
  let p : M ⟶ Y := Over.homMk F.p rfl
  have fac : a ≫ p = i := Over.OverMorphism.ext F.fac
  have hM : leftFibrations M.hom := leftFibrations.comp_mem _ _ F.hp hy
  refine ⟨M, a, p, fac, hM, F.hi, rlp_monomorphisms_of_leftFibration_comparison p F.hp hy ?_⟩
  intro v
  exact kanIso_pullback_cancel_left v a p
    (kanIso_pullback_of_leftAnodyne_of_leftFibrations a hx hM F.hi v) (fac ▸ h v)

private theorem factors_rightFibration_comparison {S : SSet.{u}} {X Y : Over S}
    (i : X ⟶ Y) (hx : rightFibrations X.hom) (hy : rightFibrations Y.hom)
    (h : ∀ v : (Δ[0] : SSet.{u}) ⟶ S,
      IsIso (toKanHomotopyCategory.map ((Over.pullback v).map i).left)) :
    ∃ (M : Over S) (a : X ⟶ M) (p : M ⟶ Y), a ≫ p = i ∧
      rightFibrations M.hom ∧ rightAnodyneExtensions a.left ∧
      (monomorphisms SSet.{u}).rlp p.left := by
  let F := factorizationData rightAnodyneExtensions rightFibrations i.left
  let M := Over.mk (F.p ≫ Y.hom)
  let a : X ⟶ M := Over.homMk F.i (by
    change F.i ≫ F.p ≫ Y.hom = X.hom
    rw [← Category.assoc, F.fac]
    exact Over.w i)
  let p : M ⟶ Y := Over.homMk F.p rfl
  have fac : a ≫ p = i := Over.OverMorphism.ext F.fac
  have hM : rightFibrations M.hom := rightFibrations.comp_mem _ _ F.hp hy
  refine ⟨M, a, p, fac, hM, F.hi, rlp_monomorphisms_of_rightFibration_comparison p F.hp hy ?_⟩
  intro v
  exact kanIso_pullback_cancel_left v a p
    (kanIso_pullback_of_rightAnodyne_of_rightFibrations a hx hM F.hi v) (fac ▸ h v)

private theorem kanIso_pullback_of_rlp_monomorphisms {S T : SSet.{u}}
    {X Y : Over S} (p : X ⟶ Y) (hp : (monomorphisms SSet.{u}).rlp p.left) (t : T ⟶ S) :
    IsIso (toKanHomotopyCategory.map ((Over.pullback t).map p).left) := by
  let g := ((Over.pullback t).map p).left
  have h := (monomorphisms SSet.{u}).rlp.of_isPullback
    (pullback_comparison_isPullback t p).flip hp
  obtain ⟨s, ⟨K⟩, ⟨L⟩⟩ := hasSimplicialHomotopyInverse_of_rlp_monomorphisms g h
  let inv := toKanHomotopyCategory.map s
  have he : anodyneExtensions.IsInvertedBy toKanHomotopyCategory :=
    fun _ _ _ h ↦ isIso_toKanHomotopyCategory_map_of_anodyneExtensions h
  change IsIso (toKanHomotopyCategory.map g)
  refine ⟨⟨inv, ?_, ?_⟩⟩
  · change toKanHomotopyCategory.map g ≫ toKanHomotopyCategory.map s = _
    rw [← Functor.map_comp, map_eq_of_homotopy_of_inverts_anodyneExtensions _ he K]
    exact toKanHomotopyCategory.map_id _
  · change toKanHomotopyCategory.map s ≫ toKanHomotopyCategory.map g = _
    rw [← Functor.map_comp, map_eq_of_homotopy_of_inverts_anodyneExtensions _ he L]
    exact toKanHomotopyCategory.map_id _

/-- Vertex-fiber equivalences of left fibrations are inverted after any
simplicial base change and Kan replacement. -/
theorem kanIso_pullback_of_leftFibrations_of_vertexFibers {S T : SSet.{u}}
    {X Y : Over S} (i : X ⟶ Y) (hx : leftFibrations X.hom) (hy : leftFibrations Y.hom)
    (h : ∀ v : (Δ[0] : SSet.{u}) ⟶ S,
      IsIso (toKanHomotopyCategory.map ((Over.pullback v).map i).left)) (t : T ⟶ S) :
    IsIso (toKanHomotopyCategory.map ((Over.pullback t).map i).left) := by
  obtain ⟨M, a, p, fac, hM, ha, hp⟩ := factors_leftFibration_comparison i hx hy h
  let F := Over.pullback t ⋙ Over.forget T ⋙ toKanHomotopyCategory
  let : IsIso (F.map a) := kanIso_pullback_of_leftAnodyne_of_leftFibrations a hx hM ha t
  let : IsIso (F.map p) := kanIso_pullback_of_rlp_monomorphisms p hp t
  change IsIso (F.map i)
  rw [← fac, F.map_comp]
  infer_instance

/-- Vertex-fiber equivalences of right fibrations are inverted after any
simplicial base change and Kan replacement. -/
theorem kanIso_pullback_of_rightFibrations_of_vertexFibers {S T : SSet.{u}}
    {X Y : Over S} (i : X ⟶ Y) (hx : rightFibrations X.hom) (hy : rightFibrations Y.hom)
    (h : ∀ v : (Δ[0] : SSet.{u}) ⟶ S,
      IsIso (toKanHomotopyCategory.map ((Over.pullback v).map i).left)) (t : T ⟶ S) :
    IsIso (toKanHomotopyCategory.map ((Over.pullback t).map i).left) := by
  obtain ⟨M, a, p, fac, hM, ha, hp⟩ := factors_rightFibration_comparison i hx hy h
  let F := Over.pullback t ⋙ Over.forget T ⋙ toKanHomotopyCategory
  let : IsIso (F.map a) := kanIso_pullback_of_rightAnodyne_of_rightFibrations a hx hM ha t
  let : IsIso (F.map p) := kanIso_pullback_of_rlp_monomorphisms p hp t
  change IsIso (F.map i)
  rw [← fac, F.map_comp]
  infer_instance

/-- A monomorphic comparison of left fibrations with Kan-equivalent vertex
fibers is left anodyne. -/
theorem leftAnodyne_of_mono_of_leftFibrations_of_vertexFibers {S : SSet.{u}}
    {X Y : Over S} (i : X ⟶ Y) [Mono i.left]
    (hx : leftFibrations X.hom) (hy : leftFibrations Y.hom)
    (h : ∀ v : (Δ[0] : SSet.{u}) ⟶ S,
      IsIso (toKanHomotopyCategory.map ((Over.pullback v).map i).left)) :
    leftAnodyneExtensions i.left := by
  obtain ⟨_, a, p, fac, _, ha, hp⟩ := factors_leftFibration_comparison i hx hy h
  have := hp i.left (monomorphisms.infer_property _)
  exact leftFibrations.llp.of_retract
    (RetractArrow.ofLeftLiftingProperty (congrArg (fun k : X ⟶ Y ↦ k.left) fac)) ha

/-- A monomorphic comparison of right fibrations with Kan-equivalent vertex
fibers is right anodyne. -/
theorem rightAnodyne_of_mono_of_rightFibrations_of_vertexFibers {S : SSet.{u}}
    {X Y : Over S} (i : X ⟶ Y) [Mono i.left]
    (hx : rightFibrations X.hom) (hy : rightFibrations Y.hom)
    (h : ∀ v : (Δ[0] : SSet.{u}) ⟶ S,
      IsIso (toKanHomotopyCategory.map ((Over.pullback v).map i).left)) :
    rightAnodyneExtensions i.left := by
  obtain ⟨_, a, p, fac, _, ha, hp⟩ := factors_rightFibration_comparison i hx hy h
  have := hp i.left (monomorphisms.infer_property _)
  exact rightFibrations.llp.of_retract
    (RetractArrow.ofLeftLiftingProperty (congrArg (fun k : X ⟶ Y ↦ k.left) fac)) ha

end LeanFormalizations.Quasicategories
