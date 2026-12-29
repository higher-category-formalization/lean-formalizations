module

public import LeanFormalizations.Quasicategories.FilteredBoundaryCones
public import LeanFormalizations.Quasicategories.InitialObjects
public import LeanFormalizations.Quasicategories.LeftRightFibrations

public import LeanFormalizations.Quasicategories.HornBoundaryPushout
import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations

/-!
# Initial fibers of filtered right fibrations

The right fibration case of HTT Lemma 5.3.2.6 supplies the fiber
contractibility used to prove that right exact functors preserve initial
objects. A filtered total quasicategory extends a fiber boundary over the
last horn. Initiality fills its image together with the missing face in
the base. A right horn lift then gives the missing face in the actual fiber.
-/

public section

open CategoryTheory Limits MorphismProperty Opposite SSet
open scoped Simplicial

universe u v

namespace LeanFormalizations.Quasicategories

/-- The inclusion of the last outer horn into the next standard boundary. -/
def lastHornToBoundary (n : ℕ) :
    (Λ[n + 1, Fin.last (n + 1)] : SSet.{u}) ⟶ ∂Δ[n + 1] :=
  hornBoundaryInclusion (Fin.last (n + 1))

/-- The last horn and its missing face give the whole boundary by pushout
along the boundary of the missing face, including in dimension one. -/
theorem lastHornBoundary_isPushout (n : ℕ) :
    IsPushout (boundaryToLastHorn.{u} n) (boundary n).ι
      (lastHornToBoundary n) (boundary.ι (Fin.last (n + 1))) := by
  have e : boundaryToLastHorn.{u} n = missingFaceBoundary (Fin.last (n + 1)) := by
    apply (cancel_mono (horn (n + 1) (Fin.last (n + 1))).ι).mp
    rw [boundaryToLastHorn_comp_ι, missingFaceBoundary_comp]
  rw [e]
  exact hornBoundary_isPushout _

private theorem lastFace_firstVertex (n : ℕ) :
    (boundary.ι.{u} (Fin.last (n + 1))).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.symm 0) =
      boundaryFirstVertex n := by
  apply Subtype.ext
  apply stdSimplex.obj₀Equiv.injective
  change (Fin.last (n + 1)).succAbove (0 : Fin (n + 1)) = 0
  rw [Fin.succAbove_last]
  rfl

/-- The actual fiber over an initial vertex of a right fibration with
filtered total quasicategory has trivial terminal projection. -/
theorem rlp_monomorphisms_initialFiber_of_isKappaFiltered {E B : SSet.{u}} {κ : Cardinal.{v}}
    (p : E ⟶ B) (hp : rightFibrations p) (hE : IsKappaFiltered E κ)
    (b : B _⦋0⦌) (hb : IsInitial B b) :
    (monomorphisms SSet.{u}).rlp
      (terminal.from (pullback p (SSet.const b : (Δ[0] : SSet.{u}) ⟶ B))) := by
  let v : (Δ[0] : SSet.{u}) ⟶ B := SSet.const b
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {d _} _ ↦ ?_⟩
  let j := Fin.last (n + 1)
  let H := (horn.{u} (n + 1) j).ι
  let sq := lastHornBoundary_isPushout.{u} n
  obtain ⟨g, hg⟩ := hE.extend_boundaryToLastHorn n (d ≫ pullback.fst p v)
  have compat : boundaryToLastHorn n ≫ (g ≫ p) = (boundary n).ι ≫ SSet.const b := by
    rw [← Category.assoc, hg, Category.assoc, pullback.condition]
    simp [v, comp_const]
  let dB := sq.desc (g ≫ p) (SSet.const b) compat
  have hdB₀ : (boundary.ι j) ≫ dB = SSet.const b := sq.inr_desc _ _ _
  have hfirst : dB.app (op ⦋0⦌) (boundaryFirstVertex n) = b := by
    have h := ConcreteCategory.congr_hom (congr_app hdB₀ (op ⦋0⦌))
      (stdSimplex.obj₀Equiv.symm 0)
    rw [NatTrans.comp_app, comp_apply, lastFace_firstVertex] at h
    refine h.trans ?_
    change B.map ((SimplexCategory.const ⦋0⦌ ⦋0⦌ 0).op) b = b
    have hconst : SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 ⦋0⦌ := by
      ext i
      fin_cases i
      rfl
    simp [hconst]
  obtain ⟨liftB, hLiftB⟩ := (isInitial_iff_boundary.mp hb) n dB hfirst
  have hornSquare : CommSq g H p liftB := by
    constructor
    change g ≫ p = ((lastHornToBoundary n) ≫ (boundary (n + 1)).ι) ≫ liftB
    rw [Category.assoc, hLiftB, sq.inl_desc]
  have hpos : 0 < j := Nat.succ_pos n
  obtain ⟨liftE⟩ := ((hp H (rightHornInclusions.intro j hpos)).sq_hasLift hornSquare).exists_lift
  let f := stdSimplex.δ j ≫ liftE.l
  have hf : f ≫ p = SSet.const b := by
    dsimp only [f]
    rw [Category.assoc, liftE.fac_right, ← boundary.ι_ι, Category.assoc, hLiftB, hdB₀]
  let fill : (Δ[n] : SSet.{u}) ⟶ pullback p v :=
    pullback.lift f (stdSimplex.isTerminalObj₀.from _) (by
      change f ≫ p = _ ≫ SSet.const b
      rw [comp_const]
      exact hf)
  refine CommSq.HasLift.mk' ⟨fill, ?_, terminalIsTerminal.hom_ext _ _⟩
  apply pullback.hom_ext
  · rw [Category.assoc, pullback.lift_fst]
    change (boundary n).ι ≫ (stdSimplex.δ j ≫ liftE.l) = _
    rw [← Category.assoc, ← boundaryToLastHorn_comp_ι, Category.assoc, liftE.fac_left, hg]
  · exact stdSimplex.isTerminalObj₀.hom_ext _ _

end LeanFormalizations.Quasicategories
