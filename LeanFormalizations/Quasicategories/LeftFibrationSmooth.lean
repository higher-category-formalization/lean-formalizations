module

public import LeanFormalizations.Quasicategories.SmoothMapsRightHornCriterion
public import LeanFormalizations.Quasicategories.SmoothMapsOpposite
import LeanFormalizations.Quasicategories.CofinalRestriction
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
import Mathlib.CategoryTheory.Monoidal.Closed.Braided
import all LeanFormalizations.Quasicategories.RightHornTerminalPrism

/-!
# Left fibrations are smooth

HTT Proposition 4.1.2.15. The ordinal clamp moves a simplex into a
right horn through maps of pairs. Its lift along a left fibration gives
a compatible deformation of the actual pullback pair.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MorphismProperty
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

open SSet

public section

theorem leftAnodyneExtensions_initialCylinderEndpoint (X : SSet.{u}) :
    leftAnodyneExtensions (SSet.ι₀ (X := X)) := by
  let i := initial.to X
  let : Mono i := inferInstanceAs (Mono (initial.to X))
  let d := stdSimplex.δ.{u} (1 : Fin 2)
  have hp : leftAnodyneExtensions (X ◁ d) :=
    leftAnodyneExtensions_cartesianPushoutProduct leftAnodyneExtensions_initialEndpoint
      (.ofIsInitialLeft (curriedTensor _) i d initialIsInitial)
  let v := lift (𝟙 X) (stdSimplex.isTerminalObj₀.from X)
  have hv₁ : v ≫ fst X Δ[0] = 𝟙 X := lift_fst _ _
  have hv₂ : fst X Δ[0] ≫ v = 𝟙 _ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [Category.assoc, hv₁]
    · exact stdSimplex.isTerminalObj₀.hom_ext _ _
  let : IsIso v := ⟨⟨fst X Δ[0], hv₁, hv₂⟩⟩
  have hv : v ≫ (X ◁ d) = SSet.ι₀ := by
    apply CartesianMonoidalCategory.hom_ext
    · simp [v]
    · simp [v, d, stdSimplex.δ_one_eq_const, SSet.comp_const]
  rw [← hv]
  exact leftFibrations.llp.comp_mem _ _ (MorphismProperty.of_isIso _ v) hp

private theorem pullback_deformation {A B E T : SSet.{u}}
    {i : A ⟶ B} [Mono i] {p : E ⟶ B} {j : T ⟶ E} {a : T ⟶ A}
    (sq : IsPullback a j i p) (hp : leftFibrations p)
    (H : B ⊗ Δ[1] ⟶ B) (h₀ : SSet.ι₀ ≫ H = 𝟙 B)
    (r : B ⟶ A) (hr : r ≫ i = SSet.ι₁ ≫ H)
    (G : A ⊗ Δ[1] ⟶ A) (hg : G ≫ i = (i ▷ Δ[1]) ≫ H) :
    rightAnodyneExtensions j := by
  have : Mono j := sq.flip.mono_fst_of_mono
  have h : CommSq (𝟙 E) SSet.ι₀ p ((p ▷ Δ[1]) ≫ H) := ⟨by
    rw [SSet.ι₀_comp_assoc, h₀, Category.comp_id, Category.id_comp]⟩
  obtain ⟨F⟩ := ((leftAnodyneExtensions_initialCylinderEndpoint E p hp).sq_hasLift h).exists_lift
  have h₁ : (p ≫ r) ≫ i = (SSet.ι₁ ≫ F.l) ≫ p := by
    rw [Category.assoc, hr, Category.assoc, F.fac_right, SSet.ι₁_comp_assoc]
  have hrel : ((a ▷ Δ[1]) ≫ G) ≫ i = ((j ▷ Δ[1]) ≫ F.l) ≫ p := by
    rw [Category.assoc, hg, Category.assoc, F.fac_right, ← comp_whiskerRight_assoc,
      sq.w, comp_whiskerRight_assoc]
  exact rightAnodyneExtensions_of_deformation j (sq.lift _ _ h₁) F.l (sq.lift _ _ hrel)
    F.fac_left (sq.lift_snd _ _ _).symm (sq.lift_snd _ _ _).symm

/-- HTT Proposition 4.1.2.15, for arbitrary simplicial bases. -/
theorem smoothMaps_of_leftFibrations {X Y : SSet.{u}} {p : X ⟶ Y}
    (hp : leftFibrations p) : smoothMaps p := by
  apply (smoothMaps_iff_rightHornPullbacks p).2
  intro n i hi b
  let B := (Δ[n + 1] : SSet.{u})
  let A := horn.{u} (n + 1) i
  let H := rightHornPrismClamp.{u} n i
  let T := terminalFace.{u}
  let U := A.unionProd T
  let R := Subcomplex.lift (U.ι ≫ H) (range_rightHornPrismClamp n i hi)
  have hR : R ≫ A.ι = U.ι ≫ H := Subcomplex.lift_ι _ _
  let z := stdSimplex.isTerminalObj₀.from B ≫ terminalFaceVertexIso.hom
  let e := lift (𝟙 B) z ≫ Subcomplex.unionProd.ι₁ A T
  have he : e ≫ U.ι = SSet.ι₁ := by
    dsimp only [e, U]
    rw [Category.assoc, Subcomplex.unionProd.ι₁_ι]
    apply CartesianMonoidalCategory.hom_ext
    · simp [B]
    · simp [B, T, z, terminalFaceVertexIso_hom_ι, stdSimplex.δ_zero_eq_const, SSet.comp_const]
  let j : Over.mk (A.ι ≫ b) ⟶ Over.mk b := Over.homMk A.ι rfl
  have sq : IsPullback (pullback.fst (A.ι ≫ b) p) ((Over.pullback p).map j).left A.ι
      (pullback.fst b p) := by
    refine IsPullback.of_bot ?_ ?_ (IsPullback.of_hasPullback b p)
    · have e : ((Over.pullback p).map j).left ≫ pullback.snd b p =
          pullback.snd (A.ι ≫ b) p := Over.w _
      rw [e]
      exact IsPullback.of_hasPullback _ _
    · exact (pullback.lift_fst (pullback.fst (A.ι ≫ b) p ≫ A.ι)
        (pullback.snd (A.ι ≫ b) p) _).symm
  refine pullback_deformation sq (leftFibrations.of_isPullback
    (IsPullback.of_hasPullback b p).flip hp) H (rightHornPrismClamp_lower n i)
    (e ≫ R) ?_ (Subcomplex.unionProd.ι₂ A T ≫ R) ?_
  · rw [Category.assoc, hR, ← Category.assoc, he]
  · rw [Category.assoc, hR, ← Category.assoc, Subcomplex.unionProd.ι₂_ι]

/-- Base change along a right fibration preserves left anodyne maps. -/
theorem leftAnodyne_pullback_of_rightFibrations {X Y : SSet.{u}} {p : X ⟶ Y}
    (hp : rightFibrations p) {A B : Over Y} (i : A ⟶ B) (hi : leftAnodyneExtensions i.left) :
    leftAnodyneExtensions ((Over.pullback p).map i).left :=
  (smoothMaps_op_iff_preserves_leftAnodyne p).1
    (smoothMaps_of_leftFibrations ((rightFibrations_iff_op_leftFibrations p).1 hp)) i hi

end

end LeanFormalizations.Quasicategories
