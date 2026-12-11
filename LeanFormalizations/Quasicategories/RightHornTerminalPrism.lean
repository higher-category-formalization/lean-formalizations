module

public import LeanFormalizations.Quasicategories.RightAnodyneCartesianProduct
public import Mathlib.AlgebraicTopology.SimplicialSet.PushoutProduct
import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction

/-!
# Right horns retract from terminal-endpoint prisms

At the lower endpoint keep the ordinal coordinate. At the terminal endpoint
replace it by its maximum with the horn index. The resulting map preserves
the horn arm and sends the terminal arm into the horn. Retraction and the
Cartesian lifting adjunction give the right homotopy extension test.

[Dual of HTT Corollary 2.1.2.10](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec1-leftfib.tex#L390-L397)
-/

public section

open CategoryTheory BraidedCategory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

open SSet

private def clampOrdinalProduct {n : ℕ} (i : Fin (n + 2)) :
    (Fin (n + 2) × Fin 2) →o Fin (n + 2) where
  toFun x := if x.2 = 0 then x.1 else max x.1 i
  monotone' := by
    intro x y h
    by_cases hy : y.2 = 0
    · have hx : x.2 = 0 := le_antisymm (hy ▸ h.2) (Fin.zero_le _)
      simpa only [hx, hy, ite_true] using h.1
    · by_cases hx : x.2 = 0
      · simpa only [hx, hy, ite_true, ite_false] using h.1.trans (le_max_left _ i)
      · simpa only [hx, hy, ite_false] using max_le_max_right i h.1

/-- Fold the upper end of a simplex cylinder towards a chosen vertex, keeping its lower end. -/
def rightHornPrismClamp (n : ℕ) (i : Fin (n + 2)) :
    (Δ[n + 1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[n + 1] where
  app d := ↾fun z ↦ stdSimplex.objMk ((clampOrdinalProduct i).comp
    ((stdSimplex.asOrderHom z.1).prod (stdSimplex.asOrderHom z.2)))
  naturality d e f := by
    apply ConcreteCategory.hom_ext
    intro z
    apply stdSimplex.ext
    intro k
    rfl

/-- The ordinal clamp restricts to the identity at the lower endpoint. -/
theorem rightHornPrismClamp_lower (n : ℕ) (i : Fin (n + 2)) :
    SSet.ι₀ ≫ rightHornPrismClamp.{u} n i = 𝟙 _ := by
  apply SSet.hom_ext
  rintro ⟨⟨m⟩⟩
  apply ConcreteCategory.hom_ext
  intro z
  apply stdSimplex.ext
  intro k
  rfl

/-- The clamp on an individual vertex of an arbitrary simplex of the cylinder. -/
theorem rightHornPrismClamp_app_apply (n : ℕ) (i : Fin (n + 2)) {m : ℕ}
    (z : (Δ[n + 1] ⊗ Δ[1] : SSet.{u}) _⦋m⦌) (j : Fin (m + 1)) :
    ((rightHornPrismClamp n i).app (op ⦋m⦌) z) j =
      if z.2 j = 0 then z.1 j else max (z.1 j) i := by
  unfold rightHornPrismClamp clampOrdinalProduct
  rfl

private abbrev terminalFace : (Δ[1] : SSet.{u}).Subcomplex := stdSimplex.face {1}

private theorem range_rightHornPrismClamp (n : ℕ) (i : Fin (n + 2)) (hi : 0 < i) :
    Subcomplex.range (((horn (n + 1) i).unionProd terminalFace.{u}).ι ≫ rightHornPrismClamp n i) ≤
      horn (n + 1) i := by
  rintro ⟨⟨m⟩⟩ z ⟨s, rfl⟩
  change (rightHornPrismClamp n i).app (op ⦋m⦌) s.val ∈ (horn (n + 1) i).obj (op ⦋m⦌)
  have hs := (Subcomplex.mem_unionProd_iff (horn (n + 1) i) terminalFace s.val).1 s.property
  apply (mem_horn_iff_notMem_range _ i).2
  rcases hs.symm with ha | ht
  · obtain ⟨j, hji, hj⟩ := (mem_horn_iff_notMem_range _ i).1 ha
    refine ⟨j, hji, ?_⟩
    rintro ⟨k, hk⟩
    change (if s.val.2 k = 0 then s.val.1 k else max (s.val.1 k) i) = j at hk
    split at hk
    · exact hj ⟨k, hk⟩
    · rcases le_total (s.val.1 k) i with hle | hle
      · rw [max_eq_right hle] at hk
        exact hji hk.symm
      · rw [max_eq_left hle] at hk
        exact hj ⟨k, hk⟩
  · refine ⟨0, hi.ne, ?_⟩
    rintro ⟨k, hk⟩
    have ht1 : s.val.2 k = 1 := Finset.mem_singleton.mp ((stdSimplex.mem_face_iff _ _).1 ht k)
    change (if s.val.2 k = 0 then s.val.1 k else max (s.val.1 k) i) = 0 at hk
    rw [ht1, ite_eq_right (by decide : (1 : Fin 2) ≠ 0)] at hk
    exact (not_le_of_gt hi) (hk ▸ le_max_right (s.val.1 k) i)

/-- Every right horn inclusion retracts from its pushout-product with the terminal endpoint. -/
noncomputable def rightHorn_retract_terminalPrism (n : ℕ) (i : Fin (n + 2)) (hi : 0 < i) :
    RetractArrow (horn.{u} (n + 1) i).ι ((horn (n + 1) i).unionProd (stdSimplex.face ({1} : Finset (Fin 2)))).ι := by
  let A := horn.{u} (n + 1) i
  let U := A.unionProd terminalFace
  let s : (A : SSet) ⟶ (U : SSet) := SSet.ι₀ ≫ Subcomplex.unionProd.ι₂ A terminalFace
  let r : (U : SSet) ⟶ (A : SSet) :=
    Subcomplex.lift (U.ι ≫ rightHornPrismClamp n i) (range_rightHornPrismClamp n i hi)
  have hs : s ≫ U.ι = A.ι ≫ SSet.ι₀ := by
    change (SSet.ι₀ ≫ Subcomplex.unionProd.ι₂ A terminalFace) ≫ U.ι = _
    rw [Category.assoc, Subcomplex.unionProd.ι₂_ι, SSet.ι₀_comp]
  have hr : r ≫ A.ι = U.ι ≫ rightHornPrismClamp n i := Subcomplex.lift_ι _ _
  refine ⟨Arrow.homMk s SSet.ι₀ hs, Arrow.homMk r (rightHornPrismClamp n i) hr, ?_⟩
  apply Arrow.hom_ext
  · change s ≫ r = 𝟙 _
    apply (cancel_mono A.ι).1
    rw [Category.assoc, hr, ← Category.assoc s, hs, Category.assoc, rightHornPrismClamp_lower]
    rw [Category.comp_id, Category.id_comp]
  · exact rightHornPrismClamp_lower n i

private theorem terminalFace_eq_lastHorn : terminalFace.{u} = horn 1 (1 : Fin 2) := by
  change stdSimplex.face {(1 : Fin 2)} = horn 1 1
  have hface : ({(0 : Fin 2)} : Finset (Fin 2))ᶜ = {1} := by decide
  rw [← hface]
  apply le_antisymm (face_le_horn 0 1 (by decide)) _
  rw [horn_eq_iSup]
  apply iSup_le
  rintro ⟨j, hj⟩
  fin_cases j
  · exact le_rfl
  · exact (hj rfl).elim

private noncomputable def terminalFaceVertexIso : (Δ[0] : SSet.{u}) ≅ (terminalFace : SSet) :=
  stdSimplex.faceSingletonComplIso (0 : Fin 2) ≪≫
    Subcomplex.eqToIso (by
      change stdSimplex.face {(0 : Fin 2)}ᶜ = stdSimplex.face {1}
      rw [show ({(0 : Fin 2)} : Finset (Fin 2))ᶜ = {1} by decide])

private theorem terminalFaceVertexIso_hom_ι :
    terminalFaceVertexIso.{u}.hom ≫ terminalFace.ι = stdSimplex.δ (0 : Fin 2) := by
  dsimp only [terminalFaceVertexIso]
  rw [Iso.trans_hom, Category.assoc, Subcomplex.eqToIso_hom, Subcomplex.homOfLE_ι,
    stdSimplex.faceSingletonComplIso_hom_ι]

/-- The terminal endpoint comparison lifts against all monomorphisms exactly
when the ambient map is a right fibration. -/
theorem rightFibrations_iff_terminalEndpointComparison {X Y : SSet.{u}} (p : X ⟶ Y)
    (q : MonoidalClosed.internalHom.PullbackObjObj (stdSimplex.δ (0 : Fin 2)) p) :
    rightFibrations p ↔ (monomorphisms SSet.{u}).rlp q.π := by
  let P := (monomorphisms SSet.{u}).rlp
  let T := terminalFace.{u}
  let t := Functor.PullbackObjObj.ofHasPullback internalHom T.ι p
  let e : Arrow.mk (stdSimplex.δ.{u} (0 : Fin 2)) ≅ Arrow.mk T.ι :=
    Arrow.isoMk terminalFaceVertexIso (Iso.refl _) (by
      rw [Iso.refl_hom, Category.comp_id]
      exact terminalFaceVertexIso_hom_ι)
  let eπ : Arrow.mk q.π ≅ Arrow.mk t.π :=
    Functor.PullbackObjObj.π_iso_of_iso_left (G := MonoidalClosed.internalHom)
      (f₁ := Arrow.mk (stdSimplex.δ (0 : Fin 2))) (f₁' := Arrow.mk T.ι)
      (f₃ := Arrow.mk p) q t e
  change rightFibrations p ↔ P q.π
  rw [P.arrow_mk_iso_iff eπ]
  constructor
  · intro hp
    have hT : rightAnodyneExtensions T.ι := by
      dsimp only [T]
      rw [terminalFace_eq_lastHorn]
      intro E F f hf
      exact hf _ (rightHornInclusions.intro 1 (by decide))
    exact rlp_monomorphisms_internalHomComparison_of_rightAnodyne hT hp t
  · intro ht
    rintro _ _ _ @⟨n, i, hi⟩
    let A := horn.{u} (n + 1) i
    let sq := Subcomplex.unionProd.pushoutObjObj A T
    have hLift : HasLiftingProperty sq.flipTensor.ι p :=
      (internalHomAdjunction₂.hasLiftingProperty_iff sq.flipTensor t).2 (ht A.ι inferInstance)
    let eSq : Arrow.mk sq.ι ≅ Arrow.mk sq.flipTensor.ι :=
      Arrow.isoMk (Iso.refl _) (β_ _ _)
    let : HasLiftingProperty ((horn (n + 1) i).unionProd
        (stdSimplex.face ({1} : Finset (Fin 2)))).ι p :=
      (HasLiftingProperty.iff_of_arrow_iso_left eSq p).2 hLift
    exact (rightHorn_retract_terminalPrism n i hi).leftLiftingProperty p

end LeanFormalizations.Quasicategories
