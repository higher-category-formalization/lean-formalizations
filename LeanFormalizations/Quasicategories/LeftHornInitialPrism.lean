module

public import LeanFormalizations.Quasicategories.RightHornTerminalPrism
import Mathlib.CategoryTheory.LiftingProperties.ParametrizedAdjunction

public section

open CategoryTheory BraidedCategory Limits MonoidalCategory MonoidalClosed MorphismProperty Opposite
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

open SSet

/- The dual of the mounted right-terminal prism construction, with actual
vertex 0 on the initial side. No assumption on the base simplicial set. -/
private def clampOrdinalProductInitial {n : ℕ} (i : Fin (n + 2)) :
    (Fin (n + 2) × Fin 2) →o Fin (n + 2) where
  toFun x := if x.2 = 0 then min x.1 i else x.1
  monotone' := by
    intro x y h
    by_cases hy : y.2 = 0
    · have hx : x.2 = 0 := le_antisymm (hy ▸ h.2) (Fin.zero_le _)
      simpa only [hx, hy, ite_true] using min_le_min_right i h.1
    · by_cases hx : x.2 = 0
      · simpa only [hx, hy, ite_true, ite_false] using (min_le_left x.1 i).trans h.1
      · simpa only [hx, hy, ite_false] using h.1

/-- Clamp a simplex cylinder towards the chosen vertex on its lower end,
keeping the upper end fixed. -/
def leftHornPrismClamp (n : ℕ) (i : Fin (n + 2)) :
    (Δ[n + 1] ⊗ Δ[1] : SSet.{u}) ⟶ Δ[n + 1] where
  app d := ↾fun z ↦ stdSimplex.objMk ((clampOrdinalProductInitial i).comp
    ((stdSimplex.asOrderHom z.1).prod (stdSimplex.asOrderHom z.2)))
  naturality d e f := by
    apply ConcreteCategory.hom_ext
    intro z
    apply stdSimplex.ext
    intro k
    rfl

theorem leftHornPrismClamp_upper (n : ℕ) (i : Fin (n + 2)) :
    SSet.ι₁ ≫ leftHornPrismClamp.{u} n i = 𝟙 _ := by
  apply SSet.hom_ext
  rintro ⟨⟨m⟩⟩
  apply ConcreteCategory.hom_ext
  intro z
  apply stdSimplex.ext
  intro k
  rfl

theorem leftHornPrismClamp_app_apply (n : ℕ) (i : Fin (n + 2)) {m : ℕ}
    (z : (Δ[n + 1] ⊗ Δ[1] : SSet.{u}) _⦋m⦌) (j : Fin (m + 1)) :
    ((leftHornPrismClamp n i).app (op ⦋m⦌) z) j =
      if z.2 j = 0 then min (z.1 j) i else z.1 j := by
  unfold leftHornPrismClamp clampOrdinalProductInitial
  rfl

private abbrev initialPrismFace : (Δ[1] : SSet.{u}).Subcomplex := stdSimplex.face {0}

private theorem range_leftHornPrismClamp (n : ℕ) (i : Fin (n + 2))
    (hi : i < Fin.last (n + 1)) :
    Subcomplex.range (((horn (n + 1) i).unionProd initialPrismFace.{u}).ι ≫ leftHornPrismClamp n i) ≤
      horn (n + 1) i := by
  rintro ⟨⟨m⟩⟩ z ⟨s, rfl⟩
  change (leftHornPrismClamp n i).app (op ⦋m⦌) s.val ∈ (horn (n + 1) i).obj (op ⦋m⦌)
  have hs := (Subcomplex.mem_unionProd_iff (horn (n + 1) i) initialPrismFace s.val).1 s.property
  apply (mem_horn_iff_notMem_range _ i).2
  rcases hs.symm with ha | ht
  · obtain ⟨j, hji, hj⟩ := (mem_horn_iff_notMem_range _ i).1 ha
    refine ⟨j, hji, ?_⟩
    rintro ⟨k, hk⟩
    change (if s.val.2 k = 0 then min (s.val.1 k) i else s.val.1 k) = j at hk
    split at hk
    · rcases le_total (s.val.1 k) i with hle | hle
      · rw [min_eq_left hle] at hk
        exact hj ⟨k, hk⟩
      · rw [min_eq_right hle] at hk
        exact hji hk.symm
    · exact hj ⟨k, hk⟩
  · refine ⟨Fin.last (n + 1), hi.ne', ?_⟩
    rintro ⟨k, hk⟩
    have ht0 : s.val.2 k = 0 := Finset.mem_singleton.mp ((stdSimplex.mem_face_iff _ _).1 ht k)
    change (if s.val.2 k = 0 then min (s.val.1 k) i else s.val.1 k) = Fin.last (n + 1) at hk
    have hclamp : (if s.val.2 k = 0 then min (s.val.1 k) i else s.val.1 k) =
        min (s.val.1 k) i := ite_eq_left ht0
    have hk' : min (s.val.1 k) i = Fin.last (n + 1) := hclamp.symm.trans hk
    exact (not_le_of_gt hi) (hk' ▸ min_le_right (s.val.1 k) i)

/-- Each actual left horn is an arrow retract of its initial endpoint prism. -/
noncomputable def leftHorn_retract_initialPrism (n : ℕ) (i : Fin (n + 2))
    (hi : i < Fin.last (n + 1)) :
    RetractArrow (horn.{u} (n + 1) i).ι
      ((horn (n + 1) i).unionProd (stdSimplex.face ({0} : Finset (Fin 2)))).ι := by
  let A := horn.{u} (n + 1) i
  let U := A.unionProd initialPrismFace
  let s : (A : SSet) ⟶ (U : SSet) := SSet.ι₁ ≫ Subcomplex.unionProd.ι₂ A initialPrismFace
  let r : (U : SSet) ⟶ (A : SSet) :=
    Subcomplex.lift (U.ι ≫ leftHornPrismClamp n i) (range_leftHornPrismClamp n i hi)
  have hs : s ≫ U.ι = A.ι ≫ SSet.ι₁ := by
    change (SSet.ι₁ ≫ Subcomplex.unionProd.ι₂ A initialPrismFace) ≫ U.ι = _
    rw [Category.assoc, Subcomplex.unionProd.ι₂_ι, SSet.ι₁_comp]
  have hr : r ≫ A.ι = U.ι ≫ leftHornPrismClamp n i := Subcomplex.lift_ι _ _
  refine ⟨Arrow.homMk s SSet.ι₁ hs, Arrow.homMk r (leftHornPrismClamp n i) hr, ?_⟩
  apply Arrow.hom_ext
  · change s ≫ r = 𝟙 _
    apply (cancel_mono A.ι).1
    rw [Category.assoc, hr, ← Category.assoc s, hs, Category.assoc, leftHornPrismClamp_upper]
    rw [Category.comp_id, Category.id_comp]
  · exact leftHornPrismClamp_upper n i

private theorem initialPrismFace_eq_firstHorn : initialPrismFace.{u} = horn 1 (0 : Fin 2) := by
  change stdSimplex.face {(0 : Fin 2)} = horn 1 0
  have hface : ({(1 : Fin 2)} : Finset (Fin 2))ᶜ = {0} := by decide
  rw [← hface]
  apply le_antisymm (face_le_horn 1 0 (by decide)) _
  rw [horn_eq_iSup]
  apply iSup_le
  rintro ⟨j, hj⟩
  fin_cases j
  · exact (hj rfl).elim
  · exact le_rfl

private noncomputable def initialPrismFaceVertexIso : (Δ[0] : SSet.{u}) ≅ (initialPrismFace : SSet) :=
  stdSimplex.faceSingletonComplIso (1 : Fin 2) ≪≫
    Subcomplex.eqToIso (by
      change stdSimplex.face {(1 : Fin 2)}ᶜ = stdSimplex.face {0}
      rw [show ({(1 : Fin 2)} : Finset (Fin 2))ᶜ = {0} by decide])

private theorem initialPrismFaceVertexIso_hom_ι :
    initialPrismFaceVertexIso.{u}.hom ≫ initialPrismFace.ι = stdSimplex.δ (1 : Fin 2) := by
  dsimp only [initialPrismFaceVertexIso]
  rw [Iso.trans_hom, Category.assoc, Subcomplex.eqToIso_hom, Subcomplex.homOfLE_ι,
    stdSimplex.faceSingletonComplIso_hom_ι]

/-- The actual coface δ₁ selects vertex 0. Its relative internal-hom comparison
is a trivial Kan fibration exactly for a left fibration. RLP against all
simplicial monomorphisms is the intrinsic trivial-Kan-fibration test. -/
theorem leftFibrations_iff_initialEndpointComparison {X Y : SSet.{u}} (p : X ⟶ Y)
    (q : MonoidalClosed.internalHom.PullbackObjObj (stdSimplex.δ (1 : Fin 2)) p) :
    leftFibrations p ↔ (monomorphisms SSet.{u}).rlp q.π := by
  let P := (monomorphisms SSet.{u}).rlp
  let T := initialPrismFace.{u}
  let t := Functor.PullbackObjObj.ofHasPullback internalHom T.ι p
  let e : Arrow.mk (stdSimplex.δ.{u} (1 : Fin 2)) ≅ Arrow.mk T.ι :=
    Arrow.isoMk initialPrismFaceVertexIso (Iso.refl _) (by
      rw [Iso.refl_hom, Category.comp_id]
      exact initialPrismFaceVertexIso_hom_ι)
  let eπ : Arrow.mk q.π ≅ Arrow.mk t.π :=
    Functor.PullbackObjObj.π_iso_of_iso_left (G := MonoidalClosed.internalHom)
      (f₁ := Arrow.mk (stdSimplex.δ (1 : Fin 2))) (f₁' := Arrow.mk T.ι)
      (f₃ := Arrow.mk p) q t e
  change leftFibrations p ↔ P q.π
  rw [P.arrow_mk_iso_iff eπ]
  constructor
  · intro hp
    have hT : leftAnodyneExtensions T.ι := by
      dsimp only [T]
      rw [initialPrismFace_eq_firstHorn]
      intro E F f hf
      exact hf _ (leftHornInclusions.intro 0 (by decide))
    exact rlp_monomorphisms_internalHomComparison_of_leftAnodyne hT hp t
  · intro ht
    rintro _ _ _ @⟨n, i, hi⟩
    let A := horn.{u} (n + 1) i
    let sq := Subcomplex.unionProd.pushoutObjObj A T
    have hLift : HasLiftingProperty sq.flipTensor.ι p :=
      (internalHomAdjunction₂.hasLiftingProperty_iff sq.flipTensor t).2 (ht A.ι inferInstance)
    let eSq : Arrow.mk sq.ι ≅ Arrow.mk sq.flipTensor.ι :=
      Arrow.isoMk (Iso.refl _) (β_ _ _)
    let : HasLiftingProperty ((horn (n + 1) i).unionProd
        (stdSimplex.face ({0} : Finset (Fin 2)))).ι p :=
      (HasLiftingProperty.iff_of_arrow_iso_left eSq p).2 hLift
    exact (leftHorn_retract_initialPrism n i hi).leftLiftingProperty p

end LeanFormalizations.Quasicategories

namespace LeanFormalizations.Cisinski345

open LeanFormalizations.Quasicategories SSet

/- Use the canonical standard point ↔ tensor-unit isomorphism and the closed
unit isomorphism. This is a private comparison, not a competing public
point-cotensor API. Note that op of an isomorphism reverses its objects. -/
private noncomputable def standardPointCotensorIso :
    ihom (Δ[0] : SSet.{u}) ≅ 𝟭 _ :=
  (MonoidalClosed.internalHom.mapIso
    (stdSimplex.isTerminalObj₀.uniqueUpToIso
      CartesianMonoidalCategory.isTerminalTensorUnit).symm.op) ≪≫
      MonoidalClosed.unitNatIso.symm

/-- Restrict an arrow to the specified actual coface, then use the canonical
cotensor-by-a-point isomorphism. The coface index 1 means vertex 0. -/
noncomputable def endpointEvaluation (i : Fin 2) (X : SSet.{u}) :
    (ihom (Δ[1] : SSet.{u})).obj X ⟶ X :=
  (MonoidalClosed.internalHom.map (stdSimplex.δ i).op).app X ≫ standardPointCotensorIso.hom.app X

private theorem endpoint_isPullback {X Y : SSet.{u}} (p : X ⟶ Y) (i : Fin 2)
    (q : MonoidalClosed.internalHom.PullbackObjObj (stdSimplex.δ i) p) :
    IsPullback (q.fst ≫ standardPointCotensorIso.hom.app X) q.snd p (endpointEvaluation i Y) := by
  refine q.isPullback.of_iso (Iso.refl _) (standardPointCotensorIso.app X)
    (Iso.refl _) (standardPointCotensorIso.app Y)
    (by simp) (by simp) (standardPointCotensorIso.hom.naturality p) ?_
  change endpointEvaluation i Y =
    𝟙 ((ihom (Δ[1] : SSet.{u})).obj Y) ≫ endpointEvaluation i Y
  exact (Category.id_comp (endpointEvaluation i Y)).symm

/-- The actual relative evaluation into X ×ᵧ Hom(Δ[1],Y), obtained from
the chosen internal-hom comparison by the canonical point-target isomorphism. -/
noncomputable def relativeEndpointEvaluation {X Y : SSet.{u}} (p : X ⟶ Y) (i : Fin 2)
    (q : MonoidalClosed.internalHom.PullbackObjObj (stdSimplex.δ i) p) :
    (ihom (Δ[1] : SSet.{u})).obj X ⟶ pullback p (endpointEvaluation i Y) :=
  q.π ≫ (endpoint_isPullback p i q).isoPullback.hom

theorem relativeEndpointEvaluation_fst {X Y : SSet.{u}} (p : X ⟶ Y) (i : Fin 2)
    (q : MonoidalClosed.internalHom.PullbackObjObj (stdSimplex.δ i) p) :
    relativeEndpointEvaluation p i q ≫ pullback.fst p (endpointEvaluation i Y) =
      endpointEvaluation i X := by
  let e : q.pt ≅ pullback p (endpointEvaluation i Y) :=
    (endpoint_isPullback p i q).isoPullback
  have hfst : e.hom ≫ pullback.fst p (endpointEvaluation i Y) =
      q.fst ≫ standardPointCotensorIso.hom.app X :=
    (endpoint_isPullback p i q).isoPullback_hom_fst
  have hπ : q.π ≫ q.fst ≫ standardPointCotensorIso.hom.app X = endpointEvaluation i X :=
    q.π_fst_assoc (standardPointCotensorIso.hom.app X)
  change (q.π ≫ e.hom) ≫ pullback.fst p (endpointEvaluation i Y) = endpointEvaluation i X
  exact (Category.assoc q.π e.hom (pullback.fst p (endpointEvaluation i Y))).trans
    ((congrArg (fun r : q.pt ⟶ X ↦ q.π ≫ r) hfst).trans hπ)

theorem relativeEndpointEvaluation_snd {X Y : SSet.{u}} (p : X ⟶ Y) (i : Fin 2)
    (q : MonoidalClosed.internalHom.PullbackObjObj (stdSimplex.δ i) p) :
    relativeEndpointEvaluation p i q ≫ pullback.snd p (endpointEvaluation i Y) =
      (ihom (Δ[1] : SSet.{u})).map p := by
  let e : q.pt ≅ pullback p (endpointEvaluation i Y) :=
    (endpoint_isPullback p i q).isoPullback
  have hsnd : e.hom ≫ pullback.snd p (endpointEvaluation i Y) = q.snd :=
    (endpoint_isPullback p i q).isoPullback_hom_snd
  change (q.π ≫ e.hom) ≫ pullback.snd p (endpointEvaluation i Y) = (ihom (Δ[1] : SSet.{u})).map p
  exact (Category.assoc q.π e.hom (pullback.snd p (endpointEvaluation i Y))).trans
    ((congrArg (fun r : q.pt ⟶ (ihom (Δ[1] : SSet.{u})).obj Y ↦ q.π ≫ r) hsnd).trans q.π_snd)

private theorem rlp_relativeEndpointEvaluation_iff {X Y : SSet.{u}} (p : X ⟶ Y) (i : Fin 2)
    (q : MonoidalClosed.internalHom.PullbackObjObj (stdSimplex.δ i) p) :
    (monomorphisms SSet.{u}).rlp q.π ↔
      (monomorphisms SSet.{u}).rlp (relativeEndpointEvaluation p i q) := by
  let e : Arrow.mk q.π ≅ Arrow.mk (relativeEndpointEvaluation p i q) :=
    Arrow.isoMk (Iso.refl _) (endpoint_isPullback p i q).isoPullback (by
      change 𝟙 ((ihom (Δ[1] : SSet.{u})).obj X) ≫ relativeEndpointEvaluation p i q =
        relativeEndpointEvaluation p i q
      exact Category.id_comp (relativeEndpointEvaluation p i q))
  exact ((monomorphisms SSet.{u}).rlp).arrow_mk_iso_iff e

/-- Corrected Cisinski 3.4.5, left-handed: evaluation at the actual vertex 0. -/
theorem leftFibrations_iff_initialEvaluation {X Y : SSet.{u}} (p : X ⟶ Y)
    (q : MonoidalClosed.internalHom.PullbackObjObj (stdSimplex.δ (1 : Fin 2)) p) :
    leftFibrations p ↔ (monomorphisms SSet.{u}).rlp (relativeEndpointEvaluation p 1 q) :=
  (leftFibrations_iff_initialEndpointComparison p q).trans
    (rlp_relativeEndpointEvaluation_iff p 1 q)

/-- Corrected Cisinski 3.4.5, right-handed: evaluation at the actual vertex 1.
The raw comparison is the existing mounted right-terminal theorem. -/
theorem rightFibrations_iff_terminalEvaluation {X Y : SSet.{u}} (p : X ⟶ Y)
    (q : MonoidalClosed.internalHom.PullbackObjObj (stdSimplex.δ (0 : Fin 2)) p) :
    rightFibrations p ↔ (monomorphisms SSet.{u}).rlp (relativeEndpointEvaluation p 0 q) :=
  (rightFibrations_iff_terminalEndpointComparison p q).trans
    (rlp_relativeEndpointEvaluation_iff p 0 q)

end LeanFormalizations.Cisinski345

end
