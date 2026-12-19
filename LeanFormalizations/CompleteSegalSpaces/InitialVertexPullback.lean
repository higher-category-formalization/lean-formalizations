module

public import LeanFormalizations.CompleteSegalSpaces.YonedaEvaluation

/-!
# The initial-vertex pullback of a simplicial space

Rasekh's ICERM notes, Definition 11.3 and Lemma 11.10 (pp. 90, 92), use the
comparison `(fₙ, 0*)`. Horizontal Yoneda identifies this arrow with the
relative restriction along the initial vertex, whose pullback legs occur in
the opposite order. The arrow comparison itself does not require fibrancy.
-/

@[expose] public section

open CategoryTheory Limits Opposite
open scoped Simplicial

universe u

namespace LeanFormalizations.CompleteSegalSpaces

variable {E X : BisimplicialSet.{u}}

/-- The comparison from `Eₙ` to `Xₙ ×[X₀] E₀`, in the order of ICERM Lemma 11.10. -/
noncomputable def initialVertexPullbackMap (f : E ⟶ X) (n : ℕ) :
    E.obj (op ⦋n⦌) ⟶ pullback (X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op) (f.app (op ⦋0⦌)) :=
  pullback.lift (f.app (op ⦋n⦌)) (E.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op)
    (f.naturality _).symm

@[reassoc (attr := simp)]
theorem initialVertexPullbackMap_fst (f : E ⟶ X) (n : ℕ) :
    initialVertexPullbackMap f n ≫ pullback.fst _ _ = f.app (op ⦋n⦌) :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
theorem initialVertexPullbackMap_snd (f : E ⟶ X) (n : ℕ) :
    initialVertexPullbackMap f n ≫ pullback.snd _ _ =
      E.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op :=
  pullback.lift_snd _ _ _

/-- Horizontal Yoneda intertwines restriction in the weight with the simplicial operator. -/
theorem horizontalRestriction_stdSimplex_map {m n : ℕ} (v : ⦋m⦌ ⟶ ⦋n⦌) :
    horizontalRestriction X (SSet.stdSimplex.map v) ≫ (horizontalWeightedLimitStdSimplex X m).hom =
      (horizontalWeightedLimitStdSimplex X n).hom ≫ X.map v.op := by
  ext d a
  exact (SSet.yonedaEquiv_naturality v a).symm

set_option backward.isDefEq.respectTransparency false in
/-- Identify the two relative targets, exchanging the legs after applying horizontal Yoneda. -/
noncomputable def initialVertexPullbackTargetIso (f : E ⟶ X) (n : ℕ) :
    relativeHorizontalRestrictionTarget f (horizontalInitialVertex n) ≅
      pullback (X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op) (f.app (op ⦋0⦌)) :=
  asIso (pullback.map _ _ (f.app (op ⦋0⦌)) (X.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0).op)
    (horizontalWeightedLimitStdSimplex E 0).hom (horizontalWeightedLimitStdSimplex X n).hom
    (horizontalWeightedLimitStdSimplex X 0).hom (horizontalWeightedLimitStdSimplex_natural f 0)
    (horizontalRestriction_stdSimplex_map (X := X) (SimplexCategory.const ⦋0⦌ ⦋n⦌ 0))) ≪≫
    pullbackSymmetry _ _

set_option backward.isDefEq.respectTransparency false in
/-- The weighted relative restriction at vertex zero is the explicit ICERM comparison arrow. -/
noncomputable def initialVertexPullbackArrowIso (f : E ⟶ X) (n : ℕ) :
    Arrow.mk (relativeHorizontalRestriction f (horizontalInitialVertex n)) ≅
      Arrow.mk (initialVertexPullbackMap f n) :=
  Arrow.isoMk' _ _ (horizontalWeightedLimitStdSimplex E n) (initialVertexPullbackTargetIso f n) (by
    apply pullback.hom_ext
    · simp [initialVertexPullbackTargetIso, horizontalWeightedLimitStdSimplex_natural]
    · simp [initialVertexPullbackTargetIso, horizontalInitialVertex,
        horizontalRestriction_stdSimplex_map])

/-- Lifting against every monomorphism is unchanged by the arrow comparison in each degree. -/
theorem rlp_horizontalInitialVertex_iff (f : E ⟶ X) (n : ℕ) :
    (MorphismProperty.monomorphisms SSet.{u}).rlp
        (relativeHorizontalRestriction f (horizontalInitialVertex n)) ↔
      (MorphismProperty.monomorphisms SSet.{u}).rlp (initialVertexPullbackMap f n) :=
  (MorphismProperty.monomorphisms SSet.{u}).rlp.arrow_mk_iso_iff (initialVertexPullbackArrowIso f n)

/-- The explicit initial-vertex lifting tests, together with Reedy fibrancy of the map,
characterize Reedy left fibrations. -/
theorem isReedyLeftFibration_iff_initialVertexPullback (f : E ⟶ X) :
    IsReedyLeftFibration f ↔ IsReedyFibration f ∧
      ∀ n, (MorphismProperty.monomorphisms SSet.{u}).rlp (initialVertexPullbackMap f n) :=
  and_congr_right fun _ ↦ forall_congr' (rlp_horizontalInitialVertex_iff f)

end LeanFormalizations.CompleteSegalSpaces
