module

import LeanFormalizations.Quasicategories.ContravariantRecognition
import LeanFormalizations.Quasicategories.EdgeSectionEvaluation
import all LeanFormalizations.Quasicategories.RightFibrationTransportClassTests
import all LeanFormalizations.Quasicategories.ProperRightReplacementTests
import all LeanFormalizations.Quasicategories.RightFibrationComponentPushforwardTests
import all LeanFormalizations.Quasicategories.RightFibrationSliceLocalizationTests

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra SSet
open scoped Simplicial

namespace LeanFormalizations.Quasicategories.RightFibrationTransportClassTests

open RightFibrationCategory RightFibrationCategory.Contravariant

universe u

-- Over the walking arrow, the inclusion at zero is a fibration but not an equivalence.
private theorem zero :
    (trivialCofs B).rlp inclusionRF.hom ∧ ¬ equivalences B inclusionRF.hom :=
  ⟨(rlp_iff _ targetRF.property).2 rightFibrations_initialPoint, initial_not_inverted⟩

-- At one, the same triangle shape yields a trivial cofibration but not a fibration.
private theorem one : trivialCofs B face ∧ ¬ (trivialCofs B).rlp face := by
  refine ⟨(trivialCof_iff_anodyne face targetRF.property).2
    rightAnodyneExtensions_terminalEndpoint, fun h ↦ postcomposition_not_right ?_⟩
  rw [← face.w]
  exact rightFibrations.comp_mem _ _ (right_of_rlp face h) targetRF.property

private theorem actualFactorization :
    Nonempty (MapFactorizationData (trivialCofs B) (trivialCofs B).rlp face) :=
  factorization_of_target face targetRF.property

-- Over the point even the other endpoint is a trivial cofibration.
-- The target of this inclusion is not right fibrant over the point.
private theorem point :
    ∃ (X Y : Over P) (i : X ⟶ Y), trivialCofs P i ∧ ¬ rightAnodyneExtensions i.left := by
  let p : B ⟶ P := stdSimplex.isTerminalObj₀.from B
  let t : Over.mk p ⟶ Over.mk (𝟙 P) := Over.homMk p (Category.comp_id _)
  let i : Over.mk (𝟙 P) ⟶ Over.mk p :=
    Over.homMk (stdSimplex.δ (1 : Fin 2)) (stdSimplex.isTerminalObj₀.hom_ext _ _)
  let j : Over.mk (𝟙 P) ⟶ Over.mk p :=
    Over.homMk terminalPoint (stdSimplex.isTerminalObj₀.hom_ext _ _)
  have : IsIso ((sliceComponents P).map j) :=
    isIso_sliceComponents_map_of_rightAnodyne j rightAnodyneExtensions_terminalEndpoint
  have e (k : Over.mk (𝟙 P) ⟶ Over.mk p) :
      (sliceComponents P).map k ≫ (sliceComponents P).map t = 𝟙 _ := by
    rw [← Functor.map_comp, show k ≫ t = 𝟙 _ from Over.OverMorphism.ext
      (stdSimplex.isTerminalObj₀.hom_ext _ _), (sliceComponents P).map_id]
  have : IsIso ((sliceComponents P).map t) := IsIso.of_isIso_fac_left (e j)
  have : Mono i.left := (inferInstance : Mono (stdSimplex.δ.{0} (1 : Fin 2)))
  exact ⟨_, _, i, ⟨Over.mono_of_mono_left i, IsIso.of_isIso_fac_right (e i)⟩,
    fun h ↦ not_isRightCofinal_initialEndpoint (isRightCofinal_of_rightAnodyne h)⟩

-- The missing factorization is inhabited unconditionally on all Kan bases.
private theorem kan (S : SSet.{u}) [S.KanComplex] : Factors S := by
  apply (existsUnique_iff S).1
  refine ⟨KanQuillen.sliceModel S, KanQuillen.kanBase S, ?_⟩
  intro M h
  exact KanQuillen.slice_unique S M h.classes.1 h.fibrant

private theorem recover (S : SSet.{u}) [S.KanComplex] :
    model (kan S) = KanQuillen.sliceModel S := by
  let _ := KanQuillen.sliceModel S
  exact (unique (kan S) (KanQuillen.sliceModel S) (KanQuillen.kanBase S).classes.1
    (KanQuillen.kanBase S).fibrant).symm

end LeanFormalizations.Quasicategories.RightFibrationTransportClassTests
