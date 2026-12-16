module

public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Basic

import LeanFormalizations.CompleteSegalSpaces.OrdinalGroupoidHorns
import LeanFormalizations.Quasicategories.InitialPrismFiberLift
import LeanFormalizations.Quasicategories.KanAndOneSidedFibrations
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.PushoutProduct

/-!
# The trivial vertex-fiber criterion for Kan fibrations

The strict initial vertex fiber supplies the lower face of the initial
prism. Ordinary anodyne lifting fills the prism, and its upper endpoint
solves the original boundary square.

[HTT Remark 2.1.3.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=86)
-/

public section

open CategoryTheory HomotopicalAlgebra Limits MorphismProperty SSet
open LeanFormalizations.CompleteSegalSpaces (anodyneExtensions_initialVertexStdSimplexOne)
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.Quasicategories

/-- A Kan fibration lifts against every monomorphism if the terminal maps of
its strict vertex fibers do. Fill the initial prism using the initial vertex
fiber and lift its anodyne inclusion to recover the prescribed boundary.
This is the Kan-fibration step used in HTT Remark 2.1.3.5. -/
theorem rlp_monomorphisms_of_fibration_of_trivial_vertexFibers {X Y : SSet.{u}}
    (p : X ⟶ Y) [Fibration p]
    (hv : ∀ v : (Δ[0] : SSet.{u}) ⟶ Y,
      (monomorphisms SSet.{u}).rlp (terminal.from (pullback p v))) :
    (monomorphisms SSet.{u}).rlp p := by
  have hp := (HomotopicalAlgebra.fibration_iff p).1 inferInstance
  have hright : rightFibrations p := by
    rw [kanFibrations_eq_left_inf_right] at hp
    exact hp.2
  rw [SSet.rlp_monomorphisms]
  rintro _ _ _ ⟨n⟩
  refine ⟨fun {a g} sq ↦ ?_⟩
  obtain ⟨l, hTop, hBase⟩ := exists_initialPrismLift_of_rightFibrations
    p hright n g a sq.w (hv _)
  let lower := stdSimplex.face.{u} {(0 : Fin 2)}
  let prism := (boundary n).unionProd lower
  have hLower : anodyneExtensions lower.ι :=
    (anodyneExtensions.arrow_mk_iso_iff
      (Arrow.isoMk (stdSimplex.faceSingletonIso 0) (Iso.refl _)
        (by
          change (stdSimplex.faceSingletonIso 0).hom ≫ (stdSimplex.face {0}).ι =
            stdSimplex.δ (1 : Fin 2) ≫ 𝟙 _
          rw [Category.comp_id, stdSimplex.faceSingletonIso_zero_hom_comp_ι_eq_δ]))).1
      anodyneExtensions_initialVertexStdSimplexOne
  have hPrism : anodyneExtensions prism.ι :=
    SSet.anodyneExtensions_unionProd_ι (boundary n) _ hLower
  let prismSq : CommSq l prism.ι p (standardSimplexCylinderCollapse n ≫ g) := ⟨hBase⟩
  obtain ⟨fill⟩ := ((hPrism p hp).sq_hasLift prismSq).exists_lift
  refine CommSq.HasLift.mk' ⟨SSet.ι₁ ≫ fill.l, ?_, ?_⟩
  · let side := Subcomplex.unionProd.ι₂ (boundary n) lower
    have hEndpoint : SSet.ι₁ ≫ side ≫ prism.ι = (boundary n).ι ≫ SSet.ι₁ := by
      dsimp only [side, prism]
      rw [Subcomplex.unionProd.ι₂_ι, SSet.ι₁_comp]
    calc
      (boundary n).ι ≫ SSet.ι₁ ≫ fill.l = (SSet.ι₁ ≫ side ≫ prism.ι) ≫ fill.l :=
        (Category.assoc _ _ _).symm.trans (congrArg (· ≫ fill.l) hEndpoint.symm)
      _ = SSet.ι₁ ≫ side ≫ l := by
        rw [Category.assoc SSet.ι₁ (side ≫ prism.ι) fill.l, Category.assoc side, fill.fac_left]
      _ = a := hTop
  · rw [Category.assoc, fill.fac_right, ← Category.assoc,
      (standardSimplexCylinderCollapse_endpoints n).2, Category.id_comp]

end LeanFormalizations.Quasicategories
