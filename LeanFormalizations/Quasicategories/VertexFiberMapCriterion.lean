module

public import LeanFormalizations.Quasicategories.SectionSpacePostcomposition
public import LeanFormalizations.Quasicategories.KanPullbackHomotopyEquivalence
import LeanFormalizations.Quasicategories.OneSidedFibrationKanFibers
import LeanFormalizations.Quasicategories.TrivialVertexFiberCriterion
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting

/-!
# Detecting trivial right fibrations on maps of strict vertex fibers

For a triangle `X → Y → S`, its comparison over a vertex of `S` is a base
change of `X → Y`. Conversely every vertex of `Y` gives a point of one of
these strict fibers. Pulling the comparison back once more therefore tests
the ordinary vertex fiber of `X → Y`, as in the
[proof of HTT 2.4.4.3](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec4-cartfib.tex#L674-L679).
The lifting test uses no fibrancy of `S` or of the map `Y → S`.
-/

public section

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra
open scoped Simplicial SSet.modelCategoryQuillen

universe u

namespace LeanFormalizations.Quasicategories

variable {X Y S : SSet.{u}}

/-- The strict comparison lies over `t`, with the two first projections as its legs. -/
theorem isPullback_vertexFiberMap (p : X ⟶ S) (q : Y ⟶ S) (t : X ⟶ Y) (w : t ≫ q = p)
    (v : (Δ[0] : SSet.{u}) ⟶ S) :
    IsPullback (pullback.fst p v) (vertexFiberMap p q t w v) t (pullback.fst q v) := by
  subst p
  apply IsPullback.of_bot _ (by simp [vertexFiberMap]) (IsPullback.of_hasPullback q v)
  simpa [vertexFiberMap] using (IsPullback.of_hasPullback (t ≫ q) v)

/-- A right fibration over a Kan complex lifts against all monos exactly when
it has a two-sided simplicial homotopy inverse. -/
theorem rlp_monomorphisms_iff_homotopyInverse_of_rightFibrations [Y.KanComplex]
    (t : X ⟶ Y) (ht : rightFibrations t) :
    (monomorphisms SSet.{u}).rlp t ↔ HasSimplicialHomotopyInverse t := by
  refine ⟨hasSimplicialHomotopyInverse_of_rlp_monomorphisms t, ?_⟩
  rintro ⟨s, ⟨h⟩, ⟨k⟩⟩
  let : Fibration t := fibration_of_rightFibrations_of_kanComplex t ht
  let : X.KanComplex := isFibrant_of_fibration t
  exact rlp_monomorphisms_of_fibration_of_homotopyInverse t s h k

/-- For a right fibration `t` over `S`, its RLP against all monos can be tested
on the maps it induces on fibers over vertices of `S`. -/
theorem rlp_monomorphisms_iff_vertexFiberMap (p : X ⟶ S) (q : Y ⟶ S) (t : X ⟶ Y)
    (w : t ≫ q = p) (ht : rightFibrations t) :
    (monomorphisms SSet.{u}).rlp t ↔ ∀ v : (Δ[0] : SSet.{u}) ⟶ S,
      (monomorphisms SSet.{u}).rlp (vertexFiberMap p q t w v) := by
  let M := (monomorphisms SSet.{u}).rlp
  refine ⟨fun h v ↦ M.of_isPullback (isPullback_vertexFiberMap p q t w v) h, ?_⟩
  intro h
  apply rlp_monomorphisms_of_rightFibrations_of_trivial_vertexFibers t ht
  intro y
  let v := y ≫ q
  let k : (Δ[0] : SSet.{u}) ⟶ pullback q v := pullback.lift y (𝟙 _) (by simp [v])
  let j := vertexFiberMap p q t w v
  -- The outer rectangle pulls `t` back to the vertex `y`, not merely to its image `v`.
  have sq : IsPullback (pullback.fst j k ≫ pullback.fst p v) (pullback.snd j k) t y := by
    simpa [k] using (IsPullback.of_hasPullback j k).paste_horiz (isPullback_vertexFiberMap p q t w v)
  let e := sq.isoPullback
  let pt := SSet.stdSimplex.isTerminalObj₀.{u}.uniqueUpToIso terminalIsTerminal
  have hπ : M (pullback.snd j k) := M.of_isPullback (IsPullback.of_hasPullback j k) (h v)
  exact (M.arrow_mk_iso_iff (Arrow.isoMk' (pullback.snd j k) (terminal.from (pullback t y))
    e pt (terminal.hom_ext _ _))).1 hπ

/-- If `Y → S` is also a right fibration, each target fiber is Kan. In that
case one can instead test the strict comparison maps for homotopy inverses. -/
theorem rlp_monomorphisms_iff_vertexFiberMap_homotopyInverse (p : X ⟶ S) (q : Y ⟶ S)
    (t : X ⟶ Y) (w : t ≫ q = p) (ht : rightFibrations t) (hq : rightFibrations q) :
    (monomorphisms SSet.{u}).rlp t ↔ ∀ v : (Δ[0] : SSet.{u}) ⟶ S,
      HasSimplicialHomotopyInverse (vertexFiberMap p q t w v) := by
  refine (rlp_monomorphisms_iff_vertexFiberMap p q t w ht).trans (forall_congr' fun v ↦ ?_)
  let : (Δ[0] : SSet.{u}).KanComplex := kanComplex_standardPoint
  let := kanComplex_pullback_of_rightFibrations q hq v
  exact rlp_monomorphisms_iff_homotopyInverse_of_rightFibrations _
    (rightFibrations.of_isPullback (isPullback_vertexFiberMap p q t w v) ht)

end LeanFormalizations.Quasicategories
