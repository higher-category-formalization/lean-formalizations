module

public import LeanFormalizations.Quasicategories.FiberwiseBasedLoops
public import LeanFormalizations.Quasicategories.TwistedArrowZeroSection

/-!
# The right fibration of zero-based mapping loops

The zero section of the actual twisted-arrow right fibration defines a
family of vertical loops with both endpoints at the zero arrow. See Lurie,
*Higher Algebra*, Remark 1.1.2.8, Construction 5.2.1.1 and Proposition
5.2.1.3. The relative comparison uses the right-fibration dual of *Higher
Topos Theory*, Corollaries 2.1.2.7 and 2.1.2.9.
-/

public section

open CategoryTheory Limits MonoidalClosed Opposite
open scoped Simplicial

universe u

namespace LeanFormalizations.Quasicategories

open SSet

/-- For a quasicategory with a specified zero vertex, the coherent zero arrows
base a right fibration of vertical loops. Its strict fibers are the strict
cylinder loops at the chosen zero arrows in the twisted-arrow fibers.
The fiber isomorphism retains the entire path in the twisted-arrow simplicial set. -/
theorem exists_twistedArrowZeroBasedLoops {X : SSet.{u}} [X.Quasicategory]
    (z : X _⦋0⦌) (hz : IsZero X z) :
    ∃ (s : X ⨯ X.op ⟶ twistedArrow X) (hs : s ≫ twistedArrowProjection X = 𝟙 _),
      rightFibrations (fiberwiseBasedLoopsProjection s hs) ∧
      (∀ a : (X ⨯ X.op) _⦋0⦌,
        ∃ T : (Δ[2] : SSet.{u}) ⟶ X,
          stdSimplex.map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1) ≫ T = SSet.const z ∧
          stdSimplex.δ (1 : Fin 3) ≫ T =
            (SSet.yonedaEquiv (X := X)).symm (s.app (op ⦋0⦌) a)) ∧
      ∃ e : ∀ a : (X ⨯ X.op) _⦋0⦌,
        pullback (fiberwiseBasedLoopsProjection s hs) (SSet.const a : Δ[0] ⟶ _) ≅
          cylinderMappingFiber (fiberSectionVertex s hs a) (fiberSectionVertex s hs a),
        ∀ {T : SSet.{u}} (a : (X ⨯ X.op) _⦋0⦌)
          (f : T ⟶ pullback (fiberwiseBasedLoopsProjection s hs) (SSet.const a : Δ[0] ⟶ _)),
          let b := fiberSectionVertex s hs a
          (cylinderMappingFiberHomEquiv b b (f ≫ (e a).hom)).val ≫
            pullback.fst (twistedArrowProjection X) (SSet.const a : Δ[0] ⟶ _) =
            uncurry ((f ≫ pullback.fst (fiberwiseBasedLoopsProjection s hs)
              (SSet.const a : Δ[0] ⟶ _)) ≫ fiberwiseBasedLoopsPath s hs) := by
  obtain ⟨_, _, s, _, hs, triangles⟩ := exists_twistedArrowZeroSection z hz
  exact ⟨s, hs, rightFibrations_fiberwiseBasedLoopsProjection
    (rightFibrations_twistedArrowProjection X) s hs, triangles,
    fiberwiseBasedLoopsVertexFiberIso s hs, fiberwiseBasedLoopsVertexFiberIso_path s hs⟩

end LeanFormalizations.Quasicategories
