import LeanFormalizations.Quasicategories.CofinalProducts
import LeanFormalizations.Quasicategories.Isofibrations

open CategoryTheory Limits MonoidalCategory Opposite
open scoped Simplicial
open SSet

universe u

namespace LeanFormalizations.Quasicategories

-- The same nonterminal, non-quasicategory factor works in either position.
-- The two cofaces select different endpoints: δ₁ picks 0, while δ₀ picks 1.
example :
    let K := (Λ[2, 1] : SSet.{u})
    let a := stdSimplex.{u}.δ (1 : Fin 2)
    let b := stdSimplex.{u}.δ (0 : Fin 2)
    leftAnodyneExtensions (K ◁ a) ∧ leftAnodyneExtensions (a ▷ K) ∧
      rightAnodyneExtensions (K ◁ b) ∧ rightAnodyneExtensions (b ▷ K) ∧
      IsRightCofinal (K ◁ b) := by
  intro K a b
  exact ⟨leftAnodyneExtensions.whiskerLeft leftAnodyneExtensions_initialEndpoint K,
    leftAnodyneExtensions.whiskerRight leftAnodyneExtensions_initialEndpoint K,
    rightAnodyneExtensions.whiskerLeft rightAnodyneExtensions_terminalEndpoint K,
    rightAnodyneExtensions.whiskerRight rightAnodyneExtensions_terminalEndpoint K,
    isRightCofinal_terminalEndpoint.whiskerLeft K⟩

-- On the identity edge, the unchanged coordinate is the edge itself; the
-- other is the constant edge at the selected endpoint. Swapping vertices fails.
example :
    let K := (Δ[1] : SSet.{0})
    let e : K _⦋1⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)
    let t : (Δ[0] : SSet.{0}) _⦋1⦌ := stdSimplex.objEquiv.symm (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0)
    let a := (K ◁ stdSimplex.{0}.δ (1 : Fin 2)).app (op ⦋1⦌) (e, t)
    let b := (stdSimplex.{0}.δ (0 : Fin 2) ▷ K).app (op ⦋1⦌) (t, e)
    a.1 = e ∧ b.2 = e ∧ a.2 1 = 0 ∧ b.1 0 = 1 ∧ a.2 ≠ b.1 := by
  intro K e t a b
  exact ⟨rfl, rfl, rfl, rfl, fun h ↦ (by decide : (0 : Fin 2) ≠ 1)
    (congrArg (fun z : (Δ[1] : SSet.{0}) _⦋1⦌ ↦ z 0) h)⟩

-- Cofinality does not require the input map to be mono: the projection of
-- the walking isomorphism identifies its two different vertices, as in the
-- nonmonicity witness in `CategoricalAnodyneRestriction`.
example :
    let p := terminal.from coherentIso.{0}
    ¬ Mono p ∧ IsRightCofinal ((Λ[2, 1] : SSet.{0}) ◁ p) := by
  intro p
  refine ⟨?_, (isRightCofinal_of_rlp_monomorphisms coherentIso.rlp_terminal_from).whiskerLeft _⟩
  intro hm
  have h : SSet.yonedaEquiv.symm coherentIso.x₀.{0} = SSet.yonedaEquiv.symm coherentIso.x₁ :=
    (cancel_mono p).1 (terminal.hom_ext _ _)
  exact Bool.false_ne_true (congrArg (fun v : coherentIso.{0} _⦋0⦌ ↦ WalkingIso.equivBool (v.obj 0))
    (SSet.yonedaEquiv.symm.injective h))

-- No point of the fixed factor is needed, including for a nonidentity input.
example : IsRightCofinal ((⊥_ SSet.{u}) ◁ stdSimplex.{u}.δ (0 : Fin 2)) :=
  isRightCofinal_terminalEndpoint.whiskerLeft _

#print axioms isPullback_whiskerLeft_snd
#print axioms hasLiftingProperty_whiskerLeft
#print axioms leftAnodyneExtensions.whiskerLeft
#print axioms leftAnodyneExtensions.whiskerRight
#print axioms rightAnodyneExtensions.whiskerLeft
#print axioms rightAnodyneExtensions.whiskerRight
#print axioms IsRightCofinal.whiskerLeft

end LeanFormalizations.Quasicategories
