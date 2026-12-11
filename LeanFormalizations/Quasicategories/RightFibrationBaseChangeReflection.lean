module

public import LeanFormalizations.Quasicategories.TrivialVertexFiberCriterion

/-!
# Trivial Kan lifting after vertex-surjective base change

For a right fibration, all-monomorphism lifting on the pullback along
a vertex-surjective map forces the same lifting property on the original
map. The strict fiber at a lift of each vertex is canonically
isomorphic to the original strict fiber.

This is the right-fibration reflection used in the
[HTT Proposition 2.4.1.7 proof](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec4-cartfib.tex#L115-L132).
-/

public section

open CategoryTheory Limits MorphismProperty
open scoped Simplicial

namespace LeanFormalizations.Quasicategories

open SSet

universe u

/-- Trivial Kan lifting for a right fibration is reflected by base change
along a map surjective on vertices. -/
theorem rlp_monomorphisms_of_rightFibrations_of_surjective_vertex_base_change
    {X Y Z P : SSet.{u}} {p : X ⟶ Y} {f : Z ⟶ Y} {a : P ⟶ X} {p' : P ⟶ Z}
    (pb : IsPullback a p' p f) (hp : rightFibrations p)
    (hSurj : Function.Surjective (f.app (Opposite.op ⦋0⦌)))
    (h : (monomorphisms SSet.{u}).rlp p') : (monomorphisms SSet.{u}).rlp p := by
  apply rlp_monomorphisms_of_rightFibrations_of_trivial_vertexFibers p hp
  intro v
  obtain ⟨x, hx⟩ := hSurj (SSet.yonedaEquiv v)
  let w : (Δ[0] : SSet.{u}) ⟶ Z := SSet.yonedaEquiv.symm x
  have hw : w ≫ f = v := by
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, show SSet.yonedaEquiv w = x from Equiv.apply_symm_apply _ _, hx]
  rw [← hw]
  have hP := (IsPullback.of_hasPullback p' w).flip
  have hLift := (monomorphisms SSet.{u}).rlp.of_isPullback hP.flip h
  have hFiber := (hP.paste_vert pb.flip).flip
  let i := hFiber.isoPullback
  let q : (Δ[0] : SSet.{u}) ⟶ ⊤_ SSet.{u} := terminal.from _
  let : IsIso q := isIso_of_isTerminal stdSimplex.isTerminalObj₀ terminalIsTerminal q
  let comparison :
      Arrow.mk (pullback.snd p' w) ≅ Arrow.mk (terminal.from (pullback p (w ≫ f))) :=
    Arrow.isoMk i (asIso q) (terminalIsTerminal.hom_ext _ _)
  exact ((monomorphisms SSet.{u}).rlp.arrow_mk_iso_iff comparison).1 hLift

end LeanFormalizations.Quasicategories
