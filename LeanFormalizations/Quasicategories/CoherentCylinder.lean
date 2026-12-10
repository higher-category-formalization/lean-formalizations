module

public import LeanFormalizations.Quasicategories.CategoricalEquivalences

/-!
# The coherent interval cylinder

The Cartesian product with the walking coherent isomorphism gives a cylinder.
The first projection is a trivial fibration. Pairing with either endpoint gives
a section that passes the categorical-equivalence test.

The interval and cylinder follow Brendan Murphy's Joyal model construction
in `Shamrock-Frost/atoms-formal` at `e37fd87c8cbf74b8447e5bdc11080afe75447019`.
[Pinned construction](https://github.com/Shamrock-Frost/atoms-formal/blob/e37fd87c8cbf74b8447e5bdc11080afe75447019/Atoms/Homotopical/Simplicial/Joyal.lean#L15-L49)
· [Apache-2.0 license](https://github.com/Shamrock-Frost/atoms-formal/blob/e37fd87c8cbf74b8447e5bdc11080afe75447019/LICENSE)
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MorphismProperty
open MonoidalCategory Opposite
open CartesianMonoidalCategory (fst snd lift)
open scoped Simplicial

universe u

namespace SSet

/-- The coherent cylinder projection lifts against every simplicial monomorphism. -/
theorem coherentIso.rlp_cylinder_fst (A : SSet.{u}) :
    (monomorphisms SSet.{u}).rlp (fst A coherentIso.{u}) := by
  intro X Y i hi
  constructor
  intro f g sq
  have sq' : CommSq (f ≫ snd A coherentIso) i (terminal.from coherentIso) (terminal.from Y) :=
    ⟨terminal.hom_ext _ _⟩
  have := coherentIso.rlp_terminal_from i hi
  refine CommSq.HasLift.mk' ⟨lift g sq'.lift, ?_, CartesianMonoidalCategory.lift_fst _ _⟩
  apply CartesianMonoidalCategory.hom_ext
  · simpa using sq.w.symm
  · simp

/-- Inserting any vertex of the coherent interval gives a categorical equivalence. -/
theorem coherentIso.categoricalEquivalence_cylinder_endpoint (A : SSet.{u})
    (v : coherentIso.{u} _⦋0⦌) :
    categoricalEquivalences (lift (𝟙 A) (SSet.const v)) := by
  refine categoricalEquivalences.of_postcomp _ (fst A coherentIso)
    (categoricalEquivalence_of_rlp_monomorphisms (coherentIso.rlp_cylinder_fst A)) ?_
  rw [CartesianMonoidalCategory.lift_fst]
  exact categoricalEquivalences.id_mem A

/-- On vertices, the coherent interval contraction is Boolean conjunction.
The codiscrete nerve realizes this assignment on all simplices. -/
@[expose]
def coherentIso.sourceContraction : coherentIso.{u} ⊗ coherentIso.{u} ⟶ coherentIso.{u} :=
  (coherentIso.homEquivVertices _).symm fun s ↦
    if WalkingIso.equivBool (s.2.obj 0) then s.1.obj 0 else WalkingIso.zero

/-- The contraction starts at the constant source, ends at the identity, and fixes the source. -/
theorem coherentIso.sourceContraction_equations :
    (lift (𝟙 _) (SSet.const coherentIso.x₀) ≫ coherentIso.sourceContraction.{u} =
      SSet.const coherentIso.x₀) ∧
    (lift (𝟙 _) (SSet.const coherentIso.x₁) ≫ coherentIso.sourceContraction.{u} = 𝟙 _) ∧
    (lift (SSet.const coherentIso.x₀) (𝟙 _) ≫ coherentIso.sourceContraction.{u} =
      SSet.const coherentIso.x₀) := by
  refine ⟨?_, ?_, ?_⟩ <;> apply (coherentIso.homEquivVertices _).injective <;> funext v <;>
    rw [coherentIso.homEquivVertices_comp_apply, coherentIso.sourceContraction, Equiv.apply_symm_apply]
  · rfl
  · rfl
  · change (if WalkingIso.equivBool (v.obj 0) then WalkingIso.zero else WalkingIso.zero) =
      WalkingIso.zero
    split <;> rfl

example : coherentIso.homEquivVertices _ coherentIso.sourceContraction.{u}
      (coherentIso.x₁, coherentIso.x₀) = WalkingIso.zero ∧
    coherentIso.homEquivVertices _ coherentIso.sourceContraction.{u}
      (coherentIso.x₁, coherentIso.x₁) = WalkingIso.one := by
  simp only [coherentIso.sourceContraction, Equiv.apply_symm_apply]
  exact ⟨rfl, rfl⟩

-- The two endpoint sections of the walking-arrow cylinder are distinct.
example : lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const coherentIso.x₀) ≠
    lift (𝟙 (Δ[1] : SSet.{u})) (SSet.const coherentIso.x₁) := by
  intro h
  have hv := congrArg (fun f ↦ f ≫ snd (Δ[1] : SSet.{u}) coherentIso) h
  rw [CartesianMonoidalCategory.lift_snd, CartesianMonoidalCategory.lift_snd] at hv
  have h₀ := ConcreteCategory.congr_hom (NatTrans.congr_app hv (op ⦋0⦌))
    (SSet.stdSimplex.obj₀Equiv.symm 0)
  change coherentIso.x₀ = coherentIso.x₁ at h₀
  exact Bool.false_ne_true (congrArg (fun v : coherentIso.{u} _⦋0⦌ ↦
    WalkingIso.equivBool (v.obj 0)) h₀)

end SSet
