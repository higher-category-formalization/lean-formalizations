module

public import LeanFormalizations.Quasicategories.HomMonicCofibrations
public import Mathlib.CategoryTheory.SingleObj

/-!
# A homwise monic non-cofibration

The converse to [HTT A.3.2.5](https://www.math.ias.edu/~lurie/papers/HTT.pdf#page=879)
fails even with a bijection on objects. The quotient from lengths to the truth
value of being nonzero is surjective. Its nonidentity idempotent has no
idempotent lift. Encoding this quotient in the cofree probes makes it
injective against the actual enriched generators, not just surjective on Homs.
-/

public section

open CategoryTheory EnrichedCategory MonoidalCategory MorphismProperty Opposite SSet
open scoped Simplicial

namespace LeanFormalizations.Quasicategories.HomCofibrationObstruction

open RightMappingComparison CofreeHomProbe SimplicialCategoryGenerators
attribute [local instance] enrichedFunctorCategory
noncomputable section
set_option backward.isDefEq.respectTransparency false

/-- One object with an absorbing nonidentity idempotent. -/
inductive FlagObj | star

instance : Category FlagObj where
  Hom _ _ := Bool
  id _ := false
  comp f g := f || g
  id_comp := by intros; rfl
  comp_id := by intro _ _ f; cases f <;> rfl
  assoc := by intro _ _ _ _ f g h; cases f <;> rfl

/-- Cofree enriched endomorphisms with lengths as the coefficients. -/
@[expose] def lengths : SCat.{0} := category (V := fun _ ↦ SingleObj (Multiplicative ℕ)) (fun (_ : Unit) _ ↦ SingleObj.star _)

/-- Cofree enriched endomorphisms with the idempotent coefficient. -/
@[expose] def flags : SCat.{0} := category (V := fun _ ↦ FlagObj) (fun (_ : Unit) _ ↦ FlagObj.star)

private def positive : ℕ → Bool | 0 => false | _ + 1 => true

private theorem positive_comp (a b : ℕ) : positive (b + a) = (positive a || positive b) := by
  cases a <;> cases b <;> simp [positive]

/-- The coefficientwise quotient. Every positive length maps to `true`. -/
def quotient : lengths ⟶ flags where
  obj x := x
  map _ _ := probeMap (fun _ a ↦ positive a)
  map_id _ := rfl
  map_comp _ _ _ := by
    apply NatTrans.ext; funext d; apply ConcreteCategory.hom_ext; intro a; funext k θ
    exact positive_comp _ _

theorem quotient_generatingInjective : generatingCofibrations.rlp quotient := by
  apply (rlp_generatingCofibrations_iff _).2
  refine ⟨Function.surjective_id, fun _ _ ↦ probeMap_rlp _ (fun _ b ↦ ?_)⟩
  cases b with
  | false => exact ⟨(0 : ℕ), rfl⟩
  | true => exact ⟨(1 : ℕ), rfl⟩

/-- Even a section of the quotient, with no prescribed top restriction, is impossible. -/
theorem no_section (s : flags ⟶ lengths) : s ≫ quotient ≠ 𝟙 flags := by
  intro hs
  let d := op ⦋0⦌
  let e : (probe (fun _ ↦ Bool)).obj d := fun _ _ ↦ true
  let n : ℕ := (s.map () ()).app d e d (𝟙 d)
  have hn : n = n + n := congrArg (fun k : probe (fun _ ↦ Bool) ⊗ probe (fun _ ↦ Bool) ⟶ probe (fun _ ↦ ℕ) ↦
    k.app d (e,e) d (𝟙 d)) (s.map_comp () () ())
  have hzero : n = 0 := by omega
  have keep : positive n = true := congrArg (fun F : flags ⟶ flags ↦ (F.map () ()).app d e d (𝟙 d)) hs
  rw [hzero] at keep; cases keep

/-- The point includes the identity and no nonidentity endomorphism. -/
@[expose] def inclusion : pointShape ⟶ flags := atObject ()

theorem inclusion_hom_monic (x y : pointShape.{0}) : Mono (inclusion.map x y) := by
  apply (NatTrans.mono_iff_mono_app _).2
  intro d; apply (mono_iff_injective _).2
  intro a b _; exact Subsingleton.elim (α := PUnit) a b

/-- The original square against the quotient has no diagonal. -/
theorem inclusion_not_left : ¬ generatingCofibrations.rlp.llp inclusion := by
  intro h
  let t : pointShape ⟶ lengths := atObject ()
  let sq : CommSq t inclusion quotient (𝟙 flags) := ⟨(pointFunctorEquiv flags).injective rfl⟩
  obtain ⟨l⟩ := ((h quotient quotient_generatingInjective).sq_hasLift sq).exists_lift
  exact no_section l.l l.fac_right

/-- Local monicity together with bijectivity on objects does not suffice. -/
theorem strict_counterexample : Function.Bijective inclusion.obj ∧
    (∀ x y, Mono (inclusion.map x y)) ∧ ¬ generatingCofibrations.rlp.llp inclusion :=
  ⟨⟨fun a b _ ↦ Subsingleton.elim (α := PUnit) a b, fun ⟨⟩ ↦ ⟨PUnit.unit, rfl⟩⟩,
    inclusion_hom_monic, inclusion_not_left⟩

end
end LeanFormalizations.Quasicategories.HomCofibrationObstruction
