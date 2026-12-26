module

public import LeanFormalizations.InfinityCosmos.WalkingSquiggleAction
public import LeanFormalizations.Quasicategories.RightMappingComparison

/-!
# The simplicial category of the walking adjunction

Riehl–Verity, *Homotopy coherent adjunctions and the formal theory of monads*,
Definitions 3.1.2–3 and 3.1.8. The objects and the simplices of the four homs
are lifted together to a common universe for small simplicial categories.
-/

@[expose] public section

open CategoryTheory EnrichedCategory MonoidalCategory Opposite
open scoped Simplicial

universe u

namespace LeanFormalizations.WalkingAdjunction

open Quasicategories.RightMappingComparison

noncomputable section

/-- The simplicial set of squiggles from `s` to `t`, written with `t` first. -/
def hom (s t : Sign) : SSet.{u} where
  obj d := ULift.{u} (Arrow d.unop.len s t)
  map f := TypeCat.ofHom fun a ↦ ⟨a.down.act f.unop⟩
  map_id _ := by
    apply ConcreteCategory.hom_ext
    intro a
    exact congrArg ULift.up a.down.act_id
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro a
    exact congrArg ULift.up (a.down.act_comp f.unop g.unop).symm

/-- The single-letter word in every degree. -/
def unit (s : Sign) : 𝟙_ SSet.{u} ⟶ hom s s where
  app d := TypeCat.ofHom fun _ ↦ ⟨Arrow.identity d.unop.len s⟩
  naturality _ _ f := by
    apply ConcreteCategory.hom_ext
    intro _
    exact congrArg ULift.up (Arrow.identity_act f.unop s).symm

/-- Compose with the common endpoint counted once. -/
def composition (r s t : Sign) : hom.{u} r s ⊗ hom s t ⟶ hom r t where
  app _ := TypeCat.ofHom fun ab ↦ ⟨ab.1.down.comp ab.2.down⟩
  naturality _ _ f := by
    apply ConcreteCategory.hom_ext
    intro ab
    exact congrArg ULift.up (Arrow.comp_act ab.1.down ab.2.down f.unop).symm

/-- The walking adjunction as a small simplicial category. -/
def Adj : SCat.{u} :=
  @EnrichedCat.of SSet.{u} _ _ (ULift.{u} Sign)
    { Hom := fun s t ↦ hom s.down t.down
      id := fun s ↦ unit s.down
      comp := fun r s t ↦ composition r.down s.down t.down
      id_comp := by
        intro s t
        apply NatTrans.ext
        funext d
        apply ConcreteCategory.hom_ext
        intro a
        exact congrArg ULift.up (Arrow.id_comp a.down)
      comp_id := by
        intro s t
        apply NatTrans.ext
        funext d
        apply ConcreteCategory.hom_ext
        intro a
        exact congrArg ULift.up (Arrow.comp_id a.down)
      assoc := by
        intro r s t v
        apply NatTrans.ext
        funext d
        apply ConcreteCategory.hom_ext
        intro abc
        exact congrArg ULift.up (Arrow.assoc abc.1.down abc.2.1.down abc.2.2.down) }

/-- The object type is precisely the two signs. -/
def objects : Adj.{u} ≃ Sign := Equiv.ulift

/-- All and only the strict words with the specified endpoints. -/
def arrows (s t : Adj.{u}) (n : ℕ) :
    ((s ⟶[SSet.{u}] t) _⦋n⦌) ≃ Arrow n (objects s) (objects t) := Equiv.ulift

variable {m n : ℕ} {r s t : Adj.{u}}

/-- Decode the simplicial operator on the bundled hom. -/
theorem arrows_map (f : ⦋m⦌ ⟶ ⦋n⦌) (a : (s ⟶[SSet.{u}] t) _⦋n⦌) :
    arrows s t m ((s ⟶[SSet.{u}] t).map f.op a) = (arrows s t n a).act f := rfl

theorem word_map (f : ⦋m⦌ ⟶ ⦋n⦌) (a : (s ⟶[SSet.{u}] t) _⦋n⦌) :
    (arrows s t m ((s ⟶[SSet.{u}] t).map f.op a)).word =
      PairReduction.reduce ((arrows s t n a).word.map (Interval.cut f)) :=
  Arrow.word_act _ f

theorem arrows_id (s : Adj.{u}) (n : ℕ) :
    arrows s s n ((eId SSet.{u} s).app (op ⦋n⦌) PUnit.unit) =
      Arrow.identity n (objects s) := rfl

theorem arrows_comp (a : (r ⟶[SSet.{u}] s) _⦋n⦌) (b : (s ⟶[SSet.{u}] t) _⦋n⦌) :
    arrows r t n ((eComp SSet.{u} r s t).app (op ⦋n⦌) (a, b)) =
      (arrows r s n a).comp (arrows s t n b) := rfl

theorem word_comp (a : (r ⟶[SSet.{u}] s) _⦋n⦌) (b : (s ⟶[SSet.{u}] t) _⦋n⦌) :
    (arrows r t n ((eComp SSet.{u} r s t).app (op ⦋n⦌) (a, b))).word =
      (arrows s t n b).word.dropLast ++ (arrows r s n a).word :=
  Arrow.word_comp _ _

end

end LeanFormalizations.WalkingAdjunction
