module

import LeanFormalizations.CategoryTheory.PresheafClassifierFactorization

open CategoryTheory MonoidalCategory MorphismProperty Opposite
open CartesianMonoidalCategory (lift snd)

namespace LeanFormalizations.Regression.PresheafClassifierFactorization

open LeanFormalizations.ClassifierFactorization

universe u v

/-- The exported construction uses the actual singleton map and product
projection for a presheaf map on an arbitrary small site. -/
example (A : Type u) [Category.{v} A] {X Y : Aᵒᵖ ⥤ Type (max u v)} (f : X ⟶ Y) :
    let c := Presheaf.classifier A
    let F := ClassifierFactorization.factorization c f
    F.i = lift (singleton c X) f ∧ F.p = snd (power c X) Y ∧
      Mono F.i ∧ (monomorphisms _).rlp F.p ∧ F.i ≫ F.p = f := by
  dsimp only
  let F := ClassifierFactorization.factorization (Presheaf.classifier A) f
  exact ⟨rfl, rfl, F.hi, F.hp, F.fac⟩

/-- On the one-object site, the construction factors the map that identifies
the two constant Boolean sections. -/
example :
    let A := Discrete PUnit.{1}
    let f := (Functor.const Aᵒᵖ).map (↾fun _ : Bool => PUnit.unit)
    ¬ Mono f ∧ Nonempty (MapFactorizationData (monomorphisms _) (monomorphisms _).rlp f) := by
  dsimp only
  let A := Discrete PUnit.{1}
  let f := (Functor.const Aᵒᵖ).map (↾fun _ : Bool => PUnit.unit)
  refine ⟨?_, ⟨ClassifierFactorization.factorization (Presheaf.classifier A) f⟩⟩
  intro h
  have injective := (mono_iff_injective _).1
    ((NatTrans.mono_iff_mono_app f).1 h (op ⟨PUnit.unit⟩))
  exact Bool.false_ne_true (injective (show f.app _ false = f.app _ true from rfl))

end LeanFormalizations.Regression.PresheafClassifierFactorization
