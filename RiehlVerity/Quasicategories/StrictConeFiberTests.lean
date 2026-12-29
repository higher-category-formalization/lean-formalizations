module

import RiehlVerity.Quasicategories.StrictConeFiber

/-!
# The strict fiber and the slice at two extremes
-/

open CategoryTheory Limits Opposite SSet MonoidalClosed CartesianMonoidalCategory
open scoped MonoidalCategory Simplicial

universe u

namespace LeanFormalizations.Quasicategories.StrictConeFiberTests

open StrictConeFiber

variable {J A : SSet.{u}} (d : J ⟶ A)

/-- In any simplicial degree, use the pullback for the actual native restriction. -/
theorem native [A.Quasicategory] (n : ℕ) :
    let Q : QCat := ⟨A, inferInstance⟩
    let i := simplicialJoinInr (Δ[0] : SSet.{u}) J
    let r := (quasicategoryInfinityCosmos.cotensor (simplicialJoin Δ[0] J) Q).restrict
      (quasicategoryInfinityCosmos.cotensor J Q) i
    Nonempty ((Limits.pullback r.hom (curry (fst J Δ[0] ≫ d))) _⦋n⦌ ≃
      { f : simplicialJoin Δ[0] J ⊗ Δ[n] ⟶ A // i ▷ Δ[n] ≫ f = fst J Δ[n] ≫ d }) := by
  intro Q i r
  have w : r.hom = (pre i).app A := restriction Q
  rw [w]
  exact ⟨SSet.yonedaEquiv.symm.trans (family d Δ[n])⟩

theorem faces (p : (Δ[2] : SSet.{u}) ⟶ fiber d) (k : Fin 3) :
    (family d Δ[1] (stdSimplex.δ k ≫ p)).val =
      simplicialJoin Δ[0] J ◁ stdSimplex.δ k ≫ (family d Δ[2] p).val :=
  family_pre _ _ _

/-- The exercise cannot assert failure for every diagram. -/
theorem terminal (h : IsTerminal A) : Nonempty (fiber d ≅ leftJoinExtensions d) := by
  let t : IsTerminal (fiber d) := IsTerminal.ofUniqueHom
    (fun T ↦ (family d T).symm ⟨h.from _, h.hom_ext _ _⟩)
    (fun T f ↦ (family d T).injective (Subtype.ext (h.hom_ext _ _)))
  let e := leftJoinExtensionsSimplexEquiv d ⦋0⦌
  let v := e.symm ⟨h.from _, h.hom_ext _ _⟩
  let s : IsTerminal (leftJoinExtensions d) := by
    refine IsTerminal.ofUniqueHom (fun _ ↦ SSet.const v) ?_
    intro X f
    apply NatTrans.ext
    funext n
    apply ConcreteCategory.hom_ext
    intro x
    exact (leftJoinExtensionsSimplexEquiv d n.unop).injective (Subtype.ext (h.hom_ext _ _))
  exact ⟨t.uniqueUpToIso s⟩

theorem noEdgeBijection :
    ∃ (Q : QCat.{0}) (p : Δ[0] ⟶ Q.obj),
      ¬ Nonempty ((fiber p) _⦋1⦌ ≃ (leftJoinExtensions p) _⦋1⦌) := by
  obtain ⟨X, h, p, _, _, f, g, _⟩ := counterexample
  refine ⟨⟨X, h⟩, p, ?_⟩
  rintro ⟨e⟩
  exact (by decide : (64 : ℕ) ≠ 32) (f.symm.trans ((Nat.card_congr e).trans g))

end LeanFormalizations.Quasicategories.StrictConeFiberTests
