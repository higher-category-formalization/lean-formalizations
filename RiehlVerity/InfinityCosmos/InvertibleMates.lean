module

public import RiehlVerity.InfinityCosmos.CosmologicalAdjunctionCreation
public import Mathlib.CategoryTheory.Bicategory.Adjunction.Mate
public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.Category.Preorder
public import Mathlib.Order.Fin.Basic

/-!
# Invertibility of mates and transport of left adjoints

[Elements B.3.7–8](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=442), pp. 428–429.
We use Mathlib's [mate and conjugate equivalences](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Adjunction/Mate.lean#L146-L166)
by Yuma Mizuno and Joël Riou (copyright 2025 Yuma Mizuno) and
[adjointification](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Adjunction/Basic.lean#L275-L291)
by Yuma Mizuno and Fernando Chu (copyright 2023 Yuma Mizuno),
under Apache-2.0 (see `LICENSES/Mathlib-Apache-2.0.txt`).
-/

@[expose] public section

open CategoryTheory Bicategory

universe u v w

namespace LeanFormalizations.InfinityCosmos.InvertibleMates

open HomotopyTwoCategory

variable {M : Type u} [Bicategory.{w,v} M] {A A' B B' : M}
  {f : B ⟶ A} {g : A ⟶ B} {f' : B' ⟶ A'} {g' : A' ⟶ B'}
  {k : B ⟶ B'} {h : A ⟶ A'}
  (a : Bicategory.Adjunction f g) (b : Bicategory.Adjunction f' g')
  (α : k ≫ f' ⟶ f ≫ h)

/-- B.3.7, vertical adjoint equivalences. The isomorphism assumptions
refer to the units and counits of the specified adjunctions. -/
theorem vertical [IsIso a.unit] [IsIso a.counit] [IsIso b.unit] [IsIso b.counit] :
    IsIso (Bicategory.mateEquiv a b α) ↔ IsIso α := by
  constructor
  · intro H
    have hβ : IsIso ((Bicategory.mateEquiv a b).symm (Bicategory.mateEquiv a b α)) := by
      rw [Bicategory.mateEquiv_symm_apply, Bicategory.Adjunction.homEquiv₂_symm_apply,
        Bicategory.Adjunction.homEquiv₁_symm_apply]
      infer_instance
    rwa [Equiv.symm_apply_apply] at hβ
  · intro H
    rw [Bicategory.mateEquiv_apply, Bicategory.Adjunction.homEquiv₁_apply,
      Bicategory.Adjunction.homEquiv₂_apply]
    infer_instance

/-- The counit is the mate of the identity of the left adjoint,
with unitors retained on the two boundaries. -/
theorem counit_of_identity :
    Bicategory.mateEquiv (g := f) (h := 𝟙 A) a (Bicategory.Adjunction.id A)
      (𝟙 (f ≫ 𝟙 A)) = a.counit ≫ (λ_ (𝟙 A)).inv := by
  rw [Bicategory.mateEquiv_apply']
  dsimp only [Bicategory.Adjunction.id]
  bicategory

/-- The same counit has the identity of the right adjoint as its mate
when the two vertical adjunctions are exchanged. -/
theorem identity_of_counit :
    Bicategory.mateEquiv (g := g) (h := 𝟙 A) (Bicategory.Adjunction.id A) a
      (a.counit ≫ (λ_ (𝟙 A)).inv) = 𝟙 (𝟙 A ≫ g) := by
  rw [← Equiv.eq_symm_apply, Bicategory.mateEquiv_symm_apply']
  dsimp only [Bicategory.Adjunction.id]
  bicategory

variable {l : B' ⟶ B} {j : A' ⟶ A}
  (η : 𝟙 B ≅ k ≫ l) (ε : l ≫ k ≅ 𝟙 B')
  (η' : 𝟙 A ≅ h ≫ j) (ε' : j ≫ h ≅ 𝟙 A')

include η ε η' ε'

/-- B.3.7, horizontal equivalences. The given inverse data need not satisfy
triangle equations. Apply the vertical criterion after rotating the square. -/
theorem horizontal : IsIso (Bicategory.mateEquiv a b α) ↔ IsIso α := by
  let c := Bicategory.Equivalence.mkOfAdjointifyCounit ε.symm η.symm
  let d := Bicategory.Equivalence.mkOfAdjointifyCounit ε'.symm η'.symm
  let β := (Bicategory.mateEquiv c.adj d.adj).symm α
  have H : Bicategory.mateEquiv c.adj d.adj β = α := Equiv.apply_symm_apply _ _
  have : IsIso c.adj.unit := Iso.isIso_hom c.unit
  have : IsIso c.adj.counit := Iso.isIso_hom c.counit
  have : IsIso d.adj.unit := Iso.isIso_hom d.unit
  have : IsIso d.adj.counit := Iso.isIso_hom d.counit
  have hβ := vertical c.adj d.adj β
  rw [H] at hβ
  refine Iff.trans ?_ hβ.symm
  erw [← H, Bicategory.iterated_mateEquiv_conjugateEquiv]
  constructor
  · intro hi
    have : IsIso (Bicategory.conjugateEquiv (c.adj.comp a) (b.comp d.adj) β) := hi
    exact Bicategory.conjugateEquiv_of_iso (c.adj.comp a) (b.comp d.adj) β
  · intro hi
    infer_instance

/-- B.3.8. Right adjoints exist simultaneously and the actual comparison
is invertible for every choice of the two adjunctions. -/
theorem invariant (e : k ≫ f' ≅ f ≫ h) :
    (Bicategory.IsLeftAdjoint f ↔ Bicategory.IsLeftAdjoint f') ∧
    ∀ {r : A ⟶ B} {r' : A' ⟶ B'} (d : Bicategory.Adjunction f r)
      (d' : Bicategory.Adjunction f' r'), IsIso (Bicategory.mateEquiv d d' e.hom) := by
  refine ⟨⟨?_, ?_⟩, fun d d' ↦ (horizontal d d' e.hom η ε η' ε').mpr inferInstance⟩
  · intro hf
    let c := Bicategory.Equivalence.mkOfAdjointifyCounit ε.symm η.symm
    let d := Bicategory.Equivalence.mkOfAdjointifyCounit η' ε'
    let i : f' ≅ l ≫ f ≫ h :=
      (λ_ f').symm ≪≫ ε.symm ▷ᵢ f' ≪≫ (α_ l k f') ≪≫ l ◁ᵢ e
    exact Bicategory.IsLeftAdjoint.mk (transportLeftAdjoint
      (c.adj.comp ((Bicategory.Adjunction.ofIsLeftAdjoint f).comp d.adj)) i)
  · intro hf'
    let c := Bicategory.Equivalence.mkOfAdjointifyCounit η ε
    let d := Bicategory.Equivalence.mkOfAdjointifyCounit ε'.symm η'.symm
    let i : f ≅ (k ≫ f') ≫ j :=
      (ρ_ f).symm ≪≫ f ◁ᵢ η' ≪≫ (α_ f h j).symm ≪≫ e.symm ▷ᵢ j
    exact Bicategory.IsLeftAdjoint.mk (transportLeftAdjoint
      ((c.adj.comp (Bicategory.Adjunction.ofIsLeftAdjoint f')).comp d.adj) i)

omit η ε η' ε' in
/-- B.3.7. Even a literal identity on the common composite can have
a noninvertible mate. Use the constant bottom and top of a three-point chain. -/
theorem identity_counterexample :
    ∃ (I : Cat.{0,0}) (F G : I ⟶ I) (b : Bicategory.Adjunction F G),
      ¬ IsIso (Bicategory.mateEquiv (g := 𝟙 I) (h := F) (Bicategory.Adjunction.id I)
        b (𝟙 (𝟙 I ≫ F))) := by
  let I := Cat.of (Fin 3)
  let F : I ⟶ I := ((Functor.const _).obj (0 : Fin 3)).toCatHom
  let G : I ⟶ I := ((Functor.const _).obj (2 : Fin 3)).toCatHom
  let bot (x : Fin 3) : (0 : Fin 3) ⟶ x := homOfLE (Fin.zero_le x)
  let top (x : Fin 3) : x ⟶ (2 : Fin 3) := homOfLE (Fin.le_last x)
  have thin (x y : Fin 3) (s t : x ⟶ y) : s = t := Subsingleton.elim _ _
  let c : Bicategory.Adjunction F G :=
    { unit := ⟨{ app := top
                 naturality := by intro x y m; exact thin x 2 _ _ }⟩
      counit := ⟨{ app := bot
                   naturality := by intro x y m; exact thin 0 y _ _ }⟩
      left_triangle := by apply Cat.Hom₂.ext; ext x; exact thin 0 0 _ _
      right_triangle := by apply Cat.Hom₂.ext; ext x; exact thin 2 2 _ _ }
  refine ⟨I, F, G, c, ?_⟩
  intro H
  have back : (2 : Fin 3) ⟶ (0 : Fin 3) :=
    (inv (Bicategory.mateEquiv (g := 𝟙 I) (h := F) (Bicategory.Adjunction.id I)
      c (𝟙 (𝟙 I ≫ F)))).toNatTrans.app (0 : Fin 3)
  exact (by decide : ¬ (2 : Fin 3) ≤ 0) (leOfHom back)

end LeanFormalizations.InfinityCosmos.InvertibleMates
