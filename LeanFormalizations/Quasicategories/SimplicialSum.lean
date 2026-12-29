module

public import LeanFormalizations.Quasicategories.FilteredUniverse
import all LeanFormalizations.Quasicategories.FilteredUniverse

/-!
# Disjoint unions of Kan complexes with arbitrary index universe

Every horn lands in one summand since all its generating faces contain
the distinguished vertex. Use the coproduct of universe lifts so that
the index type can be larger than each summand.

Mathlib [horns](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/Horn.lean#L287-L329)
by Johan Commelin, Kim Morrison, Adam Topaz and Joël Riou (copyright (c)
2021 Kim Morrison). All rights reserved. Mathlib is licensed under Apache-2.0
(see `LICENSES/Mathlib-Apache-2.0.txt`). Original contributions are licensed under MIT OR Apache-2.0.
-/

@[expose] public section

open CategoryTheory Limits Opposite SSet
open scoped Simplicial

universe u v

namespace LeanFormalizations.Quasicategories.SimplicialSum

variable {I : Type u} (X : I → SSet.{v})

def total : SSet.{max u v} where
  obj d := Σ i, (X i).obj d
  map f := TypeCat.ofHom fun a ↦ ⟨a.1, (X a.1).map f a.2⟩
  map_id d := by
    apply ConcreteCategory.hom_ext
    rintro ⟨i, x⟩
    change (⟨i, (X i).map (𝟙 d) x⟩ : Σ i, (X i).obj d) = _
    rw [(X i).map_id]
    rfl
  map_comp {d e g} f h := by
    apply ConcreteCategory.hom_ext
    rintro ⟨i, x⟩
    change (⟨i, (X i).map (f ≫ h) x⟩ : Σ i, (X i).obj g) = _
    rw [(X i).map_comp]
    rfl

def incl (i : I) : uliftFunctor.{u, v}.obj (X i) ⟶ total X where
  app _ := TypeCat.ofHom fun x ↦ ⟨i, x.down⟩
  naturality _ _ _ := rfl

theorem injective (i : I) (d) : Function.Injective ((incl X i).app d) := by
  rintro ⟨x⟩ ⟨y⟩ h
  change (⟨i, x⟩ : Σ i, (X i).obj d) = ⟨i, y⟩ at h
  exact congrArg ULift.up (eq_of_heq (Sigma.mk.inj h).2)

def cocone : Cofan (fun i ↦ uliftFunctor.{u, v}.obj (X i)) :=
  Cofan.mk (total X) (incl X)

def isColimit : IsColimit (cocone X) := by
  refine Cofan.IsColimit.mk _ (fun s ↦ {
    app := fun d ↦ TypeCat.ofHom fun z ↦ (s.inj z.1).app d ⟨z.2⟩
    naturality := by
      intro d e f
      apply ConcreteCategory.hom_ext
      rintro ⟨i, x⟩
      exact NatTrans.naturality_apply (s.inj i) f ⟨x⟩ }) ?_ ?_
  · intro s i
    rfl
  · intro s f h
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    rintro ⟨i, x⟩
    exact ConcreteCategory.congr_hom (congr_app (h i) d) ⟨x⟩

private def apex {n : ℕ} (i : Fin (n + 2)) : (Λ[n + 1, i] : SSet.{v}) _⦋0⦌ :=
  ⟨stdSimplex.obj₀Equiv.symm i, (mem_horn_iff_notMem_range _ i).mpr (by
    obtain ⟨j, hj⟩ := exists_ne i
    exact ⟨j, hj, fun ⟨_, e⟩ ↦ hj e.symm⟩)⟩

theorem factor {n : ℕ} {i : Fin (n + 2)}
    (f : (Λ[n + 1, i] : SSet.{max u v}) ⟶ total X) :
    ∃ (a : I) (g : (Λ[n + 1, i] : SSet.{max u v}) ⟶ uliftFunctor.{u, v}.obj (X a)),
      f = g ≫ incl X a := by
  let a := (f.app _ (apex i)).1
  let T : SSet.{max u v} := (Functor.const _).obj (ULift.{v} I)
  let tag : total X ⟶ T := {
    app := fun _ ↦ TypeCat.ofHom fun z ↦ ULift.up z.1
    naturality := fun _ _ _ ↦ rfl }
  let c : (Λ[n + 1, i] : SSet.{max u v}) ⟶ T := {
    app := fun _ ↦ TypeCat.ofHom fun _ ↦ ULift.up a
    naturality := fun _ _ _ ↦ rfl }
  have he : f ≫ tag = c := by
    apply horn.hom_ext
    intro j hj
    obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq (Ne.symm hj)
    let θ := SimplexCategory.const ⦋0⦌ ⦋n⦌ k
    have ea : (Λ[n + 1, i] : SSet.{max u v}).map θ.op (horn.face i j hj) = apex i := by
      apply Subtype.ext
      apply stdSimplex.obj₀Equiv.injective
      exact hk
    have h := NatTrans.naturality_apply (f ≫ tag) θ.op (horn.face i j hj)
    rw [ea] at h
    exact h.symm
  have lift (d) (x : (Λ[n + 1, i] : SSet.{max u v}).obj d) :
      ∃ z, (incl X a).app d z = f.app d x := by
    have eq : (f.app d x).1 = a :=
      by
        have eq' := ConcreteCategory.congr_hom (congr_app he d) x
        exact congrArg (fun z : ULift.{v} I ↦ z.down) eq'
    generalize f.app d x = y at eq ⊢
    rcases y with ⟨b, y⟩
    change b = a at eq
    subst b
    exact ⟨⟨y⟩, rfl⟩
  choose g hg using lift
  refine ⟨a, { app := fun d ↦ TypeCat.ofHom (g d), naturality := ?_ }, ?_⟩
  · intro d e θ
    apply ConcreteCategory.hom_ext
    intro x
    apply injective X a e
    exact (hg _ _).trans (((NatTrans.naturality_apply f θ x).trans
      (congrArg ((total X).map θ) (hg d x).symm)).trans
        (NatTrans.naturality_apply (incl X a) θ (g d x)).symm)
  · apply NatTrans.ext
    funext d
    exact ConcreteCategory.hom_ext _ _ fun x ↦ (hg d x).symm

theorem kan (h : ∀ i, (X i).KanComplex) : (total X).KanComplex := by
  apply (kanComplex_iff_hornFilling _).mpr
  intro n i f
  obtain ⟨a, g, rfl⟩ := factor X f
  have := h a
  obtain ⟨l, hl⟩ := KanComplex.hornFilling g
  exact ⟨l ≫ incl X a, by rw [hl, Category.assoc]⟩

variable (A : ∀ i, (X i).Subcomplex)

def selected : (total X).Subcomplex where
  obj d := { z | z.2 ∈ (A z.1).obj d }
  map f z h := (A z.1).map f h

def selectedIso : (selected X A : SSet) ≅ total (fun i ↦ (A i : SSet)) :=
  NatIso.ofComponents (fun d ↦ Equiv.toIso {
    toFun := fun z ↦ ⟨z.val.1, ⟨z.val.2, z.property⟩⟩
    invFun := fun z ↦ ⟨⟨z.1, z.2.val⟩, z.2.property⟩
    left_inv := fun _ ↦ rfl
    right_inv := fun _ ↦ rfl }) (by intros; rfl)

open SSet.modelCategoryQuillen HomotopicalAlgebra in
theorem kan_selected (h : ∀ i, KanComplex (A i : SSet)) :
    KanComplex (selected X A : SSet) := by
  have := kan (fun i ↦ (A i : SSet)) h
  exact isFibrant_of_fibration (selectedIso X A).hom

end LeanFormalizations.Quasicategories.SimplicialSum
