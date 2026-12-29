module

public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Changing one component of a coproduct

The square on the two injection legs at `t` is a pushout when all other components of
the comparison are isomorphisms. Their inverses determine all other legs of a test cocone.
There is no assumption that pushouts exist in the ambient category.
-/

@[expose] public section
open CategoryTheory Limits
namespace LeanFormalizations.CoproductSwitch
universe w v u
variable {C : Type u} [Category.{v} C] {I : Type w} {A B : Discrete I ⥤ C}
    (τ : A ⟶ B) (t : Discrete I) (other : ∀ i, i ≠ t → IsIso (τ.app i))

include other

/-- Extend a test map separately at each leg. The distinguished leg is prescribed;
away from it the equation has a unique solution because the component is invertible. -/
private theorem leg_solution {c : Cocone A} {Z : C} (a : c.pt ⟶ Z) (b : B.obj t ⟶ Z)
    (comm : τ.app t ≫ b = c.ι.app t ≫ a) (i : Discrete I) :
    ∃! h : B.obj i ⟶ Z, τ.app i ≫ h = c.ι.app i ≫ a ∧
      ∀ e : i = t, h = eqToHom (congrArg B.obj e) ≫ b := by
  classical
  by_cases e : i = t
  · subst i
    exact ⟨b, ⟨comm, fun _ ↦ (Category.id_comp _).symm⟩,
      fun h hh ↦ (hh.2 rfl).trans (Category.id_comp _)⟩
  · let _ := other i e
    refine ⟨inv (τ.app i) ≫ c.ι.app i ≫ a, ⟨by simp, fun h ↦ (e h).elim⟩, fun h hh ↦ ?_⟩
    apply (cancel_epi (τ.app i)).mp
    simpa using hh.1

/-- One changed summand in two independently chosen colimit cocones. The induced map
is specified by its composites with the original injection legs. -/
theorem singlePushout {c : Cocone A} {d : Cocone B} (hc : IsColimit c) (hd : IsColimit d)
    (m : c.pt ⟶ d.pt) (leg : ∀ i, c.ι.app i ≫ m = τ.app i ≫ d.ι.app i) :
    IsPushout (τ.app t) (c.ι.app t) (d.ι.app t) m := by
  classical
  refine IsPushout.of_isColimit' ⟨(leg t).symm⟩ ?_
  refine PushoutCocone.IsColimit.mk _ ?_ ?_ ?_ ?_
  · intro s
    exact hd.desc ⟨s.pt, Discrete.natTrans fun i ↦
      (leg_solution τ t other s.inr s.inl s.condition i).exists.choose⟩
  · intro s
    exact (hd.fac _ t).trans (((leg_solution τ t other s.inr s.inl s.condition t).exists.choose_spec.2 rfl).trans
      (Category.id_comp _))
  · intro s
    apply hc.hom_ext
    intro i
    rw [← Category.assoc, leg, Category.assoc, hd.fac]
    exact (leg_solution τ t other s.inr s.inl s.condition i).exists.choose_spec.1
  · intro s f h₁ h₂
    apply hd.hom_ext
    intro i
    rw [hd.fac]
    apply (leg_solution τ t other s.inr s.inl s.condition i).unique _
      (leg_solution τ t other s.inr s.inl s.condition i).exists.choose_spec
    refine ⟨?_,?_⟩
    · rw [← Category.assoc, ← leg, Category.assoc, h₂]
    · rintro rfl; simpa using h₁

/-- The canonical `colimMap` version for consumers with chosen colimits of the two diagrams. -/
theorem singlePushout_colimMap [HasColimit A] [HasColimit B] :
    IsPushout (τ.app t) (colimit.ι A t) (colimit.ι B t) (colimMap τ) :=
  singlePushout τ t other (colimit.isColimit A) (colimit.isColimit B) _ (ι_colimMap τ)

end LeanFormalizations.CoproductSwitch
