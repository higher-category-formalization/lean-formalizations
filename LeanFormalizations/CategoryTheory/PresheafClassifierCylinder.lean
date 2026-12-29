module

public import LeanFormalizations.CategoryTheory.PresheafProductCylinder
public import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
public import Mathlib.CategoryTheory.Topos.Sheaf

/-!
# The subobject classifier interval

Cisinski, *Higher Categories and Homotopical Algebra*, Example 2.4.10.
The canonical presheaf classifier of sieves has the empty and maximal
sieves as disjoint endpoints. Its product cylinder is exact.
-/

@[expose] public section

open CategoryTheory Limits MonoidalCategory Opposite

universe u v

namespace LeanFormalizations.PresheafCylinder.ClassifierCylinder

variable (A : Type u) [Category.{v} A]

/-- The terminal constant presheaf of singleton sets. -/
abbrev point : Aᵒᵖ ⥤ Type (max u v) := (Functor.const _).obj PUnit

/-- The constant endpoint of empty sieves in the canonical classifier. -/
def falsity : point A ⟶ Functor.sieves A where
  app X := ↾fun _ => (⊥ : Sieve X.unop)
  naturality _ _ _ := rfl

/-- The two endpoints in the actual presheaf subobject classifier. -/
def endpoint (b : Bool) : point A ⟶ (Presheaf.classifier A).Ω :=
  if b then Presheaf.truth A else falsity A

/-- The joint endpoint map into the canonical presheaf subobject classifier
is monic. The identity separates the empty sieve from the maximal sieve. -/
theorem mono_endpoints : Mono (coprod.desc (falsity A) (Presheaf.truth A)) := by
  apply (NatTrans.mono_iff_mono_app _).2
  intro a
  let F := (CategoryTheory.evaluation Aᵒᵖ (Type (max u v))).obj a
  let cmp := coprodComparison F (point A) (point A)
  let j := Types.binaryCoproductIso (PUnit : Type (max u v)) PUnit
  let k : PUnit.{(max u v) + 1} ⊕ PUnit.{(max u v) + 1} ⟶ Sieve a.unop :=
    ↾Sum.elim (fun _ => ⊥) (fun _ => ⊤)
  have bot_ne_top : (⊥ : Sieve a.unop) ≠ ⊤ := by
    intro h
    have ht : (⊤ : Sieve a.unop).arrows (𝟙 a.unop) := trivial
    have hb : (⊥ : Sieve a.unop).arrows (𝟙 a.unop) := h.symm ▸ ht
    exact hb
  have monoK : Mono k := (mono_iff_injective _).2 <| by
    apply Function.Injective.sumElim
    · intro x y _
      exact Subsingleton.elim x y
    · intro x y _
      exact Subsingleton.elim x y
    · intro _ _
      exact bot_ne_top
  have eq : cmp ≫ (coprod.desc (falsity A) (Presheaf.truth A)).app a = j.hom ≫ k := by
    apply coprod.hom_ext
    · rw [inl_coprodComparison_assoc]
      change (coprod.inl : point A ⟶ point A ⨿ point A).app a ≫ _ = _
      rw [← NatTrans.comp_app, coprod.inl_desc]
      change (↾Sum.inl ≫ k) = coprod.inl ≫ j.hom ≫ k
      simpa only [Category.assoc] using
        (congrArg (· ≫ k) (Types.binaryCoproductIso_inl_comp_hom PUnit PUnit)).symm
    · rw [inr_coprodComparison_assoc]
      change (coprod.inr : point A ⟶ point A ⨿ point A).app a ≫ _ = _
      rw [← NatTrans.comp_app, coprod.inr_desc]
      change (↾Sum.inr ≫ k) = coprod.inr ≫ j.hom ≫ k
      simpa only [Category.assoc] using
        (congrArg (· ≫ k) (Types.binaryCoproductIso_inr_comp_hom PUnit PUnit)).symm
  let : IsIso cmp := inferInstance
  have : Mono (cmp ≫ (coprod.desc (falsity A) (Presheaf.truth A)).app a) := by
    rw [eq]
    exact (mono_comp_iff_of_isIso j.hom k).2 monoK
  exact (mono_comp_iff_of_isIso cmp _).1 this

/-- The product with Mathlib's canonical presheaf subobject classifier, with
the false and true endpoints, is an exact cylinder. -/
theorem isExact :
    IsExactCylinder.{max u v} (tensorLeft (Presheaf.classifier A).Ω)
      (fun b => ProductCylinder.endpoint
        (Functor.isTerminalConst _ Types.isTerminalPUnit) (endpoint A b))
      (ProductCylinder.projection (Presheaf.classifier A).Ω) := by
  let : Mono (coprod.desc (endpoint A false) (endpoint A true)) := by
    exact mono_endpoints A
  exact ProductCylinder.isExact (Functor.isTerminalConst _ Types.isTerminalPUnit) (endpoint A)

end LeanFormalizations.PresheafCylinder.ClassifierCylinder
