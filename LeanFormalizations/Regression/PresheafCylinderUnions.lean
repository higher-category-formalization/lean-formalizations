import LeanFormalizations

open CategoryTheory Limits

namespace LeanFormalizations.PresheafCylinder

private def j : (PUnit : Type) ⟶ (Bool : Type) := TypeCat.ofHom fun _ ↦ true

private def cylinderMap : (Fin 3 × PUnit : Type) ⟶ (Fin 3 × Bool : Type) :=
  TypeCat.ofHom fun x ↦ (x.1, true)

private def endpointA (n : Fin 3) : (PUnit : Type) ⟶ (Fin 3 × PUnit : Type) :=
  TypeCat.ofHom fun x ↦ (n, x)

private def endpointB (n : Fin 3) : (Bool : Type) ⟶ (Fin 3 × Bool : Type) :=
  TypeCat.ofHom fun x ↦ (n, x)

private theorem endpointPullback (n : Fin 3) :
    IsPullback (endpointA n) j cylinderMap (endpointB n) := by
  refine (Types.isPullback_iff _ _ _ _).2 ⟨rfl, fun _ _ _ ↦ Subsingleton.elim _ _, ?_⟩
  intro x y h
  change (x.1, true) = (n, y) at h
  exact ⟨PUnit.unit, Prod.ext (congrArg Prod.fst h).symm (Subsingleton.elim _ _),
    congrArg Prod.snd h⟩

private instance : Mono cylinderMap :=
  (CategoryTheory.mono_iff_injective _).2
    (fun x y h ↦ by
      change (x.1, true) = (y.1, true) at h
      exact Prod.ext (congrArg (Prod.fst : Fin 3 × Bool → Fin 3) h) (Subsingleton.elim _ _))

private instance (n : Fin 3) : Mono (endpointB n) :=
  (CategoryTheory.mono_iff_injective _).2 (fun _ _ h ↦ congrArg Prod.snd h)

private def onSum : (Bool ⊕ Bool : Type) ⟶ (Fin 3 × Bool : Type) :=
  TypeCat.ofHom fun
    | .inl x => (0, x)
    | .inr x => (2, x)

private instance : Mono onSum :=
  (CategoryTheory.mono_iff_injective _).2 (by
    intro x y h
    cases x <;> cases y <;> simp [onSum] at h ⊢ <;> exact h)

private instance : Mono (coprod.desc (endpointB 0) (endpointB 2)) := by
  have eq : coprod.desc (endpointB 0) (endpointB 2) =
      (Types.binaryCoproductIso Bool Bool).hom ≫ onSum := by
    apply coprod.hom_ext
    · rw [coprod.inl_desc, ← Category.assoc, Types.binaryCoproductIso_inl_comp_hom]
      rfl
    · rw [coprod.inr_desc, ← Category.assoc, Types.binaryCoproductIso_inr_comp_hom]
      rfl
  rw [eq]
  infer_instance

example : Mono (pushout.desc cylinderMap (endpointB 0) (endpointPullback 0).w) :=
  mono_union_of_isPullback (endpointPullback 0)

example : Mono (pushout.desc cylinderMap (coprod.desc (endpointB 0) (endpointB 2))
      (isPullback_coprod_desc (endpointPullback 0) (endpointPullback 2)).w) :=
  mono_cylinderBoundaryUnion (endpointPullback 0) (endpointPullback 2)

end LeanFormalizations.PresheafCylinder
