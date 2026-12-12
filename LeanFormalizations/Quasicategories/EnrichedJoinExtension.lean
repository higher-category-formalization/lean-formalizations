module

public import LeanFormalizations.Quasicategories.EnrichedJoin

/-!
# Extending enriched functors across a pair of full blocks

In the coherent nerve comparison of HTT §1.2.8, p. 41, an ordinal thickening
splits into two full consecutive blocks. Its homs from right to left are
initial. Those from left to right need not be terminal. Terminality is
needed only between the images in the target.

We prove unique extension under these hypotheses and the resulting
comparison into the enriched join. We also give the separate criterion
for factoring through a single full block.
-/

public section

open CategoryTheory EnrichedCategory Limits MonoidalCategory
open CartesianMonoidalCategory (fst snd)

universe w v u₁ u₂ u₃ u₄

namespace LeanFormalizations.Quasicategories

noncomputable section

/-- A functor landing objectwise in a full enriched subcategory lifts uniquely.
No assumption about the existence of an initial object or products is needed. -/
theorem existsUnique_enrichedFactor {V : Type w} [Category.{v} V] [MonoidalCategory V]
    {A : Type u₁} {K : Type u₂} {X : Type u₃}
    [EnrichedCategory V A] [EnrichedCategory V K] [EnrichedCategory V X]
    (i : EnrichedFunctor V A K) (obj : Function.Injective i.obj)
    (full : ∀ a b, IsIso (i.map a b)) (F : EnrichedFunctor V X K)
    (lands : ∀ x, ∃ a, i.obj a = F.obj x) :
    ∃! G : EnrichedFunctor V X A, G.comp V i = F := by
  obtain ⟨f, m, mi, mc⟩ := F
  obtain ⟨g, h⟩ : ∃ g : X → A, (fun x ↦ i.obj (g x)) = f := by
    choose g hg using lands
    exact ⟨g, funext hg⟩
  subst f
  let n (x y : X) := m x y ≫ inv (i.map (g x) (g y))
  have hn (x y : X) : n x y ≫ i.map (g x) (g y) = m x y := by
    dsimp only [n]
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
  have ni (x : X) : eId V x ≫ n x x = eId V (g x) := by
    apply (cancel_mono (i.map (g x) (g x))).1
    rw [Category.assoc, hn, mi, i.map_id]
  have nc (x y z : X) :
      eComp V x y z ≫ n x z = (n x y ⊗ₘ n y z) ≫ eComp V (g x) (g y) (g z) := by
    apply (cancel_mono (i.map (g x) (g z))).1
    rw [Category.assoc, hn, mc, Category.assoc, i.map_comp, tensorHom_comp_tensorHom_assoc,
      hn, hn]
  refine ⟨⟨g, n, ni, nc⟩, ?_, ?_⟩
  · refine EnrichedFunctor.ext V (fun _ ↦ rfl) fun x y ↦ ?_
    exact (Category.comp_id _).trans (hn x y)
  · rintro ⟨g', n', ni', nc'⟩ h
    have hg : g' = g := funext fun x ↦ obj (congrFun (EnrichedFunctor.mk.inj h).1 x)
    subst g'
    have hm := eq_of_heq (EnrichedFunctor.mk.inj h).2
    have h' : n' = n := by
      funext x y
      exact (cancel_mono (i.map (g x) (g y))).1
        ((congrFun (congrFun hm x) y).trans (hn x y).symm)
    subst n'
    rfl

/-- Specify a family of maps on a pair of objects by giving its values
on every pair of representatives of the object equivalence. -/
private theorem mapsOfEquiv {S K : Type*} (e : S ≃ K) (P : K → K → Type*)
    (m : ∀ s t, P (e s) (e t)) :
    ∃ M : ∀ z w, P z w, ∀ s t, M (e s) (e t) = m s t := by
  refine ⟨Equiv.piCongrLeft (fun z ↦ ∀ w, P z w) e
    (fun s ↦ Equiv.piCongrLeft (P (e s)) e (m s)), ?_⟩
  intro s t
  rw [Equiv.piCongrLeft_apply_apply, Equiv.piCongrLeft_apply_apply]

variable {V : Type w} [Category.{v} V] [CartesianMonoidalCategory V]
  [HasStrictInitialObjects V] {A : Type u₁} {B : Type u₂} {K : Type u₃} {E : Type u₄}
  [EnrichedCategory V A] [EnrichedCategory V B] [EnrichedCategory V K] [EnrichedCategory V E]

/-- Extend a pair of enriched functors uniquely across two disjoint full blocks
which exhaust the source and have initial backward homs. Only the target
has to have terminal forward homs between the prescribed images. -/
theorem existsUnique_enrichedExtension (i : EnrichedFunctor V A K) (j : EnrichedFunctor V B K)
    (obj : Function.Bijective (Sum.elim i.obj j.obj))
    (left : ∀ x y, IsIso (i.map x y)) (right : ∀ x y, IsIso (j.map x y))
    (back : ∀ y x, IsInitial (j.obj y ⟶[V] i.obj x))
    (F : EnrichedFunctor V A E) (G : EnrichedFunctor V B E)
    (forward : ∀ x y, IsTerminal (F.obj x ⟶[V] G.obj y)) :
    ∃! H : EnrichedFunctor V K E, i.comp V H = F ∧ j.comp V H = G := by
  obtain ⟨a, f, fi, fc⟩ := F
  obtain ⟨b, g, gi, gc⟩ := G
  let e := Equiv.ofBijective _ obj
  -- Choose the common object map first, aligning both restrictions definitionally.
  obtain ⟨k, h₁, h₂⟩ : ∃ k : K → E, (fun x ↦ k (i.obj x)) = a ∧
      (fun y ↦ k (j.obj y)) = b := by
    refine ⟨Sum.elim a b ∘ e.symm, funext fun x ↦ ?_, funext fun y ↦ ?_⟩
    · exact congrArg (Sum.elim a b) (e.symm_apply_apply (.inl x))
    · exact congrArg (Sum.elim a b) (e.symm_apply_apply (.inr y))
  subst a b
  let m : ∀ s t, (e s ⟶[V] e t) ⟶ k (e s) ⟶[V] k (e t) := by
    rintro (x | x) (y | y)
    · let u := inv (i.map x y)
      exact u ≫ f x y
    · exact (forward x y).from _
    · exact (back x y).to _
    · let u := inv (j.map x y)
      exact u ≫ g x y
  obtain ⟨M, hm⟩ := mapsOfEquiv e (fun z w ↦ (z ⟶[V] w) ⟶ k z ⟶[V] k w) m
  have ml (x y : A) : i.map x y ≫ M (i.obj x) (i.obj y) = f x y := by
    change i.map x y ≫ M (e (.inl x)) (e (.inl y)) = _
    rw [hm]
    exact IsIso.hom_inv_id_assoc (i.map x y) (f x y)
  have mr (x y : B) : j.map x y ≫ M (j.obj x) (j.obj y) = g x y := by
    change j.map x y ≫ M (e (.inr x)) (e (.inr y)) = _
    rw [hm]
    exact IsIso.hom_inv_id_assoc (j.map x y) (g x y)
  have mi (z : K) : eId V z ≫ M z z = eId V (k z) := by
    obtain ⟨x | x, rfl⟩ := obj.surjective z
    · dsimp only [Sum.elim_inl]
      rw [← i.map_id, Category.assoc, ml, fi]
    · dsimp only [Sum.elim_inr]
      rw [← j.map_id, Category.assoc, mr, gi]
  have mc (a b c : K) :
      eComp V a b c ≫ M a c = (M a b ⊗ₘ M b c) ≫ eComp V (k a) (k b) (k c) := by
    obtain ⟨x | x, rfl⟩ := obj.surjective a <;>
      obtain ⟨y | y, rfl⟩ := obj.surjective b <;>
        obtain ⟨z | z, rfl⟩ := obj.surjective c
    all_goals dsimp only [Sum.elim_inl, Sum.elim_inr]
    · apply (cancel_epi (i.map x y ⊗ₘ i.map y z)).1
      rw [← i.map_comp_assoc, ml, fc, tensorHom_comp_tensorHom_assoc, ml, ml]
    · exact (forward x z).hom_ext _ _
    · exact (IsInitial.ofStrict (snd _ _) (back y z)).hom_ext _ _
    · exact (forward x z).hom_ext _ _
    · exact (IsInitial.ofStrict (fst _ _) (back x y)).hom_ext _ _
    · exact (IsInitial.ofStrict (fst _ _) (back x y)).hom_ext _ _
    · exact (IsInitial.ofStrict (snd _ _) (back y z)).hom_ext _ _
    · apply (cancel_epi (j.map x y ⊗ₘ j.map y z)).1
      rw [← j.map_comp_assoc, mr, gc, tensorHom_comp_tensorHom_assoc, mr, mr]
  refine ⟨⟨k, M, mi, mc⟩, ⟨?_, ?_⟩, ?_⟩
  · refine EnrichedFunctor.ext V (fun _ ↦ rfl) fun x y ↦ ?_
    exact (Category.comp_id _).trans (ml x y)
  · refine EnrichedFunctor.ext V (fun _ ↦ rfl) fun x y ↦ ?_
    exact (Category.comp_id _).trans (mr x y)
  · rintro ⟨k', M', mi', mc'⟩ ⟨hl, hr⟩
    have hk : k' = k := by
      funext z
      obtain ⟨x | x, rfl⟩ := obj.surjective z
      · exact congrFun (EnrichedFunctor.mk.inj hl).1 x
      · exact congrFun (EnrichedFunctor.mk.inj hr).1 x
    subst k'
    have hl' := eq_of_heq (EnrichedFunctor.mk.inj hl).2
    have hr' := eq_of_heq (EnrichedFunctor.mk.inj hr).2
    have hM : M' = M := by
      funext z w
      obtain ⟨x | x, rfl⟩ := obj.surjective z <;> obtain ⟨y | y, rfl⟩ := obj.surjective w
      · exact (cancel_epi (i.map x y)).1 ((congrFun (congrFun hl' x) y).trans (ml x y).symm)
      · exact (forward x y).hom_ext _ _
      · exact (back x y).hom_ext _ _
      · exact (cancel_epi (j.map x y)).1 ((congrFun (congrFun hr' x) y).trans (mr x y).symm)
    subst M'
    rfl

/-- Two full blocks as above have a unique comparison into their join
restricting to the standard inclusions on both sides (HTT §1.2.8, p. 41). -/
theorem existsUnique_enrichedJoinComparison [HasInitial V]
    (i : EnrichedFunctor V A K) (j : EnrichedFunctor V B K)
    (obj : Function.Bijective (Sum.elim i.obj j.obj))
    (left : ∀ x y, IsIso (i.map x y)) (right : ∀ x y, IsIso (j.map x y))
    (back : ∀ y x, IsInitial (j.obj y ⟶[V] i.obj x)) :
    ∃! H : EnrichedFunctor V K (EnrichedJoin A B),
      i.comp V H = EnrichedJoin.inclLeft V A B ∧ j.comp V H = EnrichedJoin.inclRight V A B :=
  existsUnique_enrichedExtension i j obj left right back _ _
    (EnrichedJoin.presentation V A B).forward


end

end LeanFormalizations.Quasicategories
