module

public import LeanFormalizations.CategoryTheory.LowerChartZeroMark

/-!
# The unmarked lower chart colimit and the empty local attachments

Each local marking family for the two incomparable ranks is empty. Its two
coproducts are the empty enriched category and the pushout leaves the original
chart unchanged. With the global mark removed the very same inclusions are a
colimit in enriched categories. The lost global mark, not a defect of the
underlying unmarked cover, prevents descent in HTT A.3.5.8.
-/

public section
open CategoryTheory Limits EnrichedCategory MonoidalCategory
open LeanFormalizations.IntegerHomEnrichment LeanFormalizations.RankZeroMark
open scoped LeanFormalizations.IntegerHomEnrichment TensorProduct

namespace LeanFormalizations.LowerChartZeroMark
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] strictCategory

/-- The empty integer-module enriched category, used for the two empty coproducts. -/
@[expose] def empty : Small := @EnrichedCat.of V _ _ Empty
  { Hom := fun a ↦ nomatch a
    id := fun a ↦ nomatch a
    comp := fun a ↦ nomatch a
    id_comp := fun a ↦ nomatch a
    comp_id := fun a ↦ nomatch a
    assoc := fun a ↦ nomatch a }

def fromEmpty (T : Small) : empty ⟶ T where
  obj a := nomatch a
  map a := nomatch a
  map_id a := nomatch a
  map_comp a := nomatch a

private def initialEmpty : IsInitial empty := IsInitial.ofUniqueHom fromEmpty
  (fun _ _ ↦ EnrichedFunctor.ext V (fun a ↦ nomatch a) (fun a ↦ nomatch a))

/-- Works for copies of the walking arrow *or* of any chosen interval. -/
def localCopies (a : Rank) (E : Small) : Cofan (fun _ : MarksAt a ↦ E) :=
  Cofan.mk empty (fun i ↦ isEmptyElim i)

def localCopiesIsColimit (a : Rank) (E : Small) : IsColimit (localCopies a E) :=
  Cofan.IsColimit.mk _ (fun s ↦ fromEmpty s.pt) (fun _ i ↦ isEmptyElim i) (fun _ _ _ ↦ initialEmpty.hom_ext ..)

/-- The pushout of the two empty coproducts uses the identity on the old chart.
The comparison of the empty coproducts, like every endomap of `empty`, is its identity. -/
theorem localAttachment (a : Rank) : IsPushout (fromEmpty (chart a)) (𝟙 empty) (𝟙 (chart a)) (fromEmpty (chart a)) :=
  IsPushout.of_id_snd

private abbrev self (x : C) : chart (rank x) := (⟨x,rfl⟩ : Lower (rank x))
private abbrev value (s : Cocone charts) (x : C) : s.pt := (s.ι.app (rank x)).obj (self x)

private def patch (s : Cocone charts) (x y : C) : hom C x y ⟶ value s x ⟶[V] value s y := by
  classical
  by_cases h : x = y
  · subst y; exact (s.ι.app (rank x)).map (self x) (self x)
  · exact 0

private theorem patch_self (s : Cocone charts) (x : C) : patch s x x = (s.ι.app (rank x)).map (self x) (self x) := by
  simp [patch]

private theorem left_zero {M N T : V} (f g : M ⊗ N ⟶ T) (h : ∀ a : M, a = 0) : f = g := by
  apply ModuleCat.MonoidalCategory.tensor_ext; intro a b
  rw [h a, TensorProduct.zero_tmul]; simp

private theorem right_zero {M N T : V} (f g : M ⊗ N ⟶ T) (h : ∀ a : N, a = 0) : f = g := by
  apply ModuleCat.MonoidalCategory.tensor_ext; intro a b
  rw [h b, TensorProduct.tmul_zero]; simp

private def glue (s : Cocone charts) : original ⟶ s.pt where
  obj := value s
  map := patch s
  map_id x := by rw [patch_self]; exact (s.ι.app (rank x)).map_id (self x)
  map_comp x y z := by
    by_cases h : x = y
    · subst y; by_cases k : x = z
      · subst z; simp only [patch_self]; exact (s.ι.app (rank x)).map_comp (self x) (self x) (self x)
      · exact right_zero _ _ (fun a ↦ off_order k a)
    · exact left_zero _ _ (fun a ↦ off_order h a)

private theorem glue_fac (s : Cocone charts) (a : Rank) : inc a ≫ glue s = s.ι.app a := by
  refine EnrichedFunctor.ext V (fun ⟨x,hx⟩ ↦ by cases hx; rfl) ?_
  rintro ⟨x,hx⟩ ⟨y,hy⟩
  obtain rfl : rank x = a := hx
  obtain rfl : x = y := Eq.symm hy
  change (𝟙 _ ≫ patch s x x) ≫ 𝟙 _ = _
  rw [Category.id_comp, Category.comp_id, patch_self]

private theorem from_equal {X T : Small} {F G : X ⟶ T} (e : F = G) (x y : X) :
    F.map x y ≫ eqToHom (by rw [e]) = G.map x y := by subst G; exact Category.comp_id _

/-- Before inverting the cross-rank zero, the two actual lower inclusions are
jointly universal. The mixed composition cases have a zero tensor input. -/
def originalIsColimit : IsColimit originalCocone where
  desc := glue
  fac := glue_fac
  uniq s d hd := by
    have e (a : Rank) : inc a ≫ d = inc a ≫ glue s := (hd a).trans (glue_fac s a).symm
    apply EnrichedFunctor.ext V (fun x ↦ congrArg (fun F : chart (rank x) ⟶ s.pt ↦ F.obj (self x)) (e (rank x)))
    intro x y
    by_cases h : x = y
    · subst y
      have k := from_equal (e (rank x)) (self x) (self x)
      change (𝟙 _ ≫ d.map x x) ≫ eqToHom _ = 𝟙 _ ≫ (glue s).map x x at k
      simpa only [Category.id_comp] using k
    · exact (offOrderInitial x y h).hom_ext _ _

end
end LeanFormalizations.LowerChartZeroMark
