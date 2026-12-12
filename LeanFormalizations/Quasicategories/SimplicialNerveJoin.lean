module

public import LeanFormalizations.Quasicategories.SimplicialThickeningJoin

/-!
# The simplicial nerve preserves joins

For the simplicial case of HTT §1.2.8, p. 41, we work first with any
presentation by two full blocks with the prescribed mixed homs. An interval
coordinate distinguishes the two blocks. The absence of reverse arrows
makes this coordinate monotone on every simplex, and fullness gives the
two pure fibers. Together with the mixed extension theorem these identify
the nerve with the simplicial join.

For the actual enriched join the resulting isomorphism is natural in both
factors. The object and hom universes are independent, and the mapping
simplicial sets need not be Kan complexes.
-/

public section

open CategoryTheory EnrichedCategory MonoidalCategory Limits Opposite
open scoped Simplicial CategoryTheory.Prod

universe u v

namespace LeanFormalizations.Quasicategories

open SSet SimplicialThickening EnrichedJoin

noncomputable section

variable {C D E : Type u} [Category.{v} C] [Category.{v} D] [Category.{v} E]
  [SimplicialCategory C] [SimplicialCategory D] [SimplicialCategory E]
  {i : EnrichedFunctor SSet C E} {j : EnrichedFunctor SSet D E}

private theorem mono_simplicialNerve_map (i : EnrichedFunctor SSet C E)
    (hi : Function.Injective i.obj) (full : ∀ x y, IsIso (i.map x y)) :
    Mono (SimplicialNerve.map i) := by
  have : ∀ n, Mono ((SimplicialNerve.map i).app n) := by
    rintro ⟨⟨n⟩⟩
    apply (CategoryTheory.mono_iff_injective _).2
    intro a b e
    let A : EnrichedFunctor SSet (SimplicialThickening (ULift.{v} (Fin (n + 1)))) C := a
    exact (existsUnique_enrichedFactor i hi full (A.comp SSet i) (fun x ↦ ⟨A.obj x, rfl⟩)).unique
      (y₁ := a) (y₂ := b) rfl e.symm
  exact NatTrans.mono_of_mono_app _

private theorem lift_simplicialNerve_simplex (i : EnrichedFunctor SSet C E)
    (hi : Function.Injective i.obj) (full : ∀ x y, IsIso (i.map x y))
    {n : ℕ} (s : Δ[n] ⟶ SimplicialNerve E)
    (lands : ∀ k : SimplicialThickening (ULift.{v} (Fin (n + 1))),
      ∃ x, i.obj x = (SSet.yonedaEquiv s).obj k) :
    ∃ t, s = t ≫ SimplicialNerve.map i := by
  obtain ⟨a, ha, _⟩ := existsUnique_enrichedFactor i hi full (SSet.yonedaEquiv s) lands
  let b : (SimplicialNerve C) _⦋n⦌ := a
  refine ⟨SSet.yonedaEquiv.symm b, SSet.yonedaEquiv.injective ?_⟩
  rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
  exact ha.symm

private def blockLabel (P : EnrichedJoinPresentation SSet i j) (z : E) : Fin 2 :=
  Sum.elim (fun _ ↦ 0) (fun _ ↦ 1) ((Equiv.ofBijective _ P.objects).symm z)

private theorem blockLabel_left (P : EnrichedJoinPresentation SSet i j) (x : C) :
    blockLabel P (i.obj x) = 0 :=
  congrArg (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1))
    ((Equiv.ofBijective _ P.objects).symm_apply_apply (.inl x))

private theorem blockLabel_right (P : EnrichedJoinPresentation SSet i j) (y : D) :
    blockLabel P (j.obj y) = 1 :=
  congrArg (Sum.elim (fun _ ↦ 0) (fun _ ↦ 1))
    ((Equiv.ofBijective _ P.objects).symm_apply_apply (.inr y))

private theorem blockLabel_mono (P : EnrichedJoinPresentation SSet i j)
    {a b : E} (f : (𝟙_ SSet.{v}) ⟶ a ⟶[SSet.{v}] b) :
    blockLabel P a ≤ blockLabel P b := by
  obtain ⟨x | x, rfl⟩ := P.objects.surjective a <;>
    obtain ⟨y | y, rfl⟩ := P.objects.surjective b
  all_goals simp only [Sum.elim_inl, Sum.elim_inr, blockLabel_left, blockLabel_right]
  · exact le_rfl
  · exact Fin.zero_le _
  · let empty : SSet.{v} := (⊥ : (𝟙_ SSet.{v}).Subcomplex)
    exact False.elim (((f ≫ (P.backward x y).to empty).app (op ⦋0⦌) PUnit.unit).property)
  · exact le_rfl

-- Use vertex labels so the interval belongs to the universe of the nerve.
private def simplicialNerveColor (P : EnrichedJoinPresentation SSet i j) :
    SimplicialNerve E ⟶ Δ[1] where
  app n := TypeCat.ofHom fun x ↦ stdSimplex.objEquiv.symm
    (SimplexCategory.mkHom ⟨fun k ↦ blockLabel P (x.obj ⟨⟨k⟩⟩), by
      intro a b h
      exact blockLabel_mono P
        (pathVertex (J := ULift.{v} (Fin (n.unop.len + 1)))
          (i := ⟨⟨a⟩⟩) (j := ⟨⟨b⟩⟩) h ≫ x.map _ _)⟩)
  naturality := by
    rintro ⟨⟨n⟩⟩ ⟨⟨m⟩⟩ a
    apply ConcreteCategory.hom_ext
    intro x
    apply stdSimplex.ext
    intro k
    rfl

private theorem simplicialNerveColor_left (P : EnrichedJoinPresentation SSet i j) :
    SimplicialNerve.map i ≫ simplicialNerveColor P =
      SSet.const (stdSimplex.obj₀Equiv.symm 0) := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro x
  apply stdSimplex.ext
  intro k
  exact blockLabel_left P (x.obj ⟨⟨k⟩⟩)

private theorem simplicialNerveColor_right (P : EnrichedJoinPresentation SSet i j) :
    SimplicialNerve.map j ≫ simplicialNerveColor P =
      SSet.const (stdSimplex.obj₀Equiv.symm 1) := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro x
  apply stdSimplex.ext
  intro k
  exact blockLabel_right P (x.obj ⟨⟨k⟩⟩)

private theorem blockLabel_eq (P : EnrichedJoinPresentation SSet i j) {n : ℕ}
    (s : Δ[n] ⟶ SimplicialNerve E) (r : Fin 2)
    (h : s ≫ simplicialNerveColor P = SSet.const (stdSimplex.obj₀Equiv.symm r))
    (k : SimplicialThickening (ULift.{v} (Fin (n + 1)))) :
    blockLabel P ((SSet.yonedaEquiv s).obj k) = r := by
  have e := congrArg SSet.yonedaEquiv h
  rw [SSet.yonedaEquiv_comp] at e
  exact congrArg (fun z : (Δ[1] : SSet.{max u v}) _⦋n⦌ ↦ z k.as.down) e

/-- A presentation by two enriched blocks yields a unique comparison
isomorphism compatible with both inclusions. -/
theorem existsUnique_simplicialNerveJoinIso (P : EnrichedJoinPresentation SSet i j) :
    ∃! e : SimplicialNerve E ≅ simplicialJoin (SimplicialNerve C) (SimplicialNerve D),
      simplicialJoinInl _ _ ≫ e.inv = SimplicialNerve.map i ∧
      simplicialJoinInr _ _ ≫ e.inv = SimplicialNerve.map j := by
  have h := uniqueMixedSimplices_simplicialNerve i j P.forward
  obtain ⟨f, ⟨hf, hg⟩, hu⟩ := h.existsUnique
  have hi : Function.Injective i.obj := fun _ _ e ↦ Sum.inl.inj
    (P.objects.injective (a₁ := .inl _) (a₂ := .inl _) e)
  have hj : Function.Injective j.obj := fun _ _ e ↦ Sum.inr.inj
    (P.objects.injective (a₁ := .inr _) (a₂ := .inr _) e)
  have : Mono (SimplicialNerve.map i) := mono_simplicialNerve_map i hi P.left
  have : Mono (SimplicialNerve.map j) := mono_simplicialNerve_map j hj P.right
  have : IsIso f := by
    refine h.isIso (simplicialNerveColor P) (simplicialNerveColor_left P)
      (simplicialNerveColor_right P) ?_ ?_ f hf hg
    · intro n s hs
      refine lift_simplicialNerve_simplex i hi P.left s fun k ↦ ?_
      have e := blockLabel_eq P s 0 hs k
      obtain ⟨x | y, hx⟩ := P.objects.surjective ((SSet.yonedaEquiv s).obj k)
      · exact ⟨x, hx⟩
      · rw [← hx, Sum.elim_inr, blockLabel_right] at e
        exact (Fin.zero_ne_one e.symm).elim
    · intro n s hs
      refine lift_simplicialNerve_simplex j hj P.right s fun k ↦ ?_
      have e := blockLabel_eq P s 1 hs k
      obtain ⟨x | y, hx⟩ := P.objects.surjective ((SSet.yonedaEquiv s).obj k)
      · rw [← hx, Sum.elim_inl, blockLabel_left] at e
        exact (Fin.zero_ne_one e).elim
      · exact ⟨y, hx⟩
  exact ⟨(asIso f).symm, ⟨hf, hg⟩, fun e he ↦ Iso.ext_inv (hu e.inv he)⟩

section Concrete

variable (C D)

/-- The actual simplicial nerve carries the enriched join to the simplicial
join (HTT §1.2.8, p. 41). The category structure on the join is the one
underlying its simplicial enrichment. -/
def simplicialNerveJoinIso :
    SimplicialNerve (ForgetEnrichment SSet.{v} (EnrichedJoin C D)) ≅
      simplicialJoin (SimplicialNerve C) (SimplicialNerve D) :=
  (existsUnique_simplicialNerveJoinIso (C := C) (D := D)
    (E := ForgetEnrichment SSet.{v} (EnrichedJoin C D))
    (i := inclLeft SSet.{v} C D) (j := inclRight SSet.{v} C D)
    (simplicialPresentation.{v} C D)).choose

/-- The comparison identifies the left inclusions. -/
theorem simplicialNerveJoinIso_inl :
    simplicialJoinInl _ _ ≫ (simplicialNerveJoinIso C D).inv =
      SimplicialNerve.map (C := C) (D := ForgetEnrichment SSet.{v} (EnrichedJoin C D))
        (inclLeft SSet.{v} C D) :=
  (existsUnique_simplicialNerveJoinIso (C := C) (D := D)
    (E := ForgetEnrichment SSet.{v} (EnrichedJoin C D))
    (i := inclLeft SSet.{v} C D) (j := inclRight SSet.{v} C D)
    (simplicialPresentation.{v} C D)).choose_spec.1.1

/-- The comparison identifies the right inclusions. -/
theorem simplicialNerveJoinIso_inr :
    simplicialJoinInr _ _ ≫ (simplicialNerveJoinIso C D).inv =
      SimplicialNerve.map (C := D) (D := ForgetEnrichment SSet.{v} (EnrichedJoin C D))
        (inclRight SSet.{v} C D) :=
  (existsUnique_simplicialNerveJoinIso (C := C) (D := D)
    (E := ForgetEnrichment SSet.{v} (EnrichedJoin C D))
    (i := inclLeft SSet.{v} C D) (j := inclRight SSet.{v} C D)
    (simplicialPresentation.{v} C D)).choose_spec.1.2

end Concrete

private theorem simplicialNerveMap_comp (F : EnrichedFunctor SSet C D)
    (G : EnrichedFunctor SSet D E) :
    SimplicialNerve.map F ≫ SimplicialNerve.map G = SimplicialNerve.map (F.comp SSet G) := by
  apply NatTrans.ext
  funext n
  apply ConcreteCategory.hom_ext
  intro x
  refine EnrichedFunctor.ext SSet (fun _ ↦ rfl) fun a b ↦ ?_
  exact (Category.comp_id _).trans (Category.assoc (x.map a b) (F.map _ _) (G.map _ _))

/-- Naturality for arbitrary enriched functors on the two factors of the join. -/
theorem simplicialNerveJoinIso_naturality {F : Type u} [Category.{v} F] [SimplicialCategory F]
    (f : EnrichedFunctor SSet C E) (g : EnrichedFunctor SSet D F) :
    SimplicialNerve.map (C := ForgetEnrichment SSet.{v} (EnrichedJoin C D))
        (D := ForgetEnrichment SSet.{v} (EnrichedJoin E F)) (EnrichedJoin.mapPair SSet.{v} f g) ≫
        (simplicialNerveJoinIso E F).hom =
      (simplicialNerveJoinIso C D).hom ≫
        simplicialJoinBifunctor.map (SimplicialNerve.map f ×ₘ SimplicialNerve.map g) := by
  let l' : EnrichedFunctor SSet C (ForgetEnrichment SSet.{v} (EnrichedJoin C D)) :=
    inclLeft SSet.{v} C D
  let r' : EnrichedFunctor SSet D (ForgetEnrichment SSet.{v} (EnrichedJoin C D)) :=
    inclRight SSet.{v} C D
  let m : EnrichedFunctor SSet (ForgetEnrichment SSet.{v} (EnrichedJoin C D))
      (ForgetEnrichment SSet.{v} (EnrichedJoin E F)) :=
    EnrichedJoin.mapPair SSet.{v} f g
  let l : EnrichedFunctor SSet E (ForgetEnrichment SSet.{v} (EnrichedJoin E F)) :=
    inclLeft SSet.{v} E F
  let r : EnrichedFunctor SSet F (ForgetEnrichment SSet.{v} (EnrichedJoin E F)) :=
    inclRight SSet.{v} E F
  have h : UniqueMixedSimplices
      (SimplicialNerve.map f ≫ SimplicialNerve.map l)
      (SimplicialNerve.map g ≫ SimplicialNerve.map r) := by
    intro p q x y
    simpa only [Category.assoc] using
      uniqueMixedSimplices_simplicialNerve l r (simplicialPresentation.{v} E F).forward
        (x ≫ SimplicialNerve.map f) (y ≫ SimplicialNerve.map g)
  rw [← Iso.inv_comp_eq, ← Category.assoc, ← Iso.eq_comp_inv]
  refine h.existsUnique.unique ⟨?_, ?_⟩ ⟨?_, ?_⟩
  · rw [← Category.assoc, simplicialNerveJoinIso_inl]
    refine (simplicialNerveMap_comp l' m).trans (Eq.trans ?_ (simplicialNerveMap_comp f l).symm)
    exact congrArg (SimplicialNerve.map (C := C)
      (D := ForgetEnrichment SSet.{v} (EnrichedJoin E F))) (inclLeft_comp_mapPair SSet.{v} f g)
  · rw [← Category.assoc, simplicialNerveJoinIso_inr]
    refine (simplicialNerveMap_comp r' m).trans (Eq.trans ?_ (simplicialNerveMap_comp g r).symm)
    exact congrArg (SimplicialNerve.map (C := D)
      (D := ForgetEnrichment SSet.{v} (EnrichedJoin E F))) (inclRight_comp_mapPair SSet.{v} f g)
  · rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc, simplicialNerveJoinIso_inl]
  · rw [← Category.assoc, simplicialJoinInr_naturality, Category.assoc, simplicialNerveJoinIso_inr]


end

end LeanFormalizations.Quasicategories
