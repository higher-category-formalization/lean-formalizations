module

public import LeanFormalizations.CategoryTheory.EilenbergZilberCellularAttachments
import LeanFormalizations.CategoryTheory.EilenbergZilberMinimalModels
import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Types.Coproducts

/-!
# Skeletal induction for Eilenberg–Zilber presheaves

Cisinski Definition 1.3.9 and Corollary 1.3.10. The class is closed under
coproducts, pushouts with monic vertical maps, and sequential unions of
monomorphisms. The actual relative cell attachments give simultaneous
induction on the skeleta of all presheaves.
-/

open CategoryTheory CategoryTheory.Limits Opposite

universe u v w

namespace LeanFormalizations.EilenbergZilber

variable {A : Type u} [Category.{v} A]

/-- Cisinski 1.3.9. An object class of presheaves saturated by monomorphisms
is stable under small coproducts, pushouts with monic vertical maps and
sequential colimits of monomorphisms. -/
public structure SaturatedByMonomorphisms (P : (Aᵒᵖ ⥤ Type w) → Prop) : Prop where
  coproduct {J : Type w} {X : J → Aᵒᵖ ⥤ Type w} (c : Cofan X) :
    IsColimit c → (∀ j, P (X j)) → P c.pt
  pushout {X X' Y Y' : Aᵒᵖ ⥤ Type w}
      {f : X ⟶ X'} {g : X ⟶ Y} {i : X' ⟶ Y'} {j : Y ⟶ Y'} :
    IsPushout f g i j → Mono g → Mono i → P X → P X' → P Y → P Y'
  sequence {D : ℕ ⥤ Aᵒᵖ ⥤ Type w} (c : Cocone D) :
    IsColimit c → (∀ n, Mono (D.map (homOfLE (Nat.le_succ n)))) →
      (∀ n, P (D.obj n)) → P c.pt

variable {P : (Aᵒᵖ ⥤ Type w) → Prop}

/-- Closure under singleton coproducts gives closure under isomorphisms. -/
public theorem SaturatedByMonomorphisms.of_iso (h : SaturatedByMonomorphisms P)
    {X Y : Aᵒᵖ ⥤ Type w} (e : X ≅ Y) (hX : P X) : P Y := by
  let c : Cofan (fun _ : PUnit.{w + 1} => X) := Cofan.mk Y (fun _ => e.hom)
  apply h.coproduct c _ (fun _ => hX)
  refine Cofan.IsColimit.mk c (fun s => e.inv ≫ s.inj PUnit.unit) ?_ ?_
  · intro s j
    cases j
    change e.hom ≫ e.inv ≫ s.inj PUnit.unit = s.inj PUnit.unit
    rw [Iso.hom_inv_id_assoc]
  · intro s m hm
    apply (cancel_epi e.hom).mp
    rw [Iso.hom_inv_id_assoc]
    exact hm PUnit.unit

/-- Closure under the empty coproduct gives every initial presheaf. -/
public theorem SaturatedByMonomorphisms.of_initial (h : SaturatedByMonomorphisms P)
    {X : Aᵒᵖ ⥤ Type w} (hX : IsInitial X) : P X := by
  let c : Cofan (fun _ : PEmpty.{w + 1} => X) := Cofan.mk X (fun j => j.elim)
  exact h.coproduct c (Cofan.IsColimit.mk c (fun s => hX.to s.pt)
    (fun _ j => j.elim) (fun _ _ _ => hX.hom_ext _ _)) (fun j => j.elim)

private def skeletonSequence (E : EilenbergZilber A) (X : Aᵒᵖ ⥤ Type w) :
    ℕ ⥤ Aᵒᵖ ⥤ Type w where
  obj n := (E.relativeSkeletonLT (⊥ : Subfunctor X) n).toFunctor
  map f := Subfunctor.homOfLe (E.relativeSkeletonLT_mono ⊥ (leOfHom f))
  map_id n := by
    apply (cancel_mono (E.relativeSkeletonLT (⊥ : Subfunctor X) n).ι).mp
    simp
  map_comp f g := by
    apply (cancel_mono (E.relativeSkeletonLT (⊥ : Subfunctor X) _).ι).mp
    simp

private def skeletonCocone (E : EilenbergZilber A) (X : Aᵒᵖ ⥤ Type w) :
    Cocone (skeletonSequence E X) where
  pt := X
  ι.app n := (E.relativeSkeletonLT (⊥ : Subfunctor X) n).ι
  ι.naturality n m f := by
    simp only [skeletonSequence, Subfunctor.homOfLe_ι, Functor.const_obj_map]
    exact (Category.comp_id _).symm

private theorem iSup_relativeSkeletonLT_eq_top (E : EilenbergZilber A) (X : Aᵒᵖ ⥤ Type w) :
    (⨆ n, E.relativeSkeletonLT (⊥ : Subfunctor X) n) = ⊤ := by
  apply top_unique
  intro a x _
  let n := E.degree a.unop + 1
  have hx : x ∈ (E.skeletonLT X n).obj a := by
    exact ⟨a.unop, 𝟙 _, x, Nat.lt_succ_self _, EilenbergZilber.restrict_id X x⟩
  exact le_iSup (fun n => E.relativeSkeletonLT (⊥ : Subfunctor X) n) n a (Or.inr hx)

private noncomputable def skeletonCocone_isColimit (E : EilenbergZilber A)
    (X : Aᵒᵖ ⥤ Type w) : IsColimit (skeletonCocone E X) := by
  let T := E.relativeSkeletonLT (⊥ : Subfunctor X)
  let i := (⨆ n, T n).ι
  letI : IsIso i := (Subfunctor.eq_top_iff_isIso _).mp (iSup_relativeSkeletonLT_eq_top E X)
  have lift (s : Cocone (skeletonSequence E X)) :
      ∃! g : (⨆ n, T n).toFunctor ⟶ s.pt,
        ∀ n, Subfunctor.homOfLe (le_iSup T n) ≫ g = s.ι.app n := by
    apply DirectedUnion.existsUnique_hom_from_iSup T (E.relativeSkeletonLT_mono ⊥)
    intro j k hjk
    exact s.w (homOfLE hjk)
  let d (s : Cocone (skeletonSequence E X)) : X ⟶ s.pt := inv i ≫ (lift s).choose
  refine ⟨d, ?_, ?_⟩
  · intro s n
    change (T n).ι ≫ inv i ≫ (lift s).choose = _
    have h : (T n).ι ≫ inv i = Subfunctor.homOfLe (le_iSup T n) := by
      apply (cancel_mono i).mp
      simp [i]
    rw [← Category.assoc, h]
    exact (lift s).choose_spec.1 n
  · intro s m hm
    change X ⟶ s.pt at m
    change m = d s
    apply (cancel_epi i).mp
    have hi : i ≫ m = (lift s).choose := by
      apply (lift s).unique
      · intro n
        have h : Subfunctor.homOfLe (le_iSup T n) ≫ i = (T n).ι :=
          Subfunctor.homOfLe_ι _
        have hmn : (T n).ι ≫ m = s.ι.app n := hm n
        exact (Category.assoc _ _ _).symm.trans
          ((congrArg (fun f : (T n).toFunctor ⟶ X => f ≫ m) h).trans hmn)
      · exact (lift s).choose_spec.1
    simpa only [d, IsIso.hom_inv_id_assoc] using hi

/-- Cisinski 1.3.10. A class of presheaves saturated by monomorphisms and
containing all representables contains every presheaf. -/
public theorem skeletalInduction (E : EilenbergZilber A)
    {P : (Aᵒᵖ ⥤ Type (max u v w)) → Prop} (h : SaturatedByMonomorphisms P)
    (representable : ∀ a : A, P (uliftYoneda.{max u w}.obj a))
    (X : Aᵒᵖ ⥤ Type (max u v w)) : P X := by
  have stages (n : ℕ) (Y : Aᵒᵖ ⥤ Type (max u v w)) :
      P (E.relativeSkeletonLT (⊥ : Subfunctor Y) n).toFunctor := by
    induction n generalizing Y with
    | zero =>
      rw [relativeSkeletonLT_zero]
      apply h.of_initial
      apply Functor.isInitial
      intro a
      let : IsEmpty ((⊥ : Subfunctor Y).toFunctor.obj a) :=
        ⟨fun x => x.2⟩
      exact Types.isInitialPEmpty.ofIso (Equiv.equivOfIsEmpty PEmpty _).toIso
    | succ n ih =>
      let S : Subfunctor Y := ⊥
      let B := fun c : E.RelativeCell S n => E.cellBoundary c
      let R := fun c : E.RelativeCell S n => E.cellRepresentable c
      have hB (c : E.RelativeCell S n) : P (B c) := by
        apply h.of_iso (E.boundaryIsoSkeletonLT c.shape).symm
        simpa [relativeSkeletonLT, c.degree_eq] using
          ih (uliftYoneda.{max u w}.obj c.shape)
      have hR (c : E.RelativeCell S n) : P (R c) := representable c.shape
      have hmono : Mono (E.relativeSkeletonLTInclusion S n) := by
        unfold relativeSkeletonLTInclusion
        infer_instance
      exact h.pushout (E.isPushout_relativeCellAttach S n)
        ((E.isPullback_relativeCellAttach S n).mono_snd_of_mono hmono) hmono
        (h.coproduct _ (coproductIsCoproduct B) hB) (ih Y)
        (h.coproduct _ (coproductIsCoproduct R) hR)
  apply h.sequence (skeletonCocone E X) (skeletonCocone_isColimit E X)
  · intro n
    change Mono (Subfunctor.homOfLe (E.relativeSkeletonLT_mono (⊥ : Subfunctor X) (Nat.le_succ n)))
    infer_instance
  · exact fun n => stages n X

end LeanFormalizations.EilenbergZilber
