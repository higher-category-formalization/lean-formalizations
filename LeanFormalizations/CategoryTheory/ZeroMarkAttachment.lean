module

public import LeanFormalizations.CategoryTheory.LowerChartZeroMarkColimits

/-!
# Inverting the incomparable zero mark

The explicit strict pushout keeps the two object labels and kills both scalar
identities. The obstruction to the principal-chart comparison is independent
of the strict choice: the same test applies to any interval with homwise
isomorphic right factor, as for the trivial base model on integer modules.
-/

public section
open CategoryTheory Limits EnrichedCategory MonoidalCategory
open LeanFormalizations.IntegerHomEnrichment LeanFormalizations.RankZeroMark
open scoped LeanFormalizations.IntegerHomEnrichment TensorProduct

namespace LeanFormalizations.LowerChartZeroMark
noncomputable section
set_option backward.isDefEq.respectTransparency false
attribute [local instance] strictCategory

/-- Isomorphic comparison maps on the actual Hom modules give full faithfulness
on the ordinary underlying categories, by composing with their inverses. -/
def fullyFaithfulForget {S T : Small} (F : S ⟶ T) (loc : ∀ a b, IsIso (F.map a b)) : F.forget.FullyFaithful where
  preimage {a b} f := ForgetEnrichment.homOf V (ForgetEnrichment.homTo V f ≫ inv (F.map a b))
  map_preimage {a b} f := by
    change ForgetEnrichment.homOf V ((ForgetEnrichment.homTo V f ≫ inv (F.map a b)) ≫ F.map a b) = f
    rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id, ForgetEnrichment.homOf_homTo]
  preimage_map {a b} f := by
    change ForgetEnrichment.homOf V ((ForgetEnrichment.homTo V f ≫ F.map a b) ≫ inv (F.map a b)) = f
    rw [Category.assoc, IsIso.hom_inv_id, Category.comp_id, ForgetEnrichment.homOf_homTo]

/-- Source-facing test: the chosen right interval factor need only be a local
isomorphism on Hom modules. No strict inverse has to be supplied in the replacement. -/
theorem fails_for_interval {E T : Small} (i : arrow ⟶ E) (w : E ⟶ groupoid)
    (loc : ∀ x y, IsIso (w.map x y)) (fac : i ≫ w = q)
    (p : original ⟶ T) (t : E ⟶ T) (sq : ψ ≫ p = i ≫ t) : ¬ Nonempty (IsColimit (originalCocone.extend p)) := by
  let ff := fullyFaithfulForget w loc
  let _ := ff.full
  let _ := ff.faithful
  exact not_isColimit i w fac p t sq

/-- The defining square forces the actual marked zero to be invertible. -/
private theorem strictKillsId {T : Small} (a : original ⟶ T) (b : groupoid ⟶ T) (h : ψ ≫ a = q ≫ b) :
    ∀ x : C, eId V (a.obj x) = 0 := by
  let m := (ψ ≫ a).forget.map forward
  have hq : IsIso (b.forget.map (q.forget.map forward)) := by let _ := q_inverts; infer_instance
  have hi : IsIso m := by
    change IsIso ((ψ ≫ a).forget.map forward); rw [h]
    exact (NatIso.isIso_map_iff (q.forgetComp b) forward).2 hq
  have hz : ForgetEnrichment.homTo V m = 0 := by
    change element (hom A _ _) edge ≫ ψ.map _ _ ≫ a.map _ _ = 0
    rw [← Category.assoc, show element (hom A _ _) edge ≫ ψ.map _ _ = 0 from ?_, zero_comp]
    apply unit_ext
    change zeroMark.map (element (hom A _ _) edge (1 : ℤ)) = 0
    exact (congrArg zeroMark.map (element_one (M := hom A _ _) edge)).trans zeroMark_edge
  intro x
  cases x
  · have e := congrArg (ForgetEnrichment.homTo V) (IsIso.hom_inv_id m)
    rw [ForgetEnrichment.homTo_id, ForgetEnrichment.homTo_comp, hz] at e
    simp [tensorHom_def] at e; exact e.symm
  · have e := congrArg (ForgetEnrichment.homTo V) (IsIso.inv_hom_id m)
    rw [ForgetEnrichment.homTo_id, ForgetEnrichment.homTo_comp, hz] at e
    simp [tensorHom_def] at e; exact e.symm

/-- Even fixing one endpoint detects the collapse of its entire endomorphism module. -/
theorem imageHomZero {T : Small} (a : original ⟶ T) (b : groupoid ⟶ T) (h : ψ ≫ a = q ≫ b)
    (x : C) (y : T) : IsZero (a.obj x ⟶[V] y) := by
  apply (IsZero.iff_id_eq_zero _).2
  have e := (e_id_comp V (a.obj x) y).symm
  rw [strictKillsId a b h x] at e
  simpa using e

/-- Two objects with zero for all four Hom modules. -/
@[expose] def Killed := Bool
instance : Category Killed where
  Hom _ _ := ↥(⊥ : AddSubgroup ℤ)
  id _ := 0
  comp _ _ := 0
  id_comp _ := Subsingleton.elim ..
  comp_id _ := Subsingleton.elim ..
  assoc _ _ _ := rfl
instance (x y : Killed) : Subsingleton (x ⟶ y) := inferInstanceAs (Subsingleton ↥(⊥ : AddSubgroup ℤ))
instance : Preadditive Killed where
  homGroup _ _ := inferInstanceAs (AddCommGroup ↥(⊥ : AddSubgroup ℤ))
  add_comp _ _ _ _ _ _ := Subsingleton.elim ..
  comp_add _ _ _ _ _ _ := Subsingleton.elim ..

@[expose] def vanish (P : Profile) : Obj P ⥤ Killed where
  obj x := x
  map _ := 0
  map_id _ := rfl
  map_comp _ _ := rfl
instance (P : Profile) : (vanish P).Additive where
  map_add := by intros; exact Subsingleton.elim ..

abbrev killed : Small := bundle Killed
abbrev oldLeg : original ⟶ killed := lift (C := C) (D := Killed) (vanish separate)
abbrev intervalLeg : groupoid ⟶ killed := lift (C := G) (D := Killed) (vanish connected)

theorem strictSquare : ψ ≫ oldLeg = q ≫ intervalLeg := by
  refine EnrichedFunctor.ext V (fun _ ↦ rfl) (fun x y ↦ ?_)
  apply ModuleCat.hom_ext; apply LinearMap.ext; intro f; exact Subsingleton.elim (α := ↥(⊥ : AddSubgroup ℤ)) _ _

private def strictDesc {T : Small} (a : original ⟶ T) (b : groupoid ⟶ T) (h : ψ ≫ a = q ≫ b) : killed ⟶ T where
  obj x := a.obj x
  map _ _ := 0
  map_id x := by rw [comp_zero, strictKillsId a b h x]
  map_comp _ _ _ := by simp [tensorHom_def]

private theorem old_fac {T : Small} (a : original ⟶ T) (b : groupoid ⟶ T) (h : ψ ≫ a = q ≫ b) :
    oldLeg ≫ strictDesc a b h = a :=
  EnrichedFunctor.ext V (fun _ ↦ rfl) (fun x y ↦ (imageHomZero a b h x (a.obj y)).eq_of_tgt _ _)

private theorem interval_fac {T : Small} (a : original ⟶ T) (b : groupoid ⟶ T) (h : ψ ≫ a = q ≫ b) :
    intervalLeg ≫ strictDesc a b h = b := by
  have ho (x : G) : a.obj (show C from x) = b.obj x := congrArg (fun F : arrow ⟶ T ↦ F.obj (show A from x)) h
  refine EnrichedFunctor.ext V ho (fun x y ↦ ?_)
  have hz := imageHomZero a b h (show C from x) (b.obj y)
  rw [ho x] at hz; exact hz.eq_of_tgt _ _

/-- The actual pushout for strict inversion of the zero mark. In particular
the obstruction is not an implication about a possibly empty class of squares. -/
theorem strictPushout : IsPushout ψ q oldLeg intervalLeg := by
  refine IsPushout.of_isColimit' ⟨strictSquare⟩ (PushoutCocone.IsColimit.mk _
    (fun s ↦ strictDesc s.inl s.inr s.condition) (fun s ↦ old_fac ..) (fun s ↦ interval_fac ..) ?_)
  intro s m h₁ _
  apply EnrichedFunctor.ext V (F := m) (G := strictDesc s.inl s.inr s.condition) (fun x ↦ congrArg (fun F : original ⟶ s.pt ↦ F.obj (show C from x)) h₁)
  intro x y; apply ModuleCat.hom_ext; apply LinearMap.ext; intro f
  rw [show f = 0 from Subsingleton.elim (α := ↥(⊥ : AddSubgroup ℤ)) _ _]; simp

/-- The original charts do not present this strict pushout. -/
theorem strict_not_chart_colimit : ¬ Nonempty (IsColimit (originalCocone.extend oldLeg)) :=
  fails_for_interval q (𝟙 groupoid) (fun _ _ ↦ inferInstanceAs (IsIso (𝟙 _))) (Category.comp_id _)
    oldLeg intervalLeg strictSquare

end
end LeanFormalizations.LowerChartZeroMark
