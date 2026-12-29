module

public import LeanFormalizations.CategoryTheory.EilenbergZilberBoundary
public import Mathlib.Order.Zorn

/-!
# Thin subpresheaves of an Eilenberg–Zilber presheaf

The first Zorn argument of Cisinski, *Higher Categories and Homotopical
Algebra*, Theorem 5.1.7. A maximal thin subpresheaf contains a boundary-homotopic
representative of each section whose boundary lies in it.
-/

@[expose] public section

open CategoryTheory Opposite HomotopicalAlgebra MorphismProperty
open LeanFormalizations.PresheafCylinder

universe u v w

namespace LeanFormalizations.EilenbergZilber

variable {A : Type u} [Category.{v} A] (E : EilenbergZilber A)

private theorem generator_degree_lt_of_degenerate {F : Aᵒᵖ ⥤ Type w}
    {a : A} {x : F.obj (op a)} (P : E.Decomposition F x) (hx : ¬ E.Nondegenerate F x) :
    E.degree P.shape < E.degree a := by
  classical
  unfold Nondegenerate at hx
  push Not at hx
  obtain ⟨b, f, y, hdeg, hy⟩ := hx
  exact (E.mem_skeletonLT_iff_degree_generator F (E.degree a) P).1 ⟨b, f, y, hdeg, hy⟩

private theorem restrict_section_of_decomposition {F : Aᵒᵖ ⥤ Type w}
    {a : A} {x : F.obj (op a)} (P : E.Decomposition F x) (s : P.shape ⟶ a)
    (hs : s ≫ P.degeneracy = 𝟙 _) : restrict F s x = P.generator := by
  calc
    _ = restrict F s (restrict F P.degeneracy P.generator) :=
      congrArg (restrict F s) P.restrict_eq.symm
    _ = _ := by rw [← restrict_comp, hs, restrict_id]

/-- A section of a subpresheaf is internally nondegenerate exactly when its
image in the ambient presheaf is nondegenerate. -/
theorem nondegenerate_subfunctor_iff {F : Aᵒᵖ ⥤ Type w} (S : Subfunctor F)
    {a : A} (x : S.toFunctor.obj (op a)) :
    E.Nondegenerate S.toFunctor x ↔ E.Nondegenerate F x.1 := by
  classical
  constructor
  · intro hx
    by_contra h
    obtain ⟨P, _, _⟩ := E.existsUnique_decomposition F x.1
    obtain ⟨⟨s, hs⟩⟩ := (E.negative_split _ P.isNegative).exists_splitEpi
    have hy : P.generator ∈ S.obj (op P.shape) :=
      E.restrict_section_of_decomposition P s hs ▸ S.map s.op x.2
    exact hx P.degeneracy ⟨P.generator, hy⟩
      (E.generator_degree_lt_of_degenerate P h) (Subtype.ext P.restrict_eq)
  · intro hx b f y hdeg h
    exact hx f y.1 hdeg (congrArg Subtype.val h)

variable [ModelCategory (Aᵒᵖ ⥤ Type (max w v))]
variable (I : RelativeCylinderData (Aᵒᵖ ⥤ Type (max w v)))
variable {F : Aᵒᵖ ⥤ Type (max w v)}

/-- The ambient relation on presheaf elements, using the actual lifted
representable boundary and the given cylinder. -/
def SectionBoundaryHomotopic {a : A} (x y : F.obj (op a)) : Prop :=
  I.BoundaryHomotopic (E.boundary a).uliftFunctorInclusion
    (uliftYonedaEquiv.symm x) (uliftYonedaEquiv.symm y)

/-- A thin subpresheaf has unique representatives whenever they exist, and
a section related to an ambient degenerate section is internally degenerate. -/
structure IsThin (S : Subfunctor F) : Prop where
  eq_of_boundaryHomotopic {a : A} (x y : S.toFunctor.obj (op a)) :
    E.SectionBoundaryHomotopic I x.1 y.1 → x = y
  degenerate_of_boundaryHomotopic {a : A} (x : S.toFunctor.obj (op a)) (y : F.obj (op a)) :
    E.SectionBoundaryHomotopic I x.1 y → ¬ E.Nondegenerate F y →
      ¬ E.Nondegenerate S.toFunctor x

private theorem isThin_iff_ambient (S : Subfunctor F) :
    E.IsThin I S ↔
      (∀ {a : A} {x y : F.obj (op a)}, x ∈ S.obj (op a) → y ∈ S.obj (op a) →
        E.SectionBoundaryHomotopic I x y → x = y) ∧
      (∀ {a : A} {x y : F.obj (op a)}, x ∈ S.obj (op a) →
        E.SectionBoundaryHomotopic I x y → ¬ E.Nondegenerate F y → ¬ E.Nondegenerate F x) := by
  constructor
  · intro h
    exact ⟨fun hx hy hxy => congrArg Subtype.val (h.eq_of_boundaryHomotopic ⟨_, hx⟩ ⟨_, hy⟩ hxy),
      fun hx hxy hy hnx => h.degenerate_of_boundaryHomotopic ⟨_, hx⟩ _ hxy hy
        ((E.nondegenerate_subfunctor_iff S ⟨_, hx⟩).2 hnx)⟩
  · rintro ⟨hEq, hDeg⟩
    exact ⟨fun x y hxy => Subtype.ext (hEq x.2 y.2 hxy),
      fun x _ hxy hy hx => hDeg x.2 hxy hy ((E.nondegenerate_subfunctor_iff S x).1 hx)⟩

/-- The union of a chain of thin subpresheaves supplies the upper bound in
the first Zorn argument. The empty chain is allowed. -/
theorem exists_maximal_isThin : ∃ S : Subfunctor F, Maximal (E.IsThin I) S := by
  apply zorn_le₀ {S | E.IsThin I S}
  intro c hc hchain
  let S := ⨆ T : c, T.1
  have belongs {a : A} {x : F.obj (op a)} (hx : x ∈ S.obj (op a)) :
      ∃ T : c, x ∈ T.1.obj (op a) := by
    simpa only [S, Subfunctor.iSup_obj, Set.mem_iUnion] using hx
  refine ⟨S, (E.isThin_iff_ambient I S).2 ⟨?_, ?_⟩, ?_⟩
  · intro a x y hx hy hxy
    obtain ⟨R, hx⟩ := belongs hx
    obtain ⟨T, hy⟩ := belongs hy
    rcases hchain.total R.2 T.2 with hRT | hTR
    · exact ((E.isThin_iff_ambient I T.1).1 (hc T.2)).1 (hRT _ hx) hy hxy
    · exact ((E.isThin_iff_ambient I R.1).1 (hc R.2)).1 hx (hTR _ hy) hxy
  · intro a x y hx hxy hy
    obtain ⟨R, hx⟩ := belongs hx
    exact ((E.isThin_iff_ambient I R.1).1 (hc R.2)).2 hx hxy hy
  · intro T hT
    exact le_iSup (fun T : c => T.1) ⟨T, hT⟩

/-- All restrictions of a section along its actual boundary lie in `S`. -/
def SectionBoundaryIn (S : Subfunctor F) {a : A} (x : F.obj (op a)) : Prop :=
  ∀ ⦃b : A⦄ (f : b ⟶ a), E.boundary a f → restrict F f x ∈ S.obj (op b)

omit [ModelCategory (Aᵒᵖ ⥤ Type (max w v))] in
/-- The pointwise condition is equivalent to factoring the actual boundary
restriction through the inclusion of `S`. -/
theorem sectionBoundaryIn_iff_factors (S : Subfunctor F) {a : A} (x : F.obj (op a)) :
    E.SectionBoundaryIn S x ↔
      ∃ q : (E.boundary a).uliftFunctor.{w} ⟶ S.toFunctor,
        q ≫ S.ι = (E.boundary a).uliftFunctorInclusion ≫ uliftYonedaEquiv.symm x := by
  constructor
  · intro hx
    let r : (E.boundary a).uliftFunctor.{w} ⟶ F :=
      (E.boundary a).uliftFunctorInclusion ≫ uliftYonedaEquiv.symm x
    have h : Subfunctor.range r ≤ S := by
      rintro b _ ⟨f, rfl⟩
      exact hx f.down.1 f.down.2
    exact ⟨Subfunctor.lift r h, Subfunctor.lift_ι r h⟩
  · rintro ⟨q, hq⟩ b f hf
    let g : (E.boundary a).uliftFunctor.{w}.obj (op b) := ULift.up ⟨f, hf⟩
    have he := ConcreteCategory.congr_hom (NatTrans.congr_app hq (op b)) g
    change (q.app (op b) g).1 = restrict F f x at he
    exact he ▸ (q.app (op b) g).2

omit [ModelCategory (Aᵒᵖ ⥤ Type (max w v))] in
private theorem mem_of_degenerate_of_sectionBoundaryIn {S : Subfunctor F}
    {a : A} {x : F.obj (op a)} (hx : E.SectionBoundaryIn S x) (hdeg : ¬ E.Nondegenerate F x) :
    x ∈ S.obj (op a) := by
  obtain ⟨P, _, _⟩ := E.existsUnique_decomposition F x
  obtain ⟨⟨s, hs⟩⟩ := (E.negative_split _ P.isNegative).exists_splitEpi
  have hb : E.boundary a s :=
    ⟨P.shape, E.generator_degree_lt_of_degenerate P hdeg, 𝟙 _, s, Category.id_comp _⟩
  have hP : P.generator ∈ S.obj (op P.shape) := E.restrict_section_of_decomposition P s hs ▸ hx s hb
  have hr : restrict F P.degeneracy P.generator ∈ S.obj (op a) := S.map P.degeneracy.op hP
  exact P.restrict_eq ▸ hr

private theorem sectionBoundaryIn_of_homotopic {S : Subfunctor F} {a : A}
    {x y : F.obj (op a)} (hx : E.SectionBoundaryIn S x) (hxy : E.SectionBoundaryHomotopic I x y) :
    E.SectionBoundaryIn S y := by
  obtain ⟨q, hq⟩ := (E.sectionBoundaryIn_iff_factors S x).1 hx
  exact (E.sectionBoundaryIn_iff_factors S y).2 ⟨q, hq.trans hxy.1⟩

/-- The relation on sections of a fibrant presheaf is an equivalence, for
each shape and its own actual boundary. -/
theorem sectionBoundaryHomotopic_equivalence [IsFibrant F]
    (mono_cof : ∀ {X Y : Aᵒᵖ ⥤ Type (max w v)} {f : X ⟶ Y}, Mono f → Cofibration f) (a : A) :
    Equivalence (E.SectionBoundaryHomotopic I (F := F) (a := a)) := by
  have h : Equivalence (I.BoundaryHomotopic (E.boundary a).uliftFunctorInclusion.{w} (X := F)) :=
    I.boundaryHomotopic_equivalence _ mono_cof
  exact ⟨fun _ => h.refl _, fun hh => h.symm hh, fun hh hh' => h.trans hh hh'⟩

private theorem eq_of_degenerate_of_sectionBoundaryHomotopic {a : A}
    {x y : F.obj (op a)} (hx : ¬ E.Nondegenerate F x) (hy : ¬ E.Nondegenerate F y)
    (h : E.SectionBoundaryHomotopic I x y) : x = y := by
  apply uliftYonedaEquiv.{w}.symm.injective
  apply E.eq_of_degenerate_of_boundaryHomotopic I _ _ h
  · simpa only [Equiv.apply_symm_apply] using hx
  · simpa only [Equiv.apply_symm_apply] using hy

private def adjoinSection (S : Subfunctor F) {a : A} (x : F.obj (op a)) : Subfunctor F :=
  S ⊔ Subfunctor.range (uliftYonedaEquiv.{w}.symm x)

omit [ModelCategory (Aᵒᵖ ⥤ Type (max w v))] in
private theorem eq_of_nondegenerate_mem_adjoin {S : Subfunctor F} {a b : A}
    {x : F.obj (op a)} {y : F.obj (op b)} (hb : E.SectionBoundaryIn S x)
    (hy : y ∈ (adjoinSection S x).obj (op b)) (hout : y ∉ S.obj (op b))
    (hn : E.Nondegenerate F y) : ∃ e : b = a, y = restrict F (eqToHom e) x := by
  obtain ⟨f, hf⟩ := hy.resolve_left hout
  change restrict F f.down x = y at hf
  have hpos := E.positive_of_restrict_nondegenerate F f.down hn hf
  by_cases hid : identities A f.down
  · obtain ⟨e, he⟩ := eqToHom_of_identity hid
    exact ⟨e, by rw [← he, hf]⟩
  · have hd := E.positive_degree f.down hpos hid
    exact (hout (hf ▸ hb f.down ⟨b, hd, 𝟙 b, f.down, Category.id_comp _⟩)).elim

/-- Any section whose boundary lies in a maximal thin subpresheaf has a
boundary-homotopic representative in that subpresheaf. -/
theorem exists_boundaryRepresentative_of_maximal_isThin [IsFibrant F]
    (mono_cof : ∀ {X Y : Aᵒᵖ ⥤ Type (max w v)} {f : X ⟶ Y}, Mono f → Cofibration f)
    {S : Subfunctor F} (hS : Maximal (E.IsThin I) S) {a : A} {x : F.obj (op a)}
    (hx : E.SectionBoundaryIn S x) :
    ∃ y : S.toFunctor.obj (op a), E.SectionBoundaryHomotopic I x y.1 := by
  classical
  have hrefl := (E.sectionBoundaryHomotopic_equivalence I (F := F) mono_cof a).refl x
  by_cases hdeg : E.Nondegenerate F x
  · by_contra hrep
    let T := adjoinSection S x
    have hST : S ≤ T := le_sup_left
    have hxT : x ∈ T.obj (op a) := Or.inr ⟨ULift.up (𝟙 a), restrict_id F x⟩
    have hThin := (E.isThin_iff_ambient I S).1 hS.1
    have hsymm {b : A} {y z : F.obj (op b)} (h : E.SectionBoundaryHomotopic I y z) :
        E.SectionBoundaryHomotopic I z y :=
      (E.sectionBoundaryHomotopic_equivalence I (F := F) mono_cof b).symm h
    have compare_nonDegenerate {b : A} {y z : F.obj (op b)}
        (hy : y ∈ T.obj (op b)) (hz : z ∈ T.obj (op b)) (hout : y ∉ S.obj (op b))
        (hny : E.Nondegenerate F y) (h : E.SectionBoundaryHomotopic I y z) : y = z := by
      obtain ⟨rfl, hyx⟩ := E.eq_of_nondegenerate_mem_adjoin hx hy hout hny
      rw [eqToHom_refl, restrict_id] at hyx
      subst y
      have hzs : z ∉ S.obj (op b) := fun hzS => hrep ⟨⟨z, hzS⟩, h⟩
      by_cases hnz : E.Nondegenerate F z
      · obtain ⟨e, hzx⟩ := E.eq_of_nondegenerate_mem_adjoin hx hz hzs hnz
        rw [eqToHom_refl, restrict_id] at hzx
        exact hzx.symm
      · exact (hzs (E.mem_of_degenerate_of_sectionBoundaryIn
          (E.sectionBoundaryIn_of_homotopic I hx h) hnz)).elim
    have compare_outside {b : A} {y z : F.obj (op b)}
        (hy : y ∈ T.obj (op b)) (hz : z ∈ T.obj (op b)) (hout : y ∉ S.obj (op b))
        (h : E.SectionBoundaryHomotopic I y z) : y = z := by
      by_cases hny : E.Nondegenerate F y
      · exact compare_nonDegenerate hy hz hout hny h
      · by_cases hnz : E.Nondegenerate F z
        · have hzs : z ∉ S.obj (op b) := fun hzS => hThin.2 hzS (hsymm h) hny hnz
          exact (compare_nonDegenerate hz hy hzs hnz (hsymm h)).symm
        · exact E.eq_of_degenerate_of_sectionBoundaryHomotopic I hny hnz h
    have hT : E.IsThin I T := (E.isThin_iff_ambient I T).2 ⟨?_, ?_⟩
    · exact hrep ⟨⟨x, hS.2 hT hST _ hxT⟩, hrefl⟩
    · intro b y z hy hz h
      by_cases hyS : y ∈ S.obj (op b)
      · by_cases hzS : z ∈ S.obj (op b)
        · exact hThin.1 hyS hzS h
        · exact (compare_outside hz hy hzS (hsymm h)).symm
      · exact compare_outside hy hz hyS h
    · intro b y z hy h hdz
      by_cases hyS : y ∈ S.obj (op b)
      · exact hThin.2 hyS h hdz
      · intro hny
        obtain ⟨rfl, hyx⟩ := E.eq_of_nondegenerate_mem_adjoin hx hy hyS hny
        rw [eqToHom_refl, restrict_id] at hyx
        subst y
        have hzS := E.mem_of_degenerate_of_sectionBoundaryIn
          (E.sectionBoundaryIn_of_homotopic I hx h) hdz
        exact hrep ⟨⟨z, hzS⟩, h⟩
  · exact ⟨⟨x, E.mem_of_degenerate_of_sectionBoundaryIn hx hdeg⟩, hrefl⟩

/-- The first Zorn step of Cisinski 5.1.7. There is a maximal thin
subpresheaf that represents every section whose actual boundary factors
through it, with the representation given by the source boundary relation. -/
theorem exists_maximalThin_with_boundaryRepresentatives [IsFibrant F]
    (mono_cof : ∀ {X Y : Aᵒᵖ ⥤ Type (max w v)} {f : X ⟶ Y}, Mono f → Cofibration f) :
    ∃ S : Subfunctor F, Maximal (E.IsThin I) S ∧
      ∀ (a : A) (x : F.obj (op a)) (q : (E.boundary a).uliftFunctor.{w} ⟶ S.toFunctor),
        q ≫ S.ι = (E.boundary a).uliftFunctorInclusion ≫ uliftYonedaEquiv.symm x →
        ∃ y : S.toFunctor.obj (op a), E.SectionBoundaryHomotopic I x y.1 := by
  obtain ⟨S, hS⟩ := E.exists_maximal_isThin I (F := F)
  exact ⟨S, hS, fun _ x q hq => E.exists_boundaryRepresentative_of_maximal_isThin I mono_cof hS
    ((E.sectionBoundaryIn_iff_factors S x).2 ⟨q, hq⟩)⟩

end LeanFormalizations.EilenbergZilber
