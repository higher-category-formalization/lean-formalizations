import test.CofinalityRestriction

/-!
# Relative section restriction for Issue 2

The pullback fixes the map to the base, and precomposition induces restriction.
The left and right section-space conditions are independent of the comma criterion.
The terminal-base test transports the previously verified horn-collapse homotopy.
-/

namespace HCF.RelativeSectionRestriction

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory MonoidalClosed
open scoped Simplicial


/-- The vertex of the mapping object represented by a simplicial map. -/
noncomputable def mapVertex {A D : SSet.{u}} (f : A ⟶ D) :
    𝟙_ SSet.{u} ⟶ (ihom A).obj D :=
  curry ((ρ_ A).hom ≫ f)

@[reassoc (attr := simp)]
theorem mapVertex_pre {A A' D : SSet.{u}} (i : A' ⟶ A) (f : A ⟶ D) :
    mapVertex f ≫ (pre i).app D = mapVertex (i ≫ f) := by
  rw [mapVertex, curry_pre_app, rightUnitor_naturality_assoc, mapVertex]

/-- The space of maps into the total space of p over the fixed base map f. -/
noncomputable abbrev relativeSections {A D E : SSet.{u}} (p : E ⟶ D) (f : A ⟶ D) :
    SSet.{u} :=
  pullback ((ihom A).map p) (mapVertex f)

noncomputable abbrev forgetSection {A D E : SSet.{u}} (p : E ⟶ D) (f : A ⟶ D) :
    relativeSections p f ⟶ (ihom A).obj E :=
  pullback.fst ((ihom A).map p) (mapVertex f)

/-- Restriction along a map of domains over a fixed base. -/
noncomputable def relativeRestriction {A A' D E : SSet.{u}} (p : E ⟶ D)
    {f : A ⟶ D} {f' : A' ⟶ D} (i : A' ⟶ A) (w : i ≫ f = f') :
    relativeSections p f ⟶ relativeSections p f' :=
  pullback.map ((ihom A).map p) (mapVertex f) ((ihom A').map p) (mapVertex f')
    ((pre i).app E) (𝟙 _) ((pre i).app D)
    ((pre i).naturality p) (by rw [mapVertex_pre, w, Category.id_comp])

@[reassoc (attr := simp)]
theorem relativeRestriction_forget {A A' D E : SSet.{u}} (p : E ⟶ D)
    {f : A ⟶ D} {f' : A' ⟶ D} (i : A' ⟶ A) (w : i ≫ f = f') :
    relativeRestriction p i w ≫ forgetSection p f' =
      forgetSection p f ≫ (pre i).app E := by
  exact pullback.lift_fst _ _ _

theorem relativeRestriction_id {A D E : SSet.{u}} (p : E ⟶ D) (f : A ⟶ D) :
    relativeRestriction p (𝟙 A) (Category.id_comp f) = 𝟙 (relativeSections p f) := by
  unfold relativeRestriction
  simp only [pre_id, NatTrans.id_app, pullback.map_id]

theorem relativeRestriction_comp {A A' A'' D E : SSet.{u}} (p : E ⟶ D)
    {f : A ⟶ D} {f' : A' ⟶ D} {f'' : A'' ⟶ D}
    (i : A' ⟶ A) (j : A'' ⟶ A') (w : i ≫ f = f') (w' : j ≫ f' = f'') :
    relativeRestriction p i w ≫ relativeRestriction p j w' =
      relativeRestriction p (j ≫ i) (by rw [Category.assoc, w, w']) := by
  unfold relativeRestriction
  rw [pullback.map_comp]
  simp only [pre_map, NatTrans.comp_app, Category.id_comp]

noncomputable abbrev sectionSpace {D E : SSet.{u}} (p : E ⟶ D) : SSet.{u} :=
  relativeSections p (𝟙 D)

/-- The restriction of sections along a map into the base of p. -/
noncomputable abbrev restrictSections {A D E : SSet.{u}} (f : A ⟶ D) (p : E ⟶ D) :
    sectionSpace p ⟶ relativeSections p f :=
  relativeRestriction p f (Category.comp_id f)

noncomputable def sectionsOverTerminalIso {A D E : SSet.{u}} (t : IsTerminal D)
    (p : E ⟶ D) (f : A ⟶ D) : relativeSections p f ≅ (ihom A).obj E where
  hom := forgetSection p f
  inv := pullback.lift (𝟙 _) (CartesianMonoidalCategory.toUnit _)
    ((IsTerminal.isTerminalObj (ihom A) _ t).hom_ext _ _)
  hom_inv_id := by
    apply pullback.hom_ext
    · simp only [relativeSections, forgetSection, Category.assoc, pullback.lift_fst,
        Category.comp_id, Category.id_comp]
    · exact CartesianMonoidalCategory.isTerminalTensorUnit.hom_ext _ _
  inv_hom_id := pullback.lift_fst _ _ _

theorem restrictionsOverTerminal {A A' D E : SSet.{u}} (t : IsTerminal D)
    (p : E ⟶ D) {f : A ⟶ D} {f' : A' ⟶ D}
    (i : A' ⟶ A) (w : i ≫ f = f') :
    relativeRestriction p i w ≫ (sectionsOverTerminalIso t p f').hom =
      (sectionsOverTerminalIso t p f).hom ≫ (pre i).app E :=
  relativeRestriction_forget p i w


/-- The right horns have positive index; the left horns omit the last index. -/
def RightFibrationLifting {D E : SSet.{u}} (p : E ⟶ D) : Prop :=
  ∀ (n : ℕ) (i : Fin (n + 2)), 0 < i → HasLiftingProperty Λ[n + 1, i].ι p

def LeftFibrationLifting {D E : SSet.{u}} (p : E ⟶ D) : Prop :=
  ∀ (n : ℕ) (i : Fin (n + 2)), i < Fin.last (n + 1) → HasLiftingProperty Λ[n + 1, i].ι p

def SectionRestrictionEquivalence {A D E : SSet.{u}} (f : A ⟶ D) (p : E ⟶ D) : Prop :=
  ∃ g : relativeSections p f ⟶ sectionSpace p,
    Nonempty (SSet.Homotopy (restrictSections f p ≫ g) (𝟙 _)) ∧
      Nonempty (SSet.Homotopy (g ≫ restrictSections f p) (𝟙 _))

/-- Section-space form of right cofinality, with an independent fibration condition. -/
def RightCofinalBySections {A D : SSet.{u}} (f : A ⟶ D) : Prop :=
  ∀ {E : SSet.{u}} (p : E ⟶ D), RightFibrationLifting p → SectionRestrictionEquivalence f p

/-- Section-space form of left cofinality, with an independent fibration condition. -/
def LeftCofinalBySections {A D : SSet.{u}} (f : A ⟶ D) : Prop :=
  ∀ {E : SSet.{u}} (p : E ⟶ D), LeftFibrationLifting p → SectionRestrictionEquivalence f p

private theorem terminalProjectionLifts {D K : SSet.{u}} (t : IsTerminal D)
    [SSet.KanComplex K] (p : K ⟶ D) (n : ℕ) (i : Fin (n + 2)) :
    HasLiftingProperty Λ[n + 1, i].ι p := by
  constructor
  intro a b sq
  obtain ⟨lift, hlift⟩ := SSet.KanComplex.hornFilling a
  exact ⟨⟨{
    l := lift
    fac_left := hlift.symm
    fac_right := t.hom_ext _ _
  }⟩⟩

theorem terminalProjectionRightAndLeft {D K : SSet.{u}} (t : IsTerminal D)
    [SSet.KanComplex K] (p : K ⟶ D) :
    RightFibrationLifting p ∧ LeftFibrationLifting p :=
  ⟨fun n i _ => terminalProjectionLifts t p n i,
    fun n i _ => terminalProjectionLifts t p n i⟩

open HCF.CofinalityRestriction

theorem hornCollapseSectionsHomotopyInverse (K : SSet.{u}) [SSet.KanComplex K]
    (p : K ⟶ Δ[0]) :
    ∃ g : relativeSections p hornCollapse ⟶ sectionSpace p,
      restrictSections hornCollapse p ≫ g = 𝟙 _ ∧
        Nonempty (SSet.Homotopy (g ≫ restrictSections hornCollapse p) (𝟙 _)) := by
  let t := SSet.stdSimplex.isTerminalObj₀
  let e := sectionsOverTerminalIso t p (𝟙 (Δ[0] : SSet.{u}))
  let e' := sectionsOverTerminalIso t p hornCollapse
  have h : restrictSections hornCollapse p ≫ e'.hom =
      e.hom ≫ (pre hornCollapse).app K :=
    restrictionsOverTerminal t p hornCollapse (Category.comp_id _)
  have hi : e.inv ≫ restrictSections hornCollapse p =
      (pre hornCollapse).app K ≫ e'.inv := by
    apply (cancel_mono e'.hom).1
    simp only [Category.assoc, h, Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.comp_id]
  obtain ⟨r, hr, ⟨H⟩⟩ := hornCollapseRestrictionHomotopyInverse K
  let g := e'.hom ≫ r ≫ e.inv
  refine ⟨g, ?_, ⟨?_⟩⟩
  · calc
      restrictSections hornCollapse p ≫ g =
          (restrictSections hornCollapse p ≫ e'.hom) ≫ r ≫ e.inv := by
            simp only [g, Category.assoc]
      _ = e.hom ≫ ((pre hornCollapse).app K ≫ r) ≫ e.inv := by
            rw [h]
            simp only [Category.assoc]
      _ = 𝟙 _ := by simp [hr]
  · refine { h := (e'.hom ▷ Δ[1]) ≫ H.h ≫ e'.inv
             h₀ := ?_
             h₁ := ?_
             rel := ?_ }
    · simp only [SSet.ι₀_comp_assoc, H.h₀_assoc, g, Category.assoc, hi]
      rfl
    · simp only [SSet.ι₁_comp_assoc, H.h₁_assoc, Category.id_comp, Iso.hom_inv_id]
      rfl
    · ext d ⟨⟨x, hx⟩, t⟩ <;> exact hx.elim


theorem hornCollapseKanSectionTest (K : SSet.{u}) [SSet.KanComplex K]
    (p : K ⟶ Δ[0]) :
    RightFibrationLifting p ∧ LeftFibrationLifting p ∧ SectionRestrictionEquivalence hornCollapse p := by
  obtain ⟨hR, hL⟩ := terminalProjectionRightAndLeft SSet.stdSimplex.isTerminalObj₀ p
  obtain ⟨g, h, h'⟩ := hornCollapseSectionsHomotopyInverse K p
  exact ⟨hR, hL, g, ⟨SSet.RelativeMorphism.Homotopy.ofEq
    (congrArg SSet.RelativeMorphism.botEquiv.symm h)⟩, h'⟩

#print axioms hornCollapseKanSectionTest

#print axioms relativeRestriction
#print axioms relativeRestriction_comp
#print axioms terminalProjectionRightAndLeft
#print axioms hornCollapseSectionsHomotopyInverse

end HCF.RelativeSectionRestriction
