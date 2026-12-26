module

public import LeanFormalizations.CategoryTheory.PresheafCylinderUnions
public import LeanFormalizations.CategoryTheory.RelativeIntervalFactorModel
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products

/-!
# Cylinders that fix a presheaf boundary

The cylinder used in Cisinski, *Higher Categories and Homotopical Algebra*,
5.1.4 is obtained by collapsing the cylinder on the boundary along its
projection. Its two endpoints and its projection are the actual maps of this
pushout, interpreted in the induced model category under the boundary.
-/

@[expose] public section

open CategoryTheory Limits HomotopicalAlgebra

universe u v

namespace LeanFormalizations.PresheafCylinder

variable {C : Type u} [Category.{v} C]

/-- The data from an exact cylinder and a model as in 5.1.1 used to form
relative cylinders. The model supplies the weak-equivalence projection. -/
structure RelativeCylinderData (C : Type u) [Category.{v} C] [ModelCategory C] where
  cylinder : C ⥤ C
  endpoint₀ : 𝟭 C ⟶ cylinder
  endpoint₁ : 𝟭 C ⟶ cylinder
  projection : cylinder ⟶ 𝟭 C
  endpoint₀_projection (A : C) : endpoint₀.app A ≫ projection.app A = 𝟙 A
  endpoint₁_projection (A : C) : endpoint₁.app A ≫ projection.app A = 𝟙 A
  weakEquivalence_projection (A : C) : WeakEquivalence (projection.app A)
  mono_map {A B : C} (j : A ⟶ B) [Mono j] : Mono (cylinder.map j)
  mono_boundary (A : C) : Mono (coprod.desc (endpoint₀.app A) (endpoint₁.app A))
  pullback₀ {A B : C} (j : A ⟶ B) [Mono j] :
    IsPullback (endpoint₀.app A) j (cylinder.map j) (endpoint₀.app B)
  pullback₁ {A B : C} (j : A ⟶ B) [Mono j] :
    IsPullback (endpoint₁.app A) j (cylinder.map j) (endpoint₁.app B)

namespace RelativeCylinderData

noncomputable section

variable [ModelCategory C] (I : RelativeCylinderData C) {A B : C} (j : A ⟶ B)

private theorem collapse_pushout
    {K V E Y A Q P : C} {k : K ⟶ V} {s : K ⟶ E} {t : V ⟶ Y} {b : E ⟶ Y}
    {p : V ⟶ A} {e : E ⟶ Q} {a : A ⟶ Q} {ι : Y ⟶ P} {i : A ⟶ P}
    (h : k ≫ t = s ≫ b) (hQ : IsPushout s (k ≫ p) e a) (hP : IsPushout t p ι i)
    (m : Q ⟶ P) (hmA : a ≫ m = i) (hmE : e ≫ m = b ≫ ι) :
    IsPushout (pushout.desc t b h)
      (pushout.desc (p ≫ a) e (by simpa only [← Category.assoc] using hQ.w.symm)) ι m := by
  let d := pushout.desc (p ≫ a) e (by simpa only [← Category.assoc] using hQ.w.symm)
  let c := pushout.desc t b h
  change IsPushout c d ι m
  have top := (IsPushout.of_hasPushout k s).flip
  have left : IsPushout (pushout.inl k s) p d a :=
    (show IsPushout s (k ≫ p) (pushout.inr k s ≫ d) a by simpa [d] using hQ).of_top
      (by simp [d]) top
  have outer : IsPushout (pushout.inl k s ≫ c) p ι (a ≫ m) := by
    simpa only [c, pushout.inl_desc, hmA] using hP
  refine outer.of_left (pushout.hom_ext ?_ ?_) left
  · simp [c, d, hmA, hP.w]
  · simp [c, d, hmE]

private theorem fold_pushout {R S Q : C} {f : R ⟶ S} {l r : S ⟶ Q}
    (h : IsPushout f f l r) :
    IsPushout (coprod.map f f) (coprod.desc (𝟙 R) (𝟙 R)) (coprod.desc l r) (f ≫ l) := by
  have w : coprod.map f f ≫ coprod.desc l r = coprod.desc (𝟙 R) (𝟙 R) ≫ f ≫ l := by
    apply coprod.hom_ext <;> simp [← h.w]
  refine IsPushout.of_isColimit' ⟨w⟩ ?_
  refine PushoutCocone.IsColimit.mk w (fun s ↦ h.desc (coprod.inl ≫ s.inl)
    (coprod.inr ≫ s.inl) ?_) ?_ ?_ ?_
  · have hl := (coprod.inl : R ⟶ R ⨿ R) ≫= s.condition
    have hr := (coprod.inr : R ⟶ R ⨿ R) ≫= s.condition
    simp only [coprod.inl_map_assoc, coprod.inr_map_assoc, coprod.inl_desc_assoc,
      coprod.inr_desc_assoc, Category.id_comp] at hl hr
    simpa only [Category.assoc] using hl.trans hr.symm
  · intro s
    apply coprod.hom_ext <;> simp
  · intro s
    have hl := (coprod.inl : R ⟶ R ⨿ R) ≫= s.condition
    simpa only [coprod.inl_map_assoc, coprod.inl_desc_assoc, Category.id_comp,
      Category.assoc, IsPushout.inl_desc] using hl
  · intro s m hm₁ _
    apply h.hom_ext
    · have hl := (coprod.inl : S ⟶ S ⨿ S) ≫= hm₁
      simpa only [coprod.inl_desc_assoc, IsPushout.inl_desc] using hl
    · have hr := (coprod.inr : S ⟶ S ⨿ S) ≫= hm₁
      simpa only [coprod.inr_desc_assoc, IsPushout.inr_desc] using hr

/-- The actual cylinder on `B` with its cylinder on `A` collapsed to `A`. -/
abbrev collapse : C := pushout (I.cylinder.map j) (I.projection.app A)

/-- The boundary marking in the collapsed cylinder. -/
abbrev boundary : A ⟶ I.collapse j := pushout.inr _ _

/-- The map from the cylinder before the boundary is collapsed. -/
abbrev cylinderInclusion : I.cylinder.obj B ⟶ I.collapse j := pushout.inl _ _

/-- The projection that restricts to the original cylinder projection and boundary inclusion. -/
def collapseProjection : I.collapse j ⟶ B :=
  pushout.desc (I.projection.app B) j (by
    simpa only [Functor.id_map] using I.projection.naturality j)

/-- The two prescribed endpoint maps regarded under the boundary. -/
def relativeEndpoint (e : 𝟭 C ⟶ I.cylinder) (he : e.app A ≫ I.projection.app A = 𝟙 A) :
    Under.mk j ⟶ Under.mk (I.boundary j) :=
  Under.homMk (e.app B ≫ I.cylinderInclusion j) (by
    change j ≫ e.app B ≫ I.cylinderInclusion j = I.boundary j
    have h := e.naturality j
    change j ≫ e.app B = e.app A ≫ I.cylinder.map j at h
    rw [← Category.assoc, h, Category.assoc, pushout.condition]
    simp [← Category.assoc, he])

variable (mono_cof : ∀ {X Y : C} {f : X ⟶ Y}, Mono f → Cofibration f)

/-- Collapsing the boundary cylinder gives a weak-equivalence projection. -/
theorem collapseProjection_weakEquivalence
    (mono_cof : ∀ {X Y : C} {f : X ⟶ Y}, Mono f → Cofibration f) [Adhesive C] [Mono j] :
    WeakEquivalence (I.collapseProjection j) := by
  let a := I.endpoint₀.app A
  let b := I.endpoint₀.app B
  let t := I.cylinder.map j
  let h := I.pullback₀ j
  let c := pushout.desc t b h.w
  let m := b ≫ I.cylinderInclusion j
  have : Mono a := ⟨fun f g hfg ↦ by
    have h' := congrArg (fun q ↦ q ≫ I.projection.app A) hfg
    change (f ≫ a) ≫ I.projection.app A = (g ≫ a) ≫ I.projection.app A at h'
    have h'' : f ≫ 𝟙 A = g ≫ 𝟙 A := by
      simpa only [a, Category.assoc, I.endpoint₀_projection] using h'
    exact (Category.comp_id f).symm.trans (h''.trans (Category.comp_id g))⟩
  have : Mono b := ⟨fun f g hfg ↦ by
    have h' := congrArg (fun q ↦ q ≫ I.projection.app B) hfg
    change (f ≫ b) ≫ I.projection.app B = (g ≫ b) ≫ I.projection.app B at h'
    have h'' : f ≫ 𝟙 B = g ≫ 𝟙 B := by
      simpa only [b, Category.assoc, I.endpoint₀_projection] using h'
    exact (Category.comp_id f).symm.trans (h''.trans (Category.comp_id g))⟩
  have : Mono t := I.mono_map j
  have : Cofibration a := mono_cof inferInstance
  have : WeakEquivalence (I.projection.app A) := I.weakEquivalence_projection A
  have : WeakEquivalence (I.projection.app B) := I.weakEquivalence_projection B
  have : WeakEquivalence (𝟙 A) := (weakEquivalence_iff _).2 ((weakEquivalences C).id_mem A)
  have : WeakEquivalence (𝟙 B) := (weakEquivalence_iff _).2 ((weakEquivalences C).id_mem B)
  have : WeakEquivalence a := weakEquivalence_of_postcomp_of_fac (I.endpoint₀_projection A)
  have : WeakEquivalence b := weakEquivalence_of_postcomp_of_fac (I.endpoint₀_projection B)
  have : Cofibration c := mono_cof (mono_union_of_isPullback h)
  have : WeakEquivalence (pushout.inr a j) := inferInstance
  have : WeakEquivalence c := weakEquivalence_of_precomp_of_fac (pushout.inr_desc t b h.w)
  have hQ : IsPushout j (a ≫ I.projection.app A) (𝟙 B) j := by
    rw [show a ≫ I.projection.app A = 𝟙 A from I.endpoint₀_projection A]
    exact IsPushout.of_id_snd
  have hP := IsPushout.of_hasPushout t (I.projection.app A)
  have hmA : j ≫ m = I.boundary j :=
    Under.w (I.relativeEndpoint j I.endpoint₀ (I.endpoint₀_projection A))
  have sq := collapse_pushout h.w hQ hP m hmA (Category.id_comp _)
  have : WeakEquivalence m :=
    (weakEquivalence_iff _).2 (MorphismProperty.of_isPushout sq.flip (mem_trivialCofibrations c)).2
  apply weakEquivalence_of_precomp_of_fac (f := m) (fg := 𝟙 B)
  simp [m, b, collapseProjection, I.endpoint₀_projection B]

local instance (A : C) : ModelCategory (Under A) := RelativeInterval.underModel A

/-- The relative cylinder object under the given boundary, with its actual endpoints
and projection. -/
def relativeCylinder (mono_cof : ∀ {X Y : C} {f : X ⟶ Y}, Mono f → Cofibration f)
    [Adhesive C] [Mono j] : Cylinder (Under.mk j) where
  I := Under.mk (I.boundary j)
  i₀ := I.relativeEndpoint j I.endpoint₀ (I.endpoint₀_projection A)
  i₁ := I.relativeEndpoint j I.endpoint₁ (I.endpoint₁_projection A)
  π := Under.homMk (I.collapseProjection j) (by simp [collapseProjection])
  i₀_π := by
    apply Under.UnderMorphism.ext
    change (I.endpoint₀.app B ≫ I.cylinderInclusion j) ≫ I.collapseProjection j = 𝟙 B
    simp [Category.assoc, collapseProjection, I.endpoint₀_projection]
  i₁_π := by
    apply Under.UnderMorphism.ext
    change (I.endpoint₁.app B ≫ I.cylinderInclusion j) ≫ I.collapseProjection j = 𝟙 B
    simp [Category.assoc, collapseProjection, I.endpoint₁_projection]
  weakEquivalence_π := (RelativeInterval.under_classes _).2.2.mpr
    (I.collapseProjection_weakEquivalence j mono_cof)

set_option backward.isDefEq.respectTransparency false in
/-- The joint endpoint map is a cofibration in the model under the boundary. -/
theorem relativeCylinder_isGood [Adhesive C] [FinitaryExtensive C] [Mono j] :
    (I.relativeCylinder j mono_cof).IsGood := by
  let J := Under.mk j
  let Q := J ⨿ J
  let l : B ⟶ Q.right := (coprod.inl : J ⟶ Q).right
  let r : B ⟶ Q.right := (coprod.inr : J ⟶ Q).right
  let m : Q.right ⟶ I.collapse j := (I.relativeCylinder j mono_cof).i.right
  have hQ₀ : IsPushout j j l r :=
    IsPushout.of_isColimit (IsColimit.pushoutCoconeEquivBinaryCofanInverse (coprodIsCoprod J J))
  have hJl : j ≫ l = Q.hom := Under.w (coprod.inl : J ⟶ Q)
  have hQ := fold_pushout hQ₀
  rw [hJl] at hQ
  let t := I.cylinder.map j
  let b := coprod.desc (I.endpoint₀.app B) (I.endpoint₁.app B)
  have : Mono (I.cylinder.map j) := I.mono_map j
  have : Mono (coprod.desc (I.endpoint₀.app B) (I.endpoint₁.app B)) := I.mono_boundary B
  let h := isPullback_coprod_desc (I.pullback₀ j) (I.pullback₁ j)
  have hQ' : IsPushout (coprod.map j j)
      (coprod.desc (I.endpoint₀.app A) (I.endpoint₁.app A) ≫ I.projection.app A)
      (coprod.desc l r) Q.hom := by
    have e : coprod.desc (I.endpoint₀.app A) (I.endpoint₁.app A) ≫ I.projection.app A =
        coprod.desc (𝟙 A) (𝟙 A) := by
      apply coprod.hom_ext <;>
        simp [I.endpoint₀_projection A, I.endpoint₁_projection A]
    rw [← e] at hQ
    exact hQ
  have hmA : Q.hom ≫ m = I.boundary j := Under.w (I.relativeCylinder j mono_cof).i
  have hmE : coprod.desc l r ≫ m = b ≫ I.cylinderInclusion j := by
    apply coprod.hom_ext
    · have hl := congrArg Under.Hom.right (I.relativeCylinder j mono_cof).inl_i
      change l ≫ m = I.endpoint₀.app B ≫ I.cylinderInclusion j at hl
      simpa only [b, coprod.inl_desc_assoc] using hl
    · have hr := congrArg Under.Hom.right (I.relativeCylinder j mono_cof).inr_i
      change r ≫ m = I.endpoint₁.app B ≫ I.cylinderInclusion j at hr
      simpa only [b, coprod.inr_desc_assoc] using hr
  have sq := collapse_pushout h.w hQ' (IsPushout.of_hasPushout t (I.projection.app A)) m hmA hmE
  have hc : Cofibration (pushout.desc t b h.w) :=
    mono_cof (mono_union_of_isPullback (f := t) (g := b) h)
  refine ⟨(RelativeInterval.under_classes _).1.mpr ((cofibration_iff _).mpr ?_)⟩
  exact MorphismProperty.of_isPushout sq.flip hc.mem

/-- Cisinski's boundary equivalence of sections. The endpoints agree on the
specified boundary, and the homotopy restricts to the projection there. -/
def BoundaryHomotopic {X : C} (x y : B ⟶ X) : Prop :=
  j ≫ x = j ≫ y ∧ ∃ H : I.cylinder.obj B ⟶ X,
    I.endpoint₀.app B ≫ H = x ∧ I.endpoint₁.app B ≫ H = y ∧
      I.cylinder.map j ≫ H = I.projection.app A ≫ j ≫ x

set_option backward.isDefEq.respectTransparency false in
/-- The pushout that collapses the boundary cylinder identifies the actual
witnesses with left homotopies in the displayed cylinder under the boundary. -/
theorem boundaryHomotopic_iff_nonempty_leftHomotopy [Adhesive C] [Mono j] {X : C} {a : A ⟶ X}
    (f g : Under.mk j ⟶ Under.mk a) :
    I.BoundaryHomotopic j f.right g.right ↔
      Nonempty ((I.relativeCylinder j mono_cof).LeftHomotopy f g) := by
  constructor
  · rintro ⟨_, H, h₀, h₁, hA⟩
    let d := pushout.desc H a (hA.trans (congrArg (I.projection.app A ≫ ·) (Under.w f)))
    let k : Under.mk (I.boundary j) ⟶ Under.mk a := Under.homMk d (by simp [d])
    refine ⟨⟨k, Under.UnderMorphism.ext ?_, Under.UnderMorphism.ext ?_⟩⟩
    · change (I.endpoint₀.app B ≫ I.cylinderInclusion j) ≫ d = f.right
      simpa [Category.assoc, d] using h₀
    · change (I.endpoint₁.app B ≫ I.cylinderInclusion j) ≫ d = g.right
      simpa [Category.assoc, d] using h₁
  · rintro ⟨h⟩
    refine ⟨(Under.w f).trans (Under.w g).symm, I.cylinderInclusion j ≫ h.h.right,
      ?_, ?_, ?_⟩
    · exact (Category.assoc ..).symm.trans (congrArg Under.Hom.right h.h₀)
    · exact (Category.assoc ..).symm.trans (congrArg Under.Hom.right h.h₁)
    · rw [← Category.assoc, pushout.condition, Category.assoc]
      rw [show I.boundary j ≫ h.h.right = a from Under.w h.h,
        show j ≫ f.right = a from Under.w f]

private theorem isCofibrant_under {A B : C} (j : A ⟶ B) (hj : Cofibration j) :
    IsCofibrant (Under.mk j) := by
  let m : Under.mk (𝟙 A) ⟶ Under.mk j := Under.homMk j (Category.id_comp _)
  exact (isCofibrant_iff_of_isInitial m Under.mkIdInitial).2
    ((RelativeInterval.under_classes m).1.mpr hj)

private theorem isFibrant_under {A X : C} (a : A ⟶ X) [IsFibrant X] :
    IsFibrant (Under.mk a) := by
  let Z : Under A := Under.mk (terminal.from A)
  let toZ (Y : Under A) : Y ⟶ Z :=
    Under.homMk (terminal.from Y.right) (terminal.hom_ext _ _)
  have hZ : IsTerminal Z :=
    IsTerminal.ofUniqueHom toZ (fun _ _ ↦ Under.UnderMorphism.ext (terminal.hom_ext _ _))
  exact (isFibrant_iff_of_isTerminal (toZ (Under.mk a)) hZ).2
    ((RelativeInterval.under_classes _).2.1.mpr (show Fibration (terminal.from X) from inferInstance))

include mono_cof

/-- Over a fixed boundary, Cisinski's relation is precisely the model-category
left homotopy relation on the original morphisms under that boundary. -/
theorem boundaryHomotopic_iff_leftHomotopyRel [Adhesive C] [FinitaryExtensive C] [Mono j]
    {X : C} [IsFibrant X] {a : A ⟶ X} (f g : Under.mk j ⟶ Under.mk a) :
    I.BoundaryHomotopic j f.right g.right ↔ LeftHomotopyRel f g := by
  have : IsCofibrant (Under.mk j) := isCofibrant_under j (mono_cof inferInstance)
  have : IsFibrant (Under.mk a) := isFibrant_under a
  let P := I.relativeCylinder j mono_cof
  have : P.IsGood := I.relativeCylinder_isGood j mono_cof
  exact (I.boundaryHomotopic_iff_nonempty_leftHomotopy j mono_cof f g).trans
    ⟨fun ⟨h⟩ ↦ h.leftHomotopyRel, fun h ↦ ⟨h.leftHomotopy P⟩⟩

/-- Cisinski 5.1.4. Boundary homotopy is an equivalence relation on sections of a
fibrant object. The boundary may vary between equivalence classes. -/
theorem boundaryHomotopic_equivalence [Adhesive C] [FinitaryExtensive C] [Mono j]
    {X : C} [IsFibrant X] :
    Equivalence (I.BoundaryHomotopic j (X := X)) where
  refl x := ⟨rfl, I.projection.app B ≫ x,
    by simp [← Category.assoc, I.endpoint₀_projection],
    by simp [← Category.assoc, I.endpoint₁_projection],
    by simpa only [Category.assoc, Functor.id_map] using I.projection.naturality j =≫ x⟩
  symm {x y} h := by
    let f : Under.mk j ⟶ Under.mk (j ≫ x) := Under.homMk x rfl
    let g : Under.mk j ⟶ Under.mk (j ≫ x) := Under.homMk y h.1.symm
    exact (I.boundaryHomotopic_iff_leftHomotopyRel j mono_cof g f).2
      ((I.boundaryHomotopic_iff_leftHomotopyRel j mono_cof f g).1 h).symm
  trans {x y z} h k := by
    let f : Under.mk j ⟶ Under.mk (j ≫ x) := Under.homMk x rfl
    let g : Under.mk j ⟶ Under.mk (j ≫ x) := Under.homMk y h.1.symm
    let ℓ : Under.mk j ⟶ Under.mk (j ≫ x) := Under.homMk z (h.1.trans k.1).symm
    have : IsCofibrant (Under.mk j) := isCofibrant_under j (mono_cof inferInstance)
    exact (I.boundaryHomotopic_iff_leftHomotopyRel j mono_cof f ℓ).2
      (((I.boundaryHomotopic_iff_leftHomotopyRel j mono_cof f g).1 h).trans
        ((I.boundaryHomotopic_iff_leftHomotopyRel j mono_cof g ℓ).1 k))

/-- Cisinski 5.1.4. Any two cylinder choices give the same boundary relation
on the original sections, via the same model under their common boundary. -/
theorem boundaryHomotopic_iff_of_cylinder [Adhesive C] [FinitaryExtensive C] [Mono j]
    (J : RelativeCylinderData C) {X : C} [IsFibrant X] (x y : B ⟶ X) :
    I.BoundaryHomotopic j x y ↔ J.BoundaryHomotopic j x y := by
  have compare (K L : RelativeCylinderData C) (h : K.BoundaryHomotopic j x y) :
      L.BoundaryHomotopic j x y := by
    let f : Under.mk j ⟶ Under.mk (j ≫ x) := Under.homMk x rfl
    let g : Under.mk j ⟶ Under.mk (j ≫ x) := Under.homMk y h.1.symm
    exact (L.boundaryHomotopic_iff_leftHomotopyRel j mono_cof f g).2
      ((K.boundaryHomotopic_iff_leftHomotopyRel j mono_cof f g).1 h)
  exact ⟨compare I J, compare J I⟩

end

end RelativeCylinderData

end LeanFormalizations.PresheafCylinder
