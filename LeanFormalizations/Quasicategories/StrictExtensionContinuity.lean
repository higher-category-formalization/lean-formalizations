module

public import LeanFormalizations.Quasicategories.RelativeTargetComparison

/-!
# Inverse diagrams and limits of strict enriched extensions

An enriched diagram with a common source carries a strict relative extension
problem at every stage. Compatible object labels and prescribed functors give
the actual inverse diagram of strict extension spaces. Over a nonempty
supplied enriched colimit, compatible strict families glue using the
fixed-object mapping-space limit; the old-source triangle follows at any
stage, and the lower triangle follows by the actual colimit cocone legs.
The construction is natural under target comparison. This gives the limit
continuity required by the corrected proof of HTT A.3.2.24, printed p. 868.
-/

public section

open CategoryTheory Limits EnrichedCategory Opposite
open scoped Simplicial

universe u v w

namespace LeanFormalizations.Quasicategories.FixedFunctionMappingSpace

open RightMappingComparison
attribute [local instance] enrichedFunctorCategory

noncomputable section
set_option backward.isDefEq.respectTransparency false

variable {R A B C D : SCat.{u}} {kA : R ⟶ A} {kB : R ⟶ B} {p : C ⟶ D}
  {φA : A → C} {φB : B → C}

/-- The universal family of the strict extension space represents its actual
forgetful map. -/
theorem strictExtensionEquiv_id {k : A ⟶ B} {φ : B → C} (b : RelativeBoundary k p φ) :
    (strictExtensionEquiv b (strictExtensionSpace b) (𝟙 _)).val =
      represent φ (strictExtensionSpace b) (strictExtensionForget b) := by
  rw [strictExtensionEquiv_forget, Category.id_comp]

variable (f : A ⟶ B) (bA : RelativeBoundary kA p φA) (bB : RelativeBoundary kB p φB)
  (hφ : φB ∘ f.obj = φA) (hk : kA ≫ f = kB)
  (ho : bA.old = bB.old) (hl : bA.lower = f ≫ bB.lower)

/-- Restrict the actual strict extension along a source functor with the given
compatible labels and prescribed old and lower functors. -/
@[expose] def strictSourceMap : strictExtensionSpace bB ⟶ strictExtensionSpace bA :=
  strictExtensionOfMap bA (strictExtensionForget bB ≫ restriction f φB φA hφ) (by
    apply represent_hom_ext
    rw [represent_pre, represent_restriction, represent_constantMap, ← strictExtensionEquiv_id bB]
    change kA ≫ (f ≫ (strictExtensionEquiv bB (strictExtensionSpace bB) (𝟙 _)).val.val) =
      bA.old ≫ constantPower (strictExtensionSpace bB) C
    rw [← Category.assoc, hk, ho]
    exact (strictExtensionEquiv bB (strictExtensionSpace bB) (𝟙 _)).property.1) (by
    apply represent_hom_ext
    rw [represent_post, represent_restriction, represent_constantMap, ← strictExtensionEquiv_id bB]
    change (f ≫ (strictExtensionEquiv bB (strictExtensionSpace bB) (𝟙 _)).val.val) ≫
      powerMap (strictExtensionSpace bB) p = bA.lower ≫ constantPower (strictExtensionSpace bB) D
    rw [Category.assoc, hl, Category.assoc]
    exact congrArg (f ≫ ·) (strictExtensionEquiv bB (strictExtensionSpace bB) (𝟙 _)).property.2)

/-- The comparison on strict extension spaces has the original underlying
source restriction, with the prescribed object-label identification. -/
@[reassoc (attr := simp)] theorem strictSourceMap_forget :
    strictSourceMap f bA bB hφ hk ho hl ≫ strictExtensionForget bA =
      strictExtensionForget bB ≫ restriction f φB φA hφ := strictExtensionOfMap_forget ..

/-- At every parameter, restriction of the strict family is actual enriched
precomposition into the original powered target. -/
theorem strictSourceMap_family {T : SSet.{u}} (m : T ⟶ strictExtensionSpace bB) :
    (strictExtensionEquiv bA T (m ≫ strictSourceMap f bA bB hφ hk ho hl)).val.val =
      f ≫ (strictExtensionEquiv bB T m).val.val := by
  rw [strictExtensionEquiv_forget, strictExtensionEquiv_forget, Category.assoc,
    strictSourceMap_forget, ← Category.assoc, represent_restriction]

/-- The literal-composite case is exactly the original stage restriction. -/
theorem strictSourceMap_stage {b : RelativeBoundary (kA ≫ f) p φB} :
    strictSourceMap f (shrinkBoundary f b) b rfl rfl rfl rfl = stageRestriction f b := by
  apply strictExtension_hom_ext
  rw [strictSourceMap_forget, restriction_rfl, stageRestriction_forget]

/-- Identification of equal object labels commutes with source restriction. -/
theorem restriction_labelTransport {φ φ' : B → C} {ψ ψ' : A → C} (f : A ⟶ B)
    (h : φ ∘ f.obj = ψ) (h' : φ' ∘ f.obj = ψ') (e : φ = φ') (e' : ψ = ψ') :
    eqToHom (congrArg (space (C := B) (D := C)) e) ≫ restriction f φ' ψ' h' =
      restriction f φ ψ h ≫ eqToHom (congrArg (space (C := A) (D := C)) e') := by
  subst φ'
  subst ψ'
  simp only [eqToHom_refl, Category.id_comp, Category.comp_id]

/-- Identifying equal labels in a mapping space leaves the actual represented
functor unchanged. -/
theorem represent_labelTransport {φ ψ : A → C} (h : φ = ψ) {T : SSet.{u}} (m : T ⟶ space φ) :
    (represent ψ T (m ≫ eqToHom (congrArg (space (C := A) (D := C)) h))).val = (represent φ T m).val := by
  subst ψ
  simp only [eqToHom_refl, Category.comp_id]

section Target

variable {C' D' : SCat.{u}} {p' : C' ⟶ D'} {u₀ : C ⟶ C'} {v₀ : D ⟶ D'}
    (w : CommSq p u₀ v₀ p')
  (bA' : RelativeBoundary kA p' (u₀.obj ∘ φA)) (bB' : RelativeBoundary kB p' (u₀.obj ∘ φB))
  (hoA : bA'.old = bA.old ≫ u₀) (hlA : bA'.lower = bA.lower ≫ v₀)
  (hoB : bB'.old = bB.old ≫ u₀) (hlB : bB'.lower = bB.lower ≫ v₀)

/-- Source restriction and target comparison commute on the original strict
extension spaces with compatible prescribed boundary data. -/
theorem strictSourceMap_target (ho' : bA'.old = bB'.old) (hl' : bA'.lower = f ≫ bB'.lower) :
    strictTargetMap w bB bB' hoB hlB ≫
      strictSourceMap f bA' bB' (congrArg (u₀.obj ∘ ·) hφ) hk ho' hl' =
    strictSourceMap f bA bB hφ hk ho hl ≫ strictTargetMap w bA bA' hoA hlA := by
  apply strictExtension_hom_ext
  simp only [Category.assoc, strictSourceMap_forget, strictTargetMap_forget,
    strictSourceMap_forget_assoc, strictTargetMap_forget_assoc]
  exact congrArg (strictExtensionForget bB ≫ ·) (restriction_post f u₀ hφ).symm

end Target

section Diagram

variable {J : Type w} [Category.{v} J] (F : J ⥤ SCat.{u}) (R : SCat.{u}) (p : C ⟶ D)

/-- Prescribed relative boundary data on a diagram with a common source.
The old and lower diagrams are actual natural transformations; the target
object functions commute with the actual diagram arrows. -/
structure RelativeBoundaryDiagram where
  source : (Functor.const J).obj R ⟶ F
  labels : ∀ j : J, F.obj j → C
  labels_comp : ∀ {j k : J} (a : j ⟶ k), labels k ∘ (F.map a).obj = labels j
  old : R ⟶ C
  old_obj : ∀ j, old.obj = labels j ∘ (source.app j).obj
  lower : F ⟶ (Functor.const J).obj D
  lower_obj : ∀ j, (lower.app j).obj = p.obj ∘ labels j

namespace RelativeBoundaryDiagram

variable {F R p} (d : RelativeBoundaryDiagram F R p)

/-- The old-source legs commute with every diagram map. -/
theorem source_comp {j k : J} (a : j ⟶ k) : d.source.app j ≫ F.map a = d.source.app k := by
  have h := d.source.naturality a
  change 𝟙 R ≫ d.source.app k = _ at h
  rw [Category.id_comp] at h
  exact h.symm

/-- The prescribed lower functors commute with every diagram map. -/
theorem lower_comp {j k : J} (a : j ⟶ k) : F.map a ≫ d.lower.app k = d.lower.app j := by
  have h := d.lower.naturality a
  change _ = d.lower.app j ≫ 𝟙 D at h
  exact h.trans (Category.comp_id _)

/-- The actual strict extension boundary at an individual stage. -/
@[expose] def boundary (j : J) : RelativeBoundary (d.source.app j) p (d.labels j) where
  old := d.old
  old_obj := d.old_obj j
  lower := d.lower.app j
  lower_obj := d.lower_obj j

/-- The original restriction map associated to a diagram arrow. -/
@[expose] def stageMap {j k : J} (a : j ⟶ k) : strictExtensionSpace (d.boundary k) ⟶ strictExtensionSpace (d.boundary j) :=
  strictSourceMap (F.map a) (d.boundary j) (d.boundary k) (d.labels_comp a) (d.source_comp a) rfl (d.lower_comp a).symm

@[reassoc (attr := simp)] theorem stageMap_forget {j k : J} (a : j ⟶ k) :
    d.stageMap a ≫ strictExtensionForget (d.boundary j) =
      strictExtensionForget (d.boundary k) ≫ restriction (F.map a) (d.labels k) (d.labels j) (d.labels_comp a) :=
  strictSourceMap_forget ..

/-- The inverse diagram of actual strict extension spaces, using the original
source arrows, prescribed functors and compatible labels. -/
@[expose] def inverseDiagram : Jᵒᵖ ⥤ SSet.{u} where
  obj j := strictExtensionSpace (d.boundary j.unop)
  map a := d.stageMap a.unop
  map_id j := by
    apply strictExtension_hom_ext
    change d.stageMap (𝟙 j.unop) ≫ strictExtensionForget (d.boundary j.unop) = _
    rw [stageMap_forget, Category.id_comp]
    have e := restriction_congr (F.map_id j.unop) (φ := d.labels j.unop) (ψ := d.labels j.unop)
      (d.labels_comp (𝟙 j.unop)) rfl
    rw [e, restriction_id, Category.comp_id]
  map_comp a b := by
    apply strictExtension_hom_ext
    change d.stageMap (b.unop ≫ a.unop) ≫ _ = (d.stageMap a.unop ≫ d.stageMap b.unop) ≫ _
    rw [stageMap_forget, Category.assoc, stageMap_forget, stageMap_forget_assoc, restriction_comp]
    exact congrArg (strictExtensionForget _ ≫ ·) (restriction_congr (F.map_comp b.unop a.unop) _ _)

/-- The original projection to the underlying fixed-object spaces commutes
with inverse-diagram maps. -/
@[reassoc (attr := simp)] theorem inverseDiagram_forget {j k : J} (a : j ⟶ k) :
    d.inverseDiagram.map a.op ≫ strictExtensionForget (d.boundary j) =
      strictExtensionForget (d.boundary k) ≫ restriction (F.map a) (d.labels k) (d.labels j) (d.labels_comp a) :=
  d.stageMap_forget a

section Comparison

variable {C' D' : SCat.{u}} {p' : C' ⟶ D'} {u₀ : C ⟶ C'} {v₀ : D ⟶ D'} (w : CommSq p u₀ v₀ p')

/-- The relative boundary diagram changed by the actual target functors. -/
@[expose] def targetDiagram : RelativeBoundaryDiagram F R p' where
  source := d.source
  labels j := u₀.obj ∘ d.labels j
  labels_comp a := congrArg (u₀.obj ∘ ·) (d.labels_comp a)
  old := d.old ≫ u₀
  old_obj j := congrArg (u₀.obj ∘ ·) (d.old_obj j)
  lower := d.lower ≫ (Functor.const J).map v₀
  lower_obj j := by
    change v₀.obj ∘ (d.lower.app j).obj = _
    exact (congrArg (v₀.obj ∘ ·) (d.lower_obj j)).trans (targetLabel_eq w (d.labels j))

/-- Target comparison on the inverse diagram is stagewise actual strict
postcomposition and commutes with every original restriction map. -/
@[expose] def inverseTargetMap : d.inverseDiagram ⟶ (d.targetDiagram w).inverseDiagram where
  app j := strictTargetMap w (d.boundary j.unop) ((d.targetDiagram w).boundary j.unop) rfl rfl
  naturality {j k} a := by
    exact (strictSourceMap_target (F.map a.unop) (d.boundary k.unop) (d.boundary j.unop)
      (d.labels_comp a.unop) (d.source_comp a.unop) rfl (d.lower_comp a.unop).symm w
      ((d.targetDiagram w).boundary k.unop) ((d.targetDiagram w).boundary j.unop) rfl rfl rfl rfl rfl
      ((d.targetDiagram w).lower_comp a.unop).symm).symm

end Comparison

section Colimit

variable (c : Cocone F) {k : R ⟶ c.pt} {φ : c.pt → C} (b : RelativeBoundary k p φ)

/-- A supplied enriched cocone and global strict boundary compatible with the
original relative diagram data. -/
structure CompatibleCocone : Prop where
  source : ∀ j, d.source.app j ≫ c.ι.app j = k
  labels : ∀ j, colimitLabels c φ j = d.labels j
  old : d.old = b.old
  lower : ∀ j, d.lower.app j = c.ι.app j ≫ b.lower

variable {c b} (q : d.CompatibleCocone c b)

/-- The global strict extension restricts along each original cocone leg. -/
@[expose] def coneLeg (j : J) : strictExtensionSpace b ⟶ strictExtensionSpace (d.boundary j) :=
  strictSourceMap (c.ι.app j) (d.boundary j) b (q.labels j) (q.source j) q.old (q.lower j)

@[reassoc (attr := simp)] theorem coneLeg_forget (j : J) :
    d.coneLeg q j ≫ strictExtensionForget (d.boundary j) = strictExtensionForget b ≫
      restriction (c.ι.app j) φ (d.labels j) (q.labels j) := strictSourceMap_forget ..

/-- The restriction cone on the inverse strict extension diagram from the
supplied global extension space. -/
@[expose] def extensionCone : Cone d.inverseDiagram where
  pt := strictExtensionSpace b
  π :=
    { app := fun j ↦ d.coneLeg q j.unop
      naturality := fun {j k'} a ↦ by
        change 𝟙 _ ≫ d.coneLeg q k'.unop = d.coneLeg q j.unop ≫ d.stageMap a.unop
        rw [Category.id_comp]
        apply strictExtension_hom_ext
        rw [coneLeg_forget, Category.assoc, stageMap_forget, coneLeg_forget_assoc, restriction_comp]
        exact congrArg (strictExtensionForget b ≫ ·) (restriction_congr (c.w a.unop).symm _ _) }

/-- Convert compatible relative families to a cone on the actual mapping-space
colimit diagram from `FixedFamilyColimits` by forgetting triangles and
identifying the equal stage labels. -/
@[expose] def forgetCone (s : Cone d.inverseDiagram) : Cone (colimitMappingDiagram c φ) where
  pt := s.pt
  π :=
    { app := fun j ↦ s.π.app j ≫ strictExtensionForget (d.boundary j.unop) ≫
        eqToHom (congrArg (space (C := F.obj j.unop) (D := C)) (q.labels j.unop).symm)
      naturality := fun {j k'} a ↦ by
        let hφ := q.labels j.unop
        let hψ := q.labels k'.unop
        let h := d.labels_comp a.unop
        let h' := colimitLabels_comp c φ a.unop
        let e := eqToHom (congrArg (space (C := F.obj j.unop) (D := C)) hφ.symm)
        let e' := eqToHom (congrArg (space (C := F.obj k'.unop) (D := C)) hψ.symm)
        change 𝟙 s.pt ≫ (s.π.app k' ≫ strictExtensionForget (d.boundary k'.unop) ≫ e') =
          (s.π.app j ≫ strictExtensionForget (d.boundary j.unop) ≫ e) ≫
            restriction (F.map a.unop) _ _ h'
        rw [Category.id_comp, Category.assoc, Category.assoc,
          restriction_labelTransport (F.map a.unop) h h' hφ.symm hψ.symm, ← Category.assoc,
          ← d.stageMap_forget_assoc a.unop, ← Category.assoc (s.π.app j) (d.stageMap a.unop)]
        exact congrArg (· ≫ strictExtensionForget (d.boundary k'.unop) ≫ e') (s.w a).symm }

/-- The underlying global map obtained from the actual fixed-family colimit
mediator. -/
abbrev glueUnderlying (hc : IsColimit c) (s : Cone d.inverseDiagram) : s.pt ⟶ space φ :=
  glueFamily hc (d.forgetCone q s)

/-- The underlying global family restricts to each original strict family
as an actual enriched functor into the original powered target. -/
theorem glueUnderlying_family (hc : IsColimit c) (s : Cone d.inverseDiagram) (j : J) :
    c.ι.app j ≫ (represent φ s.pt (d.glueUnderlying q hc s)).val =
      (strictExtensionEquiv (d.boundary j) s.pt (s.π.app (op j))).val.val := by
  have h := glueFamily_fac hc (d.forgetCone q s) (op j)
  rw [colimitMappingCone_π] at h
  calc
    _ = (represent (colimitLabels c φ j) s.pt (d.glueUnderlying q hc s ≫ pre φ (c.ι.app j))).val :=
      (represent_pre (c.ι.app j) _).symm
    _ = (represent (colimitLabels c φ j) s.pt ((d.forgetCone q s).π.app (op j))).val :=
      congrArg (fun m ↦ (represent (colimitLabels c φ j) s.pt m).val) h
    _ = (represent (d.labels j) s.pt (s.π.app (op j) ≫ strictExtensionForget (d.boundary j))).val := by
      change (represent (colimitLabels c φ j) s.pt (s.π.app (op j) ≫ strictExtensionForget (d.boundary j) ≫
        eqToHom (congrArg (space (C := F.obj j) (D := C)) (q.labels j).symm))).val = _
      rw [← Category.assoc]
      exact represent_labelTransport (q.labels j).symm _
    _ = _ := congrArg Subtype.val (strictExtensionEquiv_forget (d.boundary j) s.pt (s.π.app (op j))).symm

/-- In a nonempty diagram, the global glued map has the prescribed source
restriction, as checked at any original stage. -/
theorem glueUnderlying_old [Nonempty J] (hc : IsColimit c) (s : Cone d.inverseDiagram) :
    d.glueUnderlying q hc s ≫ pre φ k = constantMap s.pt b.old b.old_obj := by
  apply represent_hom_ext
  rw [represent_pre, represent_constantMap]
  obtain ⟨j⟩ := (inferInstance : Nonempty J)
  change k ≫ (represent φ s.pt (d.glueUnderlying q hc s)).val = b.old ≫ constantPower s.pt C
  calc
    _ = (d.source.app j ≫ c.ι.app j) ≫ (represent φ s.pt (d.glueUnderlying q hc s)).val :=
      congrArg (· ≫ (represent φ s.pt (d.glueUnderlying q hc s)).val) (q.source j).symm
    _ = d.source.app j ≫ (c.ι.app j ≫ (represent φ s.pt (d.glueUnderlying q hc s)).val) := Category.assoc ..
    _ = d.source.app j ≫ (strictExtensionEquiv (d.boundary j) s.pt (s.π.app (op j))).val.val :=
      congrArg (d.source.app j ≫ ·) (d.glueUnderlying_family q hc s j)
    _ = d.old ≫ constantPower s.pt C := (strictExtensionEquiv (d.boundary j) s.pt (s.π.app (op j))).property.1
    _ = _ := congrArg (· ≫ constantPower s.pt C) q.old

/-- The global glued map has the prescribed lower image, verified on all
original cocone legs by the supplied enriched colimit universal property. -/
theorem glueUnderlying_lower (hc : IsColimit c) (s : Cone d.inverseDiagram) :
    d.glueUnderlying q hc s ≫ post φ p = constantMap s.pt b.lower b.lower_obj := by
  apply represent_hom_ext
  rw [represent_post, represent_constantMap]
  apply hc.hom_ext
  intro j
  change c.ι.app j ≫ ((represent φ s.pt (d.glueUnderlying q hc s)).val ≫ powerMap s.pt p) =
    c.ι.app j ≫ (b.lower ≫ constantPower s.pt D)
  rw [← Category.assoc, glueUnderlying_family, ← Category.assoc (c.ι.app j), ← q.lower]
  exact (strictExtensionEquiv (d.boundary j) s.pt (s.π.app (op j))).property.2

/-- Glue the original compatible strict families into the actual global
strict extension space. -/
@[expose] def glueExtension [Nonempty J] (hc : IsColimit c) (s : Cone d.inverseDiagram) :
    s.pt ⟶ strictExtensionSpace b :=
  strictExtensionOfMap b (d.glueUnderlying q hc s) (d.glueUnderlying_old q hc s) (d.glueUnderlying_lower q hc s)

@[reassoc (attr := simp)] theorem glueExtension_forget [Nonempty J] (hc : IsColimit c) (s : Cone d.inverseDiagram) :
    d.glueExtension q hc s ≫ strictExtensionForget b = d.glueUnderlying q hc s := strictExtensionOfMap_forget ..

/-- The glued strict family recovers each original stage of the cone. -/
theorem glueExtension_fac [Nonempty J] (hc : IsColimit c) (s : Cone d.inverseDiagram) (j : Jᵒᵖ) :
    d.glueExtension q hc s ≫ (d.extensionCone q).π.app j = s.π.app j := by
  change d.glueExtension q hc s ≫ d.coneLeg q j.unop = _
  apply strictExtension_hom_ext
  rw [Category.assoc, coneLeg_forget, ← Category.assoc, glueExtension_forget]
  apply represent_hom_ext
  rw [represent_restriction, glueUnderlying_family, strictExtensionEquiv_forget]

/-- Continuity of the strict extension diagram: the actual strict extensions
of the supplied nonempty enriched colimit are the limit of the diagram of
original strict extension spaces. -/
def extensionConeIsLimit [Nonempty J] (hc : IsColimit c) : IsLimit (d.extensionCone q) where
  lift := d.glueExtension q hc
  fac := d.glueExtension_fac q hc
  uniq s m hm := by
    apply strictExtension_hom_ext
    rw [glueExtension_forget]
    apply represent_hom_ext
    apply hc.hom_ext
    intro j
    have e := congrArg (· ≫ strictExtensionForget (d.boundary j)) (hm (op j))
    change (m ≫ d.coneLeg q j) ≫ strictExtensionForget (d.boundary j) = _ at e
    rw [Category.assoc, coneLeg_forget, ← Category.assoc] at e
    have h := congrArg (fun n ↦ (represent (d.labels j) s.pt n).val) e
    rw [represent_restriction] at h
    have h' := d.glueUnderlying_family q hc s j
    rw [strictExtensionEquiv_forget] at h'
    exact h.trans h'.symm

include q in
/-- A compatible global strict boundary supplies the actual limit, even when
limit existence has not been assumed in advance. -/
theorem hasLimit_inverseDiagram [Nonempty J] (hc : IsColimit c) : HasLimit d.inverseDiagram :=
  ⟨⟨d.extensionCone q, d.extensionConeIsLimit q hc⟩⟩

/-- Compare the strict extension of the supplied enriched colimit with the
chosen inverse limit of the original strict extension diagram. -/
@[expose] def extensionLimitIso [Nonempty J] [HasLimit d.inverseDiagram] (hc : IsColimit c) :
    strictExtensionSpace b ≅ limit d.inverseDiagram :=
  (limit.isoLimitCone ⟨d.extensionCone q, d.extensionConeIsLimit q hc⟩).symm

@[reassoc (attr := simp)] theorem extensionLimitIso_hom_π [Nonempty J] [HasLimit d.inverseDiagram]
    (hc : IsColimit c) (j : Jᵒᵖ) :
    (d.extensionLimitIso q hc).hom ≫ limit.π d.inverseDiagram j = d.coneLeg q j.unop :=
  limit.isoLimitCone_inv_π ⟨d.extensionCone q, d.extensionConeIsLimit q hc⟩ j

section TargetCone

variable {C' D' : SCat.{u}} {p' : C' ⟶ D'} {u₀ : C ⟶ C'} {v₀ : D ⟶ D'} (w : CommSq p u₀ v₀ p')

include q in
/-- A compatible global boundary remains compatible when both the diagram and
global boundary are changed by the original target square. -/
theorem CompatibleCocone.target : (d.targetDiagram w).CompatibleCocone c (targetBoundary w b) where
  source := q.source
  labels j := congrArg (u₀.obj ∘ ·) (q.labels j)
  old := congrArg (· ≫ u₀) q.old
  lower j := by
    change d.lower.app j ≫ v₀ = c.ι.app j ≫ (b.lower ≫ v₀)
    rw [q.lower, Category.assoc]

/-- The actual global strict target map commutes with each original restriction
in the relative extension cones. -/
theorem extensionCone_target (j : J) :
    strictTargetMap w b (targetBoundary w b) rfl rfl ≫ (d.targetDiagram w).coneLeg (q.target d w) j =
      d.coneLeg q j ≫ (d.inverseTargetMap w).app (op j) := by
  exact strictSourceMap_target (c.ι.app j) (d.boundary j) b (q.labels j) (q.source j) q.old (q.lower j) w
    ((d.targetDiagram w).boundary j) (targetBoundary w b) rfl rfl rfl rfl
    (q.target d w).old ((q.target d w).lower j)

/-- Under the actual limit isomorphisms, global target comparison is precisely
the limit of the original stagewise target comparison. -/
theorem extensionLimitIso_target [Nonempty J] [HasLimit d.inverseDiagram]
    [HasLimit (d.targetDiagram w).inverseDiagram] (hc : IsColimit c) :
    strictTargetMap w b (targetBoundary w b) rfl rfl ≫
      ((d.targetDiagram w).extensionLimitIso (q.target d w) hc).hom =
      (d.extensionLimitIso q hc).hom ≫ limMap (d.inverseTargetMap w) := by
  apply limit.hom_ext
  intro j
  rw [Category.assoc, extensionLimitIso_hom_π, Category.assoc, limMap_π, ← Category.assoc, extensionLimitIso_hom_π]
  exact d.extensionCone_target q w j.unop

end TargetCone

end Colimit

end RelativeBoundaryDiagram
end Diagram
end
end LeanFormalizations.Quasicategories.FixedFunctionMappingSpace
