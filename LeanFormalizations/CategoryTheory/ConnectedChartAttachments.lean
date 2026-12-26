module

public import LeanFormalizations.CategoryTheory.BatchInversion
public import Mathlib.CategoryTheory.IsConnected
public import Mathlib.CategoryTheory.Category.Preorder

/-!
# Gluing interval attachments with connected support

A mark can occur in several local charts. A cocone on the attachments gives
one map on the attached interval for each occurrence. Naturality identifies
those maps along every comparison; nonempty connected support gives exactly
one global slot value. This is a strict colimit criterion, with no model
structure or assumption that the attaching maps are epimorphisms.
-/

public section
open CategoryTheory Limits
universe w u v t

namespace LeanFormalizations.ConnectedChartAttachments
open BatchInversion
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {M : Type u} [Category.{v} M] {R : Type w} [PartialOrder R] {D : R ⥤ M}
  {c : Cocone D} {W : Type t} {B E : M} {ψ : W → (B ⟶ c.pt)}

/-- Occurrences of the indexed marks in the unmarked cocone. Both compatibility
equations concern the very same marked map, not just an isomorphic source. -/
structure Marks (c : Cocone D) (ψ : W → (B ⟶ c.pt)) where
  visible : R → W → Prop
  upwards {a b i} : a ≤ b → visible a i → visible b i
  atChart (a) (i : {w // visible a w}) : B ⟶ D.obj a
  transition {a b} (h : a ⟶ b) (i) : atChart a i ≫ D.map h = atChart b ⟨i.val, upwards (leOfHom h) i.property⟩
  original (a i) : atChart a i ≫ c.ι.app a = ψ i.val

variable (m : Marks c ψ)
abbrev Marks.Index (a : R) := {i : W // m.visible a i}
abbrev Marks.Support (i : W) := {a : R // m.visible a i}
abbrev Marks.next {a b : R} (h : a ⟶ b) (i : m.Index a) : m.Index b :=
  ⟨i.val,m.upwards (leOfHom h) i.property⟩

/-- An occurrence with a least chart has connected support, even if distinct
upper charts have no common upper bound. -/
theorem connected_of_birth (i : W) (a : R) (birth : ∀ b, m.visible b i ↔ a ≤ b) : IsConnected (m.Support i) := by
  let z : m.Support i := ⟨a,(birth a).2 le_rfl⟩
  let _ : Nonempty (m.Support i) := ⟨z⟩
  apply IsConnected.of_constant_of_preserves_morphisms
  intro α F h b c
  have first (x : m.Support i) : z ⟶ x := homOfLE (show a ≤ x.val from (birth x.val).1 x.property)
  exact (h (first b)).symm.trans (h (first c))

variable [∀ a, HasCoproductsOfShape (m.Index a) M] [HasPushouts M] (j : B ⟶ E)
abbrev marksAt (a : R) := Sigma.desc (m.atChart a)
abbrev stage (a : R) := obj j (marksAt m a)
abbrev old (a : R) := unit j (marksAt m a)
abbrev slot (a : R) (i : m.Index a) := leg j (marksAt m a) i

theorem at_old (a : R) (i : m.Index a) : m.atChart a i ≫ old m j a = j ≫ slot m j a i := by
  simpa only [mark, Sigma.ι_comp_desc] using attaching j (marksAt m a) i

/-- Maps on the local pushouts preserve the old part and each indexed interval. -/
def stageMap {a b : R} (h : a ⟶ b) : stage m j a ⟶ stage m j b :=
  desc j (marksAt m a) (D.map h ≫ old m j b) (fun i ↦ slot m j b (m.next h i)) (by
    intro i; change (Sigma.ι _ i ≫ Sigma.desc _) ≫ _ = _
    rw [Sigma.ι_comp_desc, ← Category.assoc, m.transition]; exact at_old ..)

@[reassoc] theorem old_map {a b : R} (h : a ⟶ b) : old m j a ≫ stageMap m j h = D.map h ≫ old m j b := unit_desc ..
@[reassoc] theorem slot_map {a b : R} (h : a ⟶ b) (i : m.Index a) :
    slot m j a i ≫ stageMap m j h = slot m j b (m.next h i) := leg_desc ..

@[expose] def diagram : R ⥤ M where
  obj := stage m j
  map := stageMap m j
  map_id a := hom_ext j _ (by rw [old_map, D.map_id, Category.id_comp, Category.comp_id])
    (fun i ↦ by rw [slot_map, Category.comp_id])
  map_comp f g := hom_ext j _ (by
    rw [old_map, ← Category.assoc, old_map, Category.assoc, old_map, D.map_comp, Category.assoc])
    (fun i ↦ by rw [slot_map, ← Category.assoc, slot_map, slot_map])

variable [HasCoproductsOfShape W M]
abbrev total := obj j (Sigma.desc ψ)
abbrev oldTotal := unit j (Sigma.desc ψ)
abbrev slotTotal (i : W) := leg j (Sigma.desc ψ) i

/-- The specified comparison on the original chart and every local slot. -/
def compare (a : R) : stage m j a ⟶ total (ψ := ψ) j :=
  desc j (marksAt m a) (c.ι.app a ≫ oldTotal j) (fun i ↦ slotTotal j i.val) (by
    intro i; change (Sigma.ι _ i ≫ Sigma.desc _) ≫ _ = _
    rw [Sigma.ι_comp_desc, ← Category.assoc, m.original]
    simpa only [mark, Sigma.ι_comp_desc] using attaching j (Sigma.desc ψ) i.val)

@[reassoc] theorem old_compare (a : R) : old m j a ≫ compare m j a = c.ι.app a ≫ oldTotal j := unit_desc ..
@[reassoc] theorem slot_compare (a : R) (i : m.Index a) : slot m j a i ≫ compare m j a = slotTotal j i.val := leg_desc ..

@[expose] def cocone : Cocone (diagram m j) where
  pt := total (ψ := ψ) j
  ι := { app := compare m j
         naturality := fun a b h ↦ by
           change stageMap m j h ≫ compare m j b = compare m j a ≫ 𝟙 (total (ψ := ψ) j)
           rw [Category.comp_id]
           apply hom_ext j (marksAt m a)
           · rw [← Category.assoc]; change (old m j a ≫ stageMap m j h) ≫ compare m j b = old m j a ≫ compare m j a
             rw [old_map, Category.assoc, old_compare, c.w_assoc, old_compare]
           · intro i; rw [← Category.assoc]; change (slot m j a i ≫ stageMap m j h) ≫ compare m j b = slot m j a i ≫ compare m j a
             rw [slot_map, slot_compare, slot_compare] }

variable (s : Cocone (diagram m j))

/-- The part of a cocone coming from the original, unmodified charts. -/
private def basePart : Cocone D where
  pt := s.pt
  ι := { app := fun a ↦ old m j a ≫ s.ι.app a
         naturality := fun a b h ↦ by
           have w := s.w h
           change stageMap m j h ≫ s.ι.app b = s.ι.app a at w
           change D.map h ≫ old m j b ≫ s.ι.app b = (old m j a ≫ s.ι.app a) ≫ 𝟙 _
           rw [Category.comp_id, ← Category.assoc, ← old_map, Category.assoc, w] }

/-- The value on one occurrence of a specified interval. -/
private abbrev occurrence (i : W) (a : m.Support i) : E ⟶ s.pt :=
  slot m j a.val ⟨i,a.property⟩ ≫ s.ι.app a.val

omit [HasCoproductsOfShape W M] in
private theorem consistent (i : W) [IsPreconnected (m.Support i)] (a b : m.Support i) :
    occurrence m j s i a = occurrence m j s i b := by
  apply constant_of_preserves_morphisms (occurrence m j s i) _ a b
  intro x y h
  let k : x.val ⟶ y.val := homOfLE (leOfHom h)
  have e : stageMap m j k ≫ s.ι.app y.val = s.ι.app x.val := s.w k
  change slot m j x.val ⟨i,x.property⟩ ≫ s.ι.app x.val = _
  rw [← e, ← Category.assoc, slot_map]

variable (hc : IsColimit c) [∀ i, IsConnected (m.Support i)]

private abbrev pick (i : W) : m.Support i := Classical.arbitrary _

private def glue : total (ψ := ψ) j ⟶ s.pt :=
  desc j (Sigma.desc ψ) (hc.desc (basePart m j s)) (fun i ↦ occurrence m j s i (pick m i)) (by
    intro i; let a := pick m i
    let w : m.Index a.val := ⟨i,a.property⟩
    change (Sigma.ι _ i ≫ Sigma.desc ψ) ≫ _ = j ≫ slot m j a.val w ≫ s.ι.app a.val
    rw [Sigma.ι_comp_desc, ← show m.atChart a.val w ≫ c.ι.app a.val = ψ i from m.original ..,
      Category.assoc, hc.fac]
    change m.atChart a.val w ≫ old m j a.val ≫ s.ι.app a.val = _
    rw [← Category.assoc, at_old, Category.assoc])

private theorem glue_old : oldTotal (ψ := ψ) j ≫ glue m j s hc = hc.desc (basePart m j s) := unit_desc ..
private theorem glue_slot (i : W) : slotTotal (ψ := ψ) j i ≫ glue m j s hc = occurrence m j s i (pick m i) := leg_desc ..

/-- The global attachment is the colimit of the local attachments if every
original slot has nonempty connected support. No filteredness of `R` is required. -/
def isColimit : IsColimit (cocone m j) where
  desc s := glue m j s hc
  fac s a := by
    apply hom_ext j (marksAt m a)
    · change old m j a ≫ compare m j a ≫ glue m j s hc = old m j a ≫ s.ι.app a
      rw [← Category.assoc, old_compare, Category.assoc, glue_old, hc.fac]; rfl
    · intro i
      change slot m j a i ≫ compare m j a ≫ glue m j s hc = slot m j a i ≫ s.ι.app a
      rw [← Category.assoc, slot_compare, glue_slot]
      exact consistent m j s i.val _ ⟨a,i.property⟩
  uniq s f hf := by
    have e (a : R) : compare m j a ≫ f = s.ι.app a := hf a
    apply hom_ext j (Sigma.desc ψ)
    · rw [show unit j (Sigma.desc ψ) ≫ glue m j s hc = _ from glue_old ..]
      apply hc.hom_ext; intro a
      rw [hc.fac]; change c.ι.app a ≫ oldTotal j ≫ f = old m j a ≫ s.ι.app a
      rw [← Category.assoc, ← old_compare m j a, Category.assoc, e a]
    · intro i
      change slotTotal j i ≫ f = slotTotal j i ≫ glue m j s hc
      let a := pick m i
      have h := slot_compare m j a.val (⟨i,a.property⟩ : m.Index a.val)
      rw [glue_slot]; exact (congrArg (· ≫ f) h.symm).trans ((Category.assoc ..).trans (congrArg (slot m j a.val ⟨i,a.property⟩ ≫ ·) (e a.val)))

/-- The strict comparison with an independently chosen colimit. -/
def comparisonIso {d : Cocone (diagram m j)} (hd : IsColimit d) : total (ψ := ψ) j ≅ d.pt :=
  (isColimit m j hc).coconePointUniqueUpToIso hd

theorem original_comparisonIso {d : Cocone (diagram m j)} (hd : IsColimit d) (a : R) :
    c.ι.app a ≫ oldTotal j ≫ (comparisonIso m j hc hd).hom = old m j a ≫ d.ι.app a := by
  have e : compare m j a ≫ (comparisonIso m j hc hd).hom = d.ι.app a :=
    (isColimit m j hc).comp_coconePointUniqueUpToIso_hom hd a
  rw [← Category.assoc, ← old_compare m j a, Category.assoc, e]

theorem interval_comparisonIso {d : Cocone (diagram m j)} (hd : IsColimit d) (a : R) (i : m.Index a) :
    slotTotal (c := c) (ψ := ψ) j i.val ≫ (comparisonIso m j hc hd).hom = slot m j a i ≫ d.ι.app a := by
  have e : compare m j a ≫ (comparisonIso m j hc hd).hom = d.ι.app a :=
    (isColimit m j hc).comp_coconePointUniqueUpToIso_hom hd a
  rw [← slot_compare m j a i, Category.assoc, e]

end
end LeanFormalizations.ConnectedChartAttachments
