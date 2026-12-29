module

public import Mathlib.AlgebraicTopology.SimplicialSet.Coskeletal
public import Mathlib.AlgebraicTopology.SimplicialSet.Subcomplex
public import Mathlib.AlgebraicTopology.SimplicialSet.Monoidal
public import Mathlib.CategoryTheory.Enriched.Basic

/-!
# Extension from the skeleton of a simplicial category

Riehl–Verity, [*Homotopy coherent adjunctions*, Observation 3.3.1](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/adjunctions.pdf#page=25)
and [Example 2.2.5](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/adjunctions.pdf#page=12).
In every hom take the simplices generated in degrees at most r by
restriction, identities and composition. Composition in high degrees
can introduce nondegenerate simplices. Restriction of an enriched
functor to this skeleton determines it uniquely for a locally
r-coskeletal target, and every such functor extends.

Mathlib [enriched functors](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Enriched/Basic.lean#L59-L99)
by Kim Morrison (copyright (c) 2021),
[monoidal structure](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/Monoidal.lean)
by Joël Riou and Jack McKoen (copyright (c) 2024 Joël Riou),
[nerve edges](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/Nerve.lean#L114-L235)
by Joël Riou (copyright (c) 2022),
[subcomplexes](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/Subcomplex.lean)
by Joël Riou (copyright (c) 2025),
[coskeletality](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/Coskeletal.lean#L222-L256)
by Mario Carneiro, Emily Riehl and Joël Riou (copyright (c) 2024 Emily Riehl),
and [right Kan extensions](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Functor/KanExtension/Basic.lean#L88-L115)
by Joël Riou (copyright (c) 2024). All rights reserved. Mathlib is licensed under
Apache-2.0 (see `LICENSES/Mathlib-Apache-2.0.txt`).
Original contributions are licensed under MIT OR Apache-2.0.
-/

@[expose] public section

open CategoryTheory EnrichedCategory MonoidalCategory Opposite
open scoped Simplicial

universe u v w

namespace LeanFormalizations

/-- An object in the enriched skeleton is just an object of the original category. -/
structure EnrichedSkeleton (r : ℕ) (C : Type u) where
  obj : C

namespace EnrichedSkeleton

variable {C : Type u} [EnrichedCategory SSet.{v} C] {D : Type w} [EnrichedCategory SSet.{v} D]
variable (r : ℕ)

/-- Closure rules inside the original simplicial category. -/
inductive Generated : ∀ {x y : C} {d : SimplexCategoryᵒᵖ},
    (x ⟶[SSet.{v}] y).obj d → Prop
  | low {x y d} (a : (x ⟶[SSet.{v}] y).obj d) (h : d.unop.len ≤ r) : Generated a
  | unit (x : C) {d} (p : (𝟙_ SSet.{v}).obj d) : Generated ((eId SSet x).app d p)
  | restrict {x y d d'} (i : d ⟶ d') {a : (x ⟶[SSet.{v}] y).obj d} :
      Generated a → Generated ((x ⟶[SSet] y).map i a)
  | comp {x y z d} {a : (x ⟶[SSet.{v}] y).obj d} {b : (y ⟶[SSet.{v}] z).obj d} :
      Generated a → Generated b → Generated ((eComp SSet x y z).app d (a, b))

def hom (x y : C) : (x ⟶[SSet.{v}] y).Subcomplex where
  obj _ := {a | Generated r a}
  map i _ ha := Generated.restrict i ha

/-- Minimal among all wide simplicial subcategories containing the low degrees. -/
theorem least (P : ∀ x y : C, (x ⟶[SSet.{v}] y).Subcomplex)
    (hl : ∀ x y d, d.unop.len ≤ r → ∀ a, a ∈ (P x y).obj d)
    (hu : ∀ x d p, (eId SSet x).app d p ∈ (P x x).obj d)
    (hc : ∀ x y z d a b, a ∈ (P x y).obj d → b ∈ (P y z).obj d →
      (eComp SSet x y z).app d (a, b) ∈ (P x z).obj d) (x y : C) : hom r x y ≤ P x y := by
  intro d a ha
  change Generated r a at ha
  induction ha with
  | low a h => exact hl _ _ _ h _
  | unit x p => exact hu _ _ _
  | restrict i _ ih => exact (P _ _).map i ih
  | comp _ _ ih jh => exact hc _ _ _ _ _ _ ih jh

instance enrichment : EnrichedCategory SSet.{v} (EnrichedSkeleton r C) where
  Hom x y := (hom r x.obj y.obj : SSet.{v})
  id x := SSet.Subcomplex.lift (eId SSet x.obj) (by
    rintro d _ ⟨p, rfl⟩
    exact Generated.unit x.obj p)
  comp x y z := SSet.Subcomplex.lift
    (((hom r x.obj y.obj).ι ⊗ₘ (hom r y.obj z.obj).ι) ≫ eComp SSet x.obj y.obj z.obj) (by
      rintro d _ ⟨⟨a, b⟩, rfl⟩
      exact Generated.comp a.property b.property)
  id_comp x y := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro a
    have eq := ConcreteCategory.congr_hom
      (congr_app (e_id_comp SSet x.obj y.obj) d) a.val
    exact Subtype.ext eq
  comp_id x y := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro a
    have eq := ConcreteCategory.congr_hom
      (congr_app (e_comp_id SSet x.obj y.obj) d) a.val
    exact Subtype.ext eq
  assoc w x y z := by
    apply NatTrans.ext
    funext d
    apply ConcreteCategory.hom_ext
    intro a
    let p : ((w.obj ⟶[SSet] x.obj) ⊗ (x.obj ⟶[SSet] y.obj) ⊗ (y.obj ⟶[SSet] z.obj)).obj d :=
      (a.1.val, a.2.1.val, a.2.2.val)
    have eq := ConcreteCategory.congr_hom
      (congr_app (e_assoc SSet w.obj x.obj y.obj z.obj) d) p
    exact Subtype.ext eq

/-- The simplicial subcategory inclusion, identity on the object labels. -/
def inclusion (C : Type u) [EnrichedCategory SSet.{v} C] :
    EnrichedFunctor SSet.{v} (EnrichedSkeleton r C) C where
  obj := obj
  map x y := (hom r x.obj y.obj).ι
  map_id _ := rfl
  map_comp _ _ _ := rfl

theorem bijective_low (x y : EnrichedSkeleton r C) {d : SimplexCategoryᵒᵖ}
    (hd : d.unop.len ≤ r) :
    Function.Bijective (((inclusion r C).map x y).app d) :=
  ⟨fun _ _ h ↦ Subtype.ext h, fun a ↦ ⟨⟨a, Generated.low a hd⟩, rfl⟩⟩

private theorem extend_hom {X Y : SSet.{v}} (A : X.Subcomplex)
    (ha : ∀ d : SimplexCategoryᵒᵖ, d.unop.len ≤ r → ∀ a, a ∈ A.obj d)
    (hy : SimplicialObject.IsCoskeletal Y r)
    (f : (A : SSet) ⟶ Y) : ∃! g : X ⟶ Y, A.ι ≫ g = f := by
  let L := (SimplexCategory.Truncated.inclusion r).op
  let i : L ⋙ (A : SSet) ⟶ L ⋙ X := Functor.whiskerLeft L A.ι
  have h (d) : IsIso (i.app d) := (isIso_iff_bijective _).mpr
    ⟨fun _ _ h ↦ Subtype.ext h, fun x ↦ ⟨⟨x, ha _ d.unop.property _⟩, rfl⟩⟩
  let : IsIso i := NatIso.isIso_of_isIso_app i
  let e := Y.homEquivOfIsRightKanExtension (𝟙 (L ⋙ Y)) X
  let e' := Y.homEquivOfIsRightKanExtension (𝟙 (L ⋙ Y)) (A : SSet)
  let j := Functor.whiskerLeft L f
  have he (g : X ⟶ Y) : A.ι ≫ g = f ↔ e g = inv i ≫ j := by
    rw [← e'.apply_eq_iff_eq, ← cancel_epi i, IsIso.hom_inv_id_assoc]
    change (i ≫ Functor.whiskerLeft L g) ≫ 𝟙 _ = j ≫ 𝟙 _ ↔
      i ≫ Functor.whiskerLeft L g ≫ 𝟙 _ = j
    simp
  exact ⟨e.symm (inv i ≫ j), (he _).mpr (e.apply_symm_apply _),
    fun g hg ↦ e.apply_eq_iff_eq.mp (((he g).mp hg).trans (e.apply_symm_apply _).symm)⟩

private theorem ext_low {X Y : SSet.{v}} (hy : SimplicialObject.IsCoskeletal Y r)
    {f g : X ⟶ Y} (e : ∀ d : SimplexCategoryᵒᵖ, d.unop.len ≤ r → ∀ a, f.app d a = g.app d a) :
    f = g := by
  apply Y.hom_ext_of_isRightKanExtension (𝟙 ((SimplexCategory.Truncated.inclusion r).op ⋙ Y))
  rw [Category.comp_id, Category.comp_id]
  apply NatTrans.ext
  funext d
  exact ConcreteCategory.hom_ext _ _ (e _ d.unop.property)

private theorem transport_map {A : Type u} [EnrichedCategory SSet.{v} A]
    {F G : EnrichedFunctor SSet.{v} A D} (e : F = G)
    (x y : A) (h : (F.obj x ⟶[SSet] F.obj y) = (G.obj x ⟶[SSet] G.obj y)) :
    F.map x y ≫ eqToHom h = G.map x y := by
  subst G
  simp

/-- Any locally r-coskeletal target admits a unique extension along the
actual enriched skeleton inclusion. Equality includes the object function. -/
theorem existsUnique_extension
    (hD : ∀ x y : D, SimplicialObject.IsCoskeletal (x ⟶[SSet.{v}] y) r)
    (F : EnrichedFunctor SSet.{v} (EnrichedSkeleton r C) D) :
    ∃! G : EnrichedFunctor SSet.{v} C D, (inclusion r C).comp SSet G = F := by
  let f (x : C) := F.obj ⟨x⟩
  have lifts (x y : C) : ∃! g : (x ⟶[SSet] y) ⟶ (f x ⟶[SSet] f y),
      (hom r x y).ι ≫ g = F.map ⟨x⟩ ⟨y⟩ :=
    extend_hom r (hom r x y) (fun _ hd a ↦ Generated.low a hd) (hD _ _) (F.map ⟨x⟩ ⟨y⟩)
  choose g hg using fun x y ↦ (lifts x y).exists
  have agree (x y : C) (d) (a : (x ⟶[SSet] y).obj d) (ha : Generated r a) :
      (g x y).app d a = (F.map ⟨x⟩ ⟨y⟩).app d ⟨a, ha⟩ :=
    ConcreteCategory.congr_hom (congr_app (hg x y) d) ⟨a, ha⟩
  have gi (x : C) : eId SSet x ≫ g x x = eId SSet (f x) := by
    apply ext_low r (hD _ _)
    intro d _ a
    have e := ConcreteCategory.congr_hom (congr_app (F.map_id ⟨x⟩) d) a
    exact (agree x x d _ (Generated.unit x a)).trans e
  have gc (x y z : C) : eComp SSet x y z ≫ g x z =
      (g x y ⊗ₘ g y z) ≫ eComp SSet (f x) (f y) (f z) := by
    apply ext_low r (hD _ _)
    rintro d hd ⟨a, b⟩
    have ha := Generated.low (r := r) a hd
    have hb := Generated.low (r := r) b hd
    let p : ((hom r x y : SSet) ⊗ (hom r y z : SSet)).obj d := (⟨a, ha⟩, ⟨b, hb⟩)
    have e := ConcreteCategory.congr_hom (congr_app (F.map_comp ⟨x⟩ ⟨y⟩ ⟨z⟩) d) p
    change (g x z).app d _ =
      (eComp SSet (f x) (f y) (f z)).app d ((g x y).app d a, (g y z).app d b)
    rw [agree x y d a ha, agree y z d b hb]
    exact (agree x z d _ (Generated.comp ha hb)).trans e
  let G : EnrichedFunctor SSet.{v} C D := ⟨f, g, gi, gc⟩
  refine ⟨G, ?_, ?_⟩
  · refine EnrichedFunctor.ext SSet (fun _ ↦ rfl) fun x y ↦ ?_
    exact (Category.comp_id ((hom r x.obj y.obj).ι ≫ g x.obj y.obj)).trans (hg x.obj y.obj)
  · intro H e
    have ho (x : C) : H.obj x = G.obj x :=
      congrArg (fun J : EnrichedFunctor SSet (EnrichedSkeleton r C) D ↦ J.obj ⟨x⟩) e
    refine EnrichedFunctor.ext SSet ho fun x y ↦ ?_
    apply (lifts x y).unique _ (hg x y)
    rw [← Category.assoc]
    exact transport_map e ⟨x⟩ ⟨y⟩ _

private theorem coskeletal_of_iso {X Y : SSet.{v}} (e : X ≅ Y)
    (h : SimplicialObject.IsCoskeletal Y r) : SimplicialObject.IsCoskeletal X r := by
  rw [SimplicialObject.isCoskeletal_iff_isIso]
  have he := (SimplicialObject.coskAdj (C := Type v) r).unit.naturality e.hom
  rw [Functor.id_map] at he
  let H := (SimplicialObject.truncation (C := Type v) r) ⋙ SimplicialObject.Truncated.cosk r
  have eq : (SimplicialObject.coskAdj (C := Type v) r).unit.app X =
      e.hom ≫ (SimplicialObject.coskAdj (C := Type v) r).unit.app Y ≫ H.map e.inv := by
    rw [← Category.assoc, he]
    rw [Category.assoc, ← H.map_comp, e.hom_inv_id, H.map_id, Category.comp_id]
  rw [eq]
  infer_instance

universe a b

/-- Observation 3.3.1. Every simplicial functor out of the enriched
2-skeleton extends uniquely when each target hom is a category nerve. -/
theorem nerve_extension {L : Type u} [EnrichedCategory SSet.{max a b} L]
    {K : Type w} [EnrichedCategory SSet.{max a b} K]
    (h : ∀ x y : K, ∃ A : Type a, ∃ _ : Category.{b} A,
      Nonempty ((x ⟶[SSet] y) ≅ nerve A))
    (F : EnrichedFunctor SSet.{max a b} (EnrichedSkeleton 2 L) K) :
    ∃! G : EnrichedFunctor SSet.{max a b} L K, (inclusion 2 L).comp SSet G = F := by
  apply existsUnique_extension 2 _ F
  intro x y
  obtain ⟨A, c, ⟨e⟩⟩ := h x y
  exact coskeletal_of_iso 2 e inferInstance

/-- Failure of the composition equation rules out even a single filler. -/
theorem triangle_exists_iff {A : Type a} [Category.{b} A] {x y z : A}
    (f : x ⟶ y) (g : y ⟶ z) (h : x ⟶ z) :
    (∃ t : (nerve A) _⦋2⦌, (nerve A).δ 2 t = ComposableArrows.mk₁ f ∧
      (nerve A).δ 0 t = ComposableArrows.mk₁ g ∧
      (nerve A).δ 1 t = ComposableArrows.mk₁ h) ↔ f ≫ g = h := by
  constructor
  · rintro ⟨t, h₂, h₀, h₁⟩
    exact (nerve.nonempty_compStruct_iff f g h).mp ⟨SSet.Edge.CompStruct.mk t h₂ h₀ h₁⟩
  · rintro rfl
    exact ⟨ComposableArrows.mk₂ f g, nerve.δ₂_mk₂_eq f g, nerve.δ₀_mk₂_eq f g, nerve.δ₁_mk₂_eq f g⟩

/-- The three prescribed faces bound a unique actual simplex exactly
when the composite is the proposed diagonal. -/
theorem triangle_iff {A : Type a} [Category.{b} A] {x y z : A}
    (f : x ⟶ y) (g : y ⟶ z) (h : x ⟶ z) :
    (∃! t : (nerve A) _⦋2⦌, (nerve A).δ 2 t = ComposableArrows.mk₁ f ∧
      (nerve A).δ 0 t = ComposableArrows.mk₁ g ∧
      (nerve A).δ 1 t = ComposableArrows.mk₁ h) ↔ f ≫ g = h := by
  constructor
  · exact fun ht ↦ (triangle_exists_iff f g h).mp ht.exists
  · rintro rfl
    refine ⟨ComposableArrows.mk₂ f g,
      ⟨nerve.δ₂_mk₂_eq f g, nerve.δ₀_mk₂_eq f g, nerve.δ₁_mk₂_eq f g⟩, ?_⟩
    intro t ht
    apply (Nerve.strictSegal A).spineInjective
    apply SSet.Path.ext'
    intro i
    change (nerve A).map (SimplexCategory.mkOfSucc i).op t =
      (nerve A).map (SimplexCategory.mkOfSucc i).op (ComposableArrows.mk₂ f g)
    match i with
    | 0 =>
      rw [SimplexCategory.mkOfSucc_zero_eq_δ]
      exact ht.1.trans (nerve.δ₂_mk₂_eq f g).symm
    | 1 =>
      rw [SimplexCategory.mkOfSucc_one_eq_δ]
      exact ht.2.1.trans (nerve.δ₀_mk₂_eq f g).symm

/-- With vertices and arrows decoded by Mathlib's nerve equivalences,
the criterion applies directly to three edges with the given endpoints. -/
theorem edges_iff {A : Type a} [Category.{b} A] {x y z : (nerve A) _⦋0⦌}
    (f : (nerve A).Edge x y) (g : (nerve A).Edge y z) (h : (nerve A).Edge x z) :
    (∃! t : (nerve A) _⦋2⦌, (nerve A).δ 2 t = f.edge ∧
      (nerve A).δ 0 t = g.edge ∧ (nerve A).δ 1 t = h.edge) ↔
        (nerve.homEquiv f : nerveEquiv x ⟶ nerveEquiv y) ≫ nerve.homEquiv g =
          nerve.homEquiv h := by
  have recovers {a b : (nerve A) _⦋0⦌} (e : (nerve A).Edge a b) :
      ComposableArrows.mk₁ (nerve.homEquiv e) = e.edge :=
    congrArg SSet.Edge.edge (nerve.homEquiv.symm_apply_apply e)
  simpa only [recovers] using
    triangle_iff (nerve.homEquiv f) (nerve.homEquiv g) (nerve.homEquiv h)

end EnrichedSkeleton

end LeanFormalizations
