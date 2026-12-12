module

public import LeanFormalizations.InfinityCosmos.SmotheringEquivalences

/-!
# Fibered equivalences from ambient equivalences

Riehl–Verity, *Elements of ∞-Category Theory*, Proposition 3.6.4(ii)
and Exercise 3.6.i. Use the isofibration property of the source projection
to replace the ambient inverse by a strictly commuting triangle. The lift
makes the transported counit lie over the base, and the left triangle
gives the same property for the unit. The smothering comparison then
lifts the resulting adjoint equivalence to the homotopy 2-category of
the enriched slice. For arbitrary inverse data we first apply Proposition
2.1.12, which may change the original counit.

The argument uses Mathlib's
[whiskering laws](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Basic.lean#L77-L113)
by Yuma Mizuno (copyright (c) 2021 Yuma Mizuno),
[strict bicategory equations](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Strict/Basic.lean#L37-L78)
by Yuma Mizuno (copyright (c) 2022 Yuma Mizuno), and
[adjointification](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Adjunction/Basic.lean#L241-L289)
and [transport of adjunctions](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Adjunction/Basic.lean#L374-L401)
by Yuma Mizuno and Fernando Chu (copyright (c) 2023 Yuma Mizuno). All rights reserved.
Mathlib is licensed under Apache-2.0 (see `LICENSES/Mathlib-Apache-2.0.txt`).
Original contributions are licensed under MIT OR Apache-2.0.
-/

@[expose] public section

open CategoryTheory Bicategory

universe u v w

namespace LeanFormalizations.InfinityCosmos

noncomputable section

namespace StrictSlice

variable {D : Type u} [Bicategory.{w, v} D] [Bicategory.Strict D]
    {B U V : D} {p : U ⟶ B} {q : V ⟶ B} {f : U ⟶ V} {g r : V ⟶ U}

/-- The isomorphism over the base determined by the counit. -/
def inverseProjectionIso (hf : f ≫ q = p) (ε : g ≫ f ≅ 𝟙 V) : g ≫ p ≅ q :=
  eqToIso (show g ≫ p = (g ≫ f) ≫ q by rw [Strict.assoc, hf]) ≪≫
    whiskerRightIso ε q ≪≫ eqToIso (Strict.id_comp q)

/-- The lift of the base isomorphism makes the transported counit fibered. -/
theorem counit_over (hf : f ≫ q = p) (ε : g ≫ f ≅ 𝟙 V)
    (hr : r ≫ p = q) (β : g ≅ r)
    (hβ : whiskerRightIso β p ≪≫ eqToIso hr = inverseProjectionIso hf ε) :
    (β.inv ▷ f ≫ ε.hom) ▷ q =
      eqToHom (show (r ≫ f) ≫ q = 𝟙 V ≫ q by rw [Strict.assoc, hf, hr, Strict.id_comp]) := by
  subst p
  have h := congrArg Iso.hom hβ
  simp only [inverseProjectionIso, Iso.trans_hom, eqToIso.hom, whiskerRightIso_hom,
    whiskerRight_comp, Strict.associator_eqToIso, eqToIso.inv, Category.assoc, eqToHom_trans] at h
  rw [comp_whiskerRight]
  apply (cancel_epi ((β.hom ▷ f) ▷ q)).mp
  simp
  apply (cancel_mono (eqToHom (Strict.id_comp q))).mp
  apply (cancel_epi (eqToHom (Strict.assoc g f q).symm)).mp
  simpa only [Category.assoc, eqToHom_trans] using h.symm

/-- Whisker the left triangle by the target projection and cancel the
projected counit to show that the unit lies over the base. -/
theorem unit_over (hf : f ≫ q = p) (hr : r ≫ p = q)
    (a : Bicategory.Adjunction f r)
    (hε : a.counit ▷ q =
      eqToHom (show (r ≫ f) ≫ q = 𝟙 V ≫ q by rw [Strict.assoc, hf, hr, Strict.id_comp])) :
    a.unit ▷ p = eqToHom (show 𝟙 U ≫ p = (f ≫ r) ≫ p by
      rw [Strict.id_comp, Strict.assoc, hr, hf]) := by
  subst p
  have h := congrArg (· ▷ q) a.left_triangle
  simp [leftZigzag, bicategoricalComp, hε, Strict.associator_eqToIso,
    Strict.leftUnitor_eqToIso, Strict.rightUnitor_eqToIso] at h
  rw [whiskerRight_comp]
  have t : a.unit ▷ f ▷ q = eqToHom (show (𝟙 U ≫ f) ≫ q = ((f ≫ r) ≫ f) ≫ q by
    rw [Strict.id_comp, Strict.assoc (f ≫ r), Strict.assoc, hr]) := by
    apply (cancel_mono (eqToHom (show ((f ≫ r) ≫ f) ≫ q = (f ≫ 𝟙 V) ≫ q by
      rw [Strict.assoc (f ≫ r), Strict.assoc, hr, Strict.comp_id]))).mp
    simpa only [eqToHom_trans] using h
  rw [t]
  simp [Strict.associator_eqToIso]

variable {P : MorphismProperty D} {X Y : StrictSlice P B}

/-- A 2-isomorphism over the base determines an isomorphism in the strict slice. -/
def isoOver {s t : X ⟶ Y} (e : s.left ≅ t.left)
    (h : e.hom ▷ Y.hom = eqToHom ((triangle s).trans (triangle t).symm)) : s ≅ t where
  hom := ⟨e.hom, h⟩
  inv := ⟨e.inv, by
    apply (cancel_epi (e.hom ▷ Y.hom)).mp
    rw [← comp_whiskerRight, e.hom_inv_id, id_whiskerRight, h, eqToHom_trans]
    rfl⟩
  hom_inv_id := cell_ext e.hom_inv_id
  inv_hom_id := cell_ext e.inv_hom_id

/-- An adjoint equivalence on the domains of two opposing triangles
lifts to the slice once its counit lies over the base. -/
def equivalenceOfCounitOver (s : X ⟶ Y) (t : Y ⟶ X)
    (a : Bicategory.Adjunction s.left t.left) [hu : IsIso a.unit] [hc : IsIso a.counit]
    (h : a.counit ▷ Y.hom = eqToHom ((triangle (t ≫ s)).trans (triangle (𝟙 Y)).symm)) :
    Bicategory.Equivalence X Y where
  hom := s
  inv := t
  unit := isoOver (@asIso _ _ _ _ a.unit hu) (unit_over (triangle s) (triangle t) a h)
  counit := isoOver (@asIso _ _ _ _ a.counit hc) h
  left_triangle := Iso.ext (cell_ext a.left_triangle)

end StrictSlice

namespace Slice

open HomotopyTwoCategory

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {K : InfinityCosmos C}
    {B : C} {p q : K.Slice B}

/-- A replacement of an ambient inverse by an isomorphic triangle, with
an adjoint equivalence in the strict slice on those arrows. -/
structure FiberedInverse (f : p ⟶ q) (g : of q.left ⟶ of p.left) where
  right : q ⟶ p
  iso : g ≅ ofHom right.left
  unit : 𝟙 (asObj p) ≅ asMap (ofHom f) ≫ asMap (ofHom right)
  counit : asMap (ofHom right) ≫ asMap (ofHom f) ≅ 𝟙 (asObj q)
  left_triangle : leftZigzagIso unit counit =
    λ_ (asMap (ofHom f)) ≪≫ (ρ_ (asMap (ofHom f))).symm

variable {f : p ⟶ q} {g : of q.left ⟶ of p.left}

namespace FiberedInverse

variable (s : FiberedInverse f g)

theorem triangle : s.right.left ≫ p.projection = q.projection :=
  Slice.triangle s.right

/-- The adjoint equivalence over the base in the homotopy 2-category. -/
def strictEquivalence : Bicategory.Equivalence (asObj p) (asObj q) :=
  ⟨asMap (ofHom f), asMap (ofHom s.right), s.unit, s.counit, s.left_triangle⟩

/-- Lift the whole strict-slice equivalence, keeping the same triangles. -/
theorem lift : ∃ d : Bicategory.Equivalence (of p) (of q),
    d.hom = ofHom f ∧ d.inv = ofHom s.right ∧
    mapEquivalence (comparisonTwoFunctor K B) d = s.strictEquivalence := by
  obtain ⟨d, h⟩ := createsFiberedEquivalence s.strictEquivalence
  exact ⟨d, congrArg Bicategory.Equivalence.hom h, congrArg Bicategory.Equivalence.inv h, h⟩

end FiberedInverse

/-- Rectify an adjoint equivalence without changing its forward map.
Forgetting the resulting slice adjunction gives exactly the transport
along the inverse of the lifted isomorphism. -/
theorem exists_fiberedInverse_of_adjunction (f : p ⟶ q)
    (a : Bicategory.Adjunction (ofHom f.left) g) [iu : IsIso a.unit] [ic : IsIso a.counit] :
    ∃ s : FiberedInverse f g,
      (forgetSlice K B).map₂ s.unit.hom = a.unit ≫ ofHom f.left ◁ s.iso.hom ∧
      (forgetSlice K B).map₂ s.counit.hom = s.iso.inv ▷ ofHom f.left ≫ a.counit ∧
      whiskerRightIso s.iso (ofHom p.projection) ≪≫ eqToIso s.triangle =
        StrictSlice.inverseProjectionIso (f := ofHom f.left) (q := ofHom q.projection)
          (p := ofHom p.projection) (triangle f) (asIso a.counit) ∧
      (forgetSlice K B).mapAdjunction s.strictEquivalence.adj =
        transportRightAdjoint a s.iso.symm := by
  have hf : ofHom f.left ≫ ofHom q.projection = ofHom p.projection := triangle f
  obtain ⟨r, hr, β, hβ⟩ := exists_liftIso_of_isofibration K p.prop
    (StrictSlice.inverseProjectionIso hf (asIso a.counit))
  let t : q ⟶ p := homMk r hr
  let a' := transportRightAdjoint a β.symm
  have hu : IsIso a'.unit := by
    change IsIso (a.unit ≫ ofHom f.left ◁ β.hom)
    infer_instance
  have hc : IsIso a'.counit := by
    change IsIso (β.inv ▷ ofHom f.left ≫ a.counit)
    infer_instance
  have he := StrictSlice.counit_over hf (asIso a.counit) hr β hβ
  let e := StrictSlice.equivalenceOfCounitOver (asMap (ofHom f)) (asMap (ofHom t)) a'
    (hu := hu) (hc := hc) he
  refine ⟨⟨t, β, e.unit, e.counit, e.left_triangle⟩, rfl, rfl, hβ, ?_⟩
  apply Bicategory.Adjunction.ext
  · rw [StrictPseudofunctor.mapAdjunction_unit']
    exact (Category.id_comp _).trans (Category.comp_id a'.unit)
  · rw [StrictPseudofunctor.mapAdjunction_counit']
    exact (Category.id_comp _).trans (Category.comp_id a'.counit)

/-- Proposition 3.6.4(ii). An arbitrary ambient equivalence pair yields a
fibered equivalence, retaining the given forward triangle and replacing
the inverse by an isomorphic one. -/
theorem reflectsEquivalence (f : p ⟶ q)
    (η : 𝟙 (of p.left) ≅ ofHom f.left ≫ g) (ε : g ≫ ofHom f.left ≅ 𝟙 (of q.left)) :
    ∃ (s : FiberedInverse f g) (d : Bicategory.Equivalence (of p) (of q)),
      s.right.left ≫ p.projection = q.projection ∧
      s.strictEquivalence.hom = asMap (ofHom f) ∧
      s.strictEquivalence.inv = asMap (ofHom s.right) ∧
      d.hom = ofHom f ∧ d.inv = ofHom s.right ∧
      mapEquivalence (comparisonTwoFunctor K B) d = s.strictEquivalence := by
  let e := Bicategory.Equivalence.mkOfAdjointifyCounit η ε
  obtain ⟨s, _, _⟩ := exists_fiberedInverse_of_adjunction f (g := g) e.adj
    (iu := e.unit.isIso_hom) (ic := e.counit.isIso_hom)
  obtain ⟨d, h⟩ := s.lift
  exact ⟨s, d, s.triangle, rfl, rfl, h⟩

end Slice

end

end LeanFormalizations.InfinityCosmos
