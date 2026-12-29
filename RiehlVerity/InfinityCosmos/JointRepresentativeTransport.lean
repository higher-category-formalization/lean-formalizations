module

public import LeanFormalizations.InfinityCosmos.JointAdjunctionRepresentatives
public import RiehlVerity.InfinityCosmos.CosmologicalAdjunctionCreation
import all LeanFormalizations.Quasicategories.CoherentMappingSpaceTransport
import all LeanFormalizations.Quasicategories.CylinderMappingComponents
import all LeanFormalizations.Quasicategories.TrivialFibrationIsoClasses
import LeanFormalizations.Quasicategories.EdgeTransport
import LeanFormalizations.Quasicategories.ComponentSubcomplexComparison

/-!
# Changing adjoint arrows on the spaces of representatives

Apply [Riehl–Verity, Elements, Lemma 1.4.3(ii)][rep] to both boundary
isomorphisms of a mapping fiber. A section of the arrow projection over
the resulting pair of coherent intervals restricts to either fiber by
a trivial fibration. Choose a section at the source and evaluate it at
the target. The square in the homotopy category computes the action of
this simplicial map on components, including the specified isomorphisms.

For an [adjunction][adj] we transport the two composite boundaries.
Eligibility for each cell and then their common witness are preserved
and reflected. All three restricted maps are strict pullbacks and
simplicial homotopy equivalences. The statement is existential: we make
no claim of simplicial functoriality of the choices or coherent extension.

Uses the endpoint comparison of [CoherentMappingSpaceTransport][transport]
and the commuting square calculation of [CylinderMappingComponents][cmp].
Mathlib's [pullbacks][pb] by Kim Morrison, Joël Riou and Calle Sönne,
[whiskering][bi] by Yuma Mizuno and [simplicial homotopy categories][ho]
by Mario Carneiro, Emily Riehl and Joël Riou are under Apache-2.0.
See `LICENSES/Mathlib-Apache-2.0.txt`.

[rep]: https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=47
[adj]: https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=54
[transport]: https://github.com/higher-category-formalization/lean-formalizations/blob/94f30183f25de6be662cb5df57ca37b8d4095e5f/LeanFormalizations/Quasicategories/CoherentMappingSpaceTransport.lean#L92-L136
[cmp]: https://github.com/higher-category-formalization/lean-formalizations/blob/94f30183f25de6be662cb5df57ca37b8d4095e5f/LeanFormalizations/Quasicategories/CylinderMappingComponents.lean#L174-L245
[pb]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Limits/Shapes/Pullback/IsPullback/Basic.lean
[bi]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Basic.lean#L227-L247
[ho]: https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/AlgebraicTopology/SimplicialSet/HomotopyCat.lean
-/

public section

open CategoryTheory SimplicialCategory SSet Opposite Limits MonoidalCategory MonoidalClosed
open CartesianMonoidalCategory (lift fst snd)
open MorphismProperty
open scoped Simplicial SSet.modelCategoryQuillen

universe v u

namespace LeanFormalizations.InfinityCosmos.JointRepresentativeTransport

open HomotopyTwoCategory Quasicategories Quasicategories.ArrowHomotopyComparison
open SSet.HomotopyCategory (homMk)

noncomputable section

section Fibers

variable {Q : SSet.{v}} {x y x' y' : Q _⦋0⦌}

private theorem evaluate [Q.Quasicategory] (α β : coherentIso.{v} ⟶ Q) (z : coherentIso.{v} _⦋0⦌)
    (e : Arrow.mk coherentIso.sourceInclusion.{v} ≅
      Arrow.mk (SSet.const z : Δ[0] ⟶ coherentIso.{v}))
    (hx : α.app _ z = x) (hy : β.app _ z = y) :
    ∃ ev : sectionSpace (arrowEndpoints Q) (lift α β) ⟶ cylinderMappingFiber x y,
      (monomorphisms SSet.{v}).rlp ev ∧
      ∀ s : (sectionSpace (arrowEndpoints Q) (lift α β)) _⦋0⦌,
        (cylinderMappingFiberInclusion x y).app _ (ev.app _ s) =
        (sectionSpaceHomEquiv (arrowEndpoints Q) (lift α β) _
          (𝟙 (sectionSpace (arrowEndpoints Q) (lift α β)))).val.app (op ⦋0⦌) (z, s) := by
  let : (Q ⊗ Q).Quasicategory := quasicategory_tensorSquare Q
  let p := arrowEndpoints Q
  let g := lift α β
  let b : (Δ[0] : SSet.{v}) ⟶ coherentIso.{v} := SSet.const z
  let v : (Δ[0] : SSet.{v}) ⟶ Q ⊗ Q := SSet.const (x, y)
  have h : b ≫ g = v := by
    rw [show b = SSet.const z from rfl, SSet.const_comp]
    change SSet.const (Y := Q ⊗ Q) (α.app _ z, β.app _ z) = _
    rw [hx, hy]
  let c := eqToHom (congrArg (fun t : Δ[0] ⟶ Q ⊗ Q ↦ Limits.pullback p t) h)
  let k := pointSectionEvaluation p g b
  refine ⟨k ≫ c, (monomorphisms SSet.{v}).rlp.comp_mem _ _
    (rlp_monomorphisms_pointSectionEvaluation_coherent
      (categoricalFibrations_of_quasicategoryIsofibrations
        (quasicategoryIsofibrations_arrowEndpoints Q)) g b e)
    ((monomorphisms SSet.{v}).rlp.of_isIso c), ?_⟩
  intro s
  have w := pointSectionEvaluation_fst_eq_family p g b (𝟙 _)
  rw [Category.id_comp] at w
  have u := (Category.assoc k c (pullback.fst p v)).trans
    ((congrArg (k ≫ ·) (pullback_fst_after_point_cast p h)).trans w)
  refine (congrArg (fun t ↦ t.app (op ⦋0⦌) s) u).trans ?_
  apply congrArg ((sectionSpaceHomEquiv p g _ (𝟙 (sectionSpace p g))).val.app (op ⦋0⦌))
  apply Prod.ext
  · have hv (a : (Δ[0] : SSet.{v}) _⦋0⦌) : b.app (op ⦋0⦌) a = z := by simp [b]
    exact hv (SSet.stdSimplex.obj₀Equiv.symm 0)
  · rfl

private theorem cancelCorners {C : Type*} [Category C] {a b c d x y z t : C}
    (ha : a = x) (hb : b = y) (hc : c = z) (hd : d = t)
    {l : x ⟶ z} {r : y ⟶ t} {p : x ⟶ y} {q : z ⟶ t}
    (h : (eqToHom ha ≫ l ≫ eqToHom hc.symm) ≫ (eqToHom hc ≫ q ≫ eqToHom hd.symm) =
      (eqToHom ha ≫ p ≫ eqToHom hb.symm) ≫ (eqToHom hb ≫ r ≫ eqToHom hd.symm)) :
    l ≫ q = p ≫ r := by
  subst a b c d
  simpa using h

set_option backward.isDefEq.respectTransparency false in
private theorem rectangle {s : (cylinderMappingFiber x y) _⦋0⦌}
    {t : (cylinderMappingFiber x' y') _⦋0⦌} (l : Q.Edge x x') (r : Q.Edge y y')
    (e : ((ihom (Δ[1] : SSet.{v})).obj Q).Edge
      ((cylinderMappingFiberInclusion x y).app _ s) ((cylinderMappingFiberInclusion x' y').app _ t))
    (hl : (e.map (arrowEndpoint Q 0)).edge = l.edge)
    (hr : (e.map (arrowEndpoint Q 1)).edge = r.edge) :
    homMk l ≫ homMk (cylinderMappingFiberVertexEquiv x' y' t) =
      homMk (cylinderMappingFiberVertexEquiv x y s) ≫ homMk r := by
  have h := evaluatedEdge_naturality (homMk e)
  have hs := cylinderMappingFiberInclusion_endpoint_zero s
  have ht := cylinderMappingFiberInclusion_endpoint_zero t
  have hs' := cylinderMappingFiberInclusion_endpoint_one s
  have ht' := cylinderMappingFiberInclusion_endpoint_one t
  change homMk (e.map (arrowEndpoint Q 0)) ≫ homMk (evaluatedEdge _) =
    homMk (evaluatedEdge _) ≫ homMk (e.map (arrowEndpoint Q 1)) at h
  rw [homMk_reindex hs ht hl, homMk_reindex hs' ht' hr,
    homMk_reindex (e' := cylinderMappingFiberVertexEquiv x' y' t) ht ht' rfl,
    homMk_reindex (e' := cylinderMappingFiberVertexEquiv x y s) hs hs' rfl] at h
  exact cancelCorners (congrArg HomotopyCategory.mk hs) (congrArg HomotopyCategory.mk hs')
    (congrArg HomotopyCategory.mk ht) (congrArg HomotopyCategory.mk ht') h

private theorem across [Q.Quasicategory] (α β : coherentIso.{v} ⟶ Q)
    (hx : α.app _ coherentIso.x₀ = x) (hy : β.app _ coherentIso.x₀ = y)
    (hx' : α.app _ coherentIso.x₁ = x') (hy' : β.app _ coherentIso.x₁ = y')
    (s : (sectionSpace (arrowEndpoints Q) (lift α β)) _⦋0⦌)
    {v₀ : (cylinderMappingFiber x y) _⦋0⦌} {v₁ : (cylinderMappingFiber x' y') _⦋0⦌}
    (h₀ : (cylinderMappingFiberInclusion x y).app _ v₀ =
      (sectionSpaceHomEquiv (arrowEndpoints Q) (lift α β) _
        (𝟙 (sectionSpace (arrowEndpoints Q) (lift α β)))).val.app _ (coherentIso.x₀, s))
    (h₁ : (cylinderMappingFiberInclusion x' y').app _ v₁ =
      (sectionSpaceHomEquiv (arrowEndpoints Q) (lift α β) _
        (𝟙 (sectionSpace (arrowEndpoints Q) (lift α β)))).val.app _ (coherentIso.x₁, s)) :
    homMk ((coherentIso.hom.map α).ofEq hx hx') ≫
        cylinderMappingFiberComponentsEquiv x' y' (π₀.mk v₁) =
      cylinderMappingFiberComponentsEquiv x y (π₀.mk v₀) ≫
        homMk ((coherentIso.hom.map β).ofEq hy hy') := by
  let S := sectionSpace (arrowEndpoints Q) (lift α β)
  let u := sectionSpaceHomEquiv (arrowEndpoints Q) (lift α β) S (𝟙 S)
  let a : (coherentIso.{v} ⊗ S).Edge (coherentIso.x₀, s) (coherentIso.x₁, s) :=
    Edge.ofTruncated (coherentIso.hom.toTruncated.tensor (Edge.id s).toTruncated)
  let b := (a.map u.val).ofEq h₀.symm h₁.symm
  have H (i : Fin 2) := congrArg (fun m ↦ m.app (op ⦋1⦌) a.edge)
    (congrArg (· ≫ (if i = 0 then fst Q Q else snd Q Q)) u.property)
  rw [cylinderMappingFiberComponentsEquiv_mk, cylinderMappingFiberComponentsEquiv_mk]
  apply rectangle _ _ b
  · exact H 0
  · exact H 1

private theorem through {S A B : SSet.{v}} [A.KanComplex] [B.KanComplex]
    (p : S ⟶ A) (q : S ⟶ B)
    (hp : (monomorphisms SSet.{v}).rlp p) (hq : (monomorphisms SSet.{v}).rlp q) :
    ∃ s : A ⟶ S, s ≫ p = 𝟙 A ∧ HasSimplicialHomotopyInverse (s ≫ q) := by
  obtain ⟨s, hs⟩ := SSet.exists_section_of_rlp_mono hp
  refine ⟨s, hs, (isIso_toKanHomotopyCategory_map_iff_of_kan _).mp ?_⟩
  let F := toKanHomotopyCategory.{v}
  let : IsIso (F.map p) := isIso_toKanHomotopyCategory_map_of_categoricalEquivalences
    (categoricalEquivalence_of_rlp_monomorphisms hp)
  let : IsIso (F.map q) := isIso_toKanHomotopyCategory_map_of_categoricalEquivalences
    (categoricalEquivalence_of_rlp_monomorphisms hq)
  have : IsIso (F.map s) := by
    rw [← isIso_comp_right_iff _ (F.map p), ← F.map_comp, hs, F.map_id]
    infer_instance
  change IsIso (F.map (s ≫ q))
  rw [F.map_comp]
  infer_instance

/-- Transport the strict mapping fiber along two prescribed isomorphisms
of vertices. On components this realizes the specified conjugation. -/
theorem fiber [Q.Quasicategory] (i : HomotopyCategory.mk x ≅ HomotopyCategory.mk x')
    (j : HomotopyCategory.mk y ≅ HomotopyCategory.mk y') :
    ∃ t : cylinderMappingFiber x y ⟶ cylinderMappingFiber x' y',
      HasSimplicialHomotopyInverse t ∧
      ∀ c, cylinderMappingFiberComponentsEquiv x' y' (mapπ₀ t c) =
        i.inv ≫ cylinderMappingFiberComponentsEquiv x y c ≫ j.hom := by
  obtain ⟨α, h₀, h₁, hi⟩ := exists_coherentIso_representing_iso i
  obtain ⟨β, k₀, k₁, hj⟩ := exists_coherentIso_representing_iso j
  obtain ⟨p, hp, h⟩ := evaluate α β coherentIso.x₀
    (eqToIso (congrArg Arrow.mk coherentIso.sourceInclusion_eq_const)) h₀ k₀
  obtain ⟨q, hq, k⟩ := evaluate α β coherentIso.x₁
    (Arrow.isoMk (Iso.refl _) coherentEndpointSwap (by
      rw [Iso.refl_hom, Category.id_comp]
      exact sourceInclusion_comp_coherentEndpointSwap.symm)) h₁ k₁
  let : (cylinderMappingFiber x y).KanComplex := cylinderMappingFiber_kanComplex x y
  let : (cylinderMappingFiber x' y').KanComplex := cylinderMappingFiber_kanComplex x' y'
  obtain ⟨s, hs, ht⟩ := through p q hp hq
  refine ⟨s ≫ q, ht, fun c ↦ ?_⟩
  obtain ⟨v, rfl⟩ := π₀.mk_surjective c
  have w := across α β h₀ k₀ h₁ k₁ (s.app _ v) (h _) (k _)
  have hv : p.app _ (s.app _ v) = v := congrArg (fun m ↦ m.app _ v) hs
  rw [hi, hj, hv] at w
  rw [mapπ₀_mk, ← w, Iso.inv_hom_id_assoc]
  rfl

end Fibers

section Cells

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {X Y : C}
    [Quasicategory (sHom X Y)] {a b a' b' : of X ⟶ of Y}

/-- The mapping fiber construction read as a change of 2-cell boundaries. -/
theorem cells (l : a ≅ a') (r : b ≅ b') :
    ∃ t : cylinderMappingFiber (homEquiv' X Y a) (homEquiv' X Y b) ⟶
        cylinderMappingFiber (homEquiv' X Y a') (homEquiv' X Y b'),
      HasSimplicialHomotopyInverse t ∧
      ∀ c, cylinderMappingFiberTwoCellEquiv a' b' (mapπ₀ t c) =
        l.inv ≫ cylinderMappingFiberTwoCellEquiv a b c ≫ r.hom := by
  obtain ⟨t, ht, h⟩ := fiber (x := homEquiv' X Y a) (x' := homEquiv' X Y a')
    (y := homEquiv' X Y b) (y' := homEquiv' X Y b')
    ((homFunctor X Y).mapIso l) ((homFunctor X Y).mapIso r)
  refine ⟨t, ht, fun c ↦ (homFunctor X Y).map_injective ?_⟩
  rw [Functor.map_comp, Functor.map_comp]
  exact h c

end Cells

section Selected

variable {A B : SSet.{v}} [A.KanComplex] [B.KanComplex]

private theorem restrict (t : A ⟶ B) (ht : HasSimplicialHomotopyInverse t)
    (P : π₀ A → Prop) (R : π₀ B → Prop) (h : ∀ c, P c ↔ R (mapπ₀ t c)) :
    ∃ m : (componentSubcomplex P : SSet.{v}) ⟶ (componentSubcomplex R : SSet.{v}),
      HasSimplicialHomotopyInverse m ∧
      m ≫ (componentSubcomplex R).ι = (componentSubcomplex P).ι ≫ t ∧
      IsPullback (componentSubcomplex P).ι m t (componentSubcomplex R).ι :=
  ⟨_, hasSimplicialHomotopyInverse_componentSubcomplexMap t P R h ht,
    componentSubcomplexMap_ι _ _ _ _, isPullback_componentSubcomplexMap t P R h⟩

end Selected

variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {X Y : C}
    {f f' : of X ⟶ of Y} {g g' : of Y ⟶ of X}
    (i : f ≅ f') (j : g ≅ g')

local notation "J" => jointAdjunctionRepresentatives f g
local notation "J'" => jointAdjunctionRepresentatives f' g'

local notation "U" => (eligibleUnitRepresentatives f g : SSet)
local notation "V" => (eligibleCounitRepresentatives f g : SSet)
local notation "U'" => (eligibleUnitRepresentatives f' g' : SSet)
local notation "V'" => (eligibleCounitRepresentatives f' g' : SSet)

open Bicategory

local notation "moved" => fun d ↦ transportRightAdjoint (transportLeftAdjoint d i.symm) j.symm
local notation "up" => (whiskerRightIso i g ≪≫ whiskerLeftIso f' j)
local notation "down" => (whiskerLeftIso g i ≪≫ whiskerRightIso j f')

private theorem onto : Function.Surjective (moved) := by
  intro a
  refine ⟨transportLeftAdjoint (transportRightAdjoint a j) i, ?_⟩
  apply Bicategory.Adjunction.ext <;> simp [transportLeftAdjoint, transportRightAdjoint]

private theorem unit_test (a : Bicategory.Adjunction f g) (η : 𝟙 (of X) ⟶ f ≫ g) :
    a.unit = η ↔ ((moved) a).unit = η ≫ (up).hom := by
  rw [← cancel_mono (up).hom]
  simp [transportLeftAdjoint, transportRightAdjoint]

private theorem counit_test (a : Bicategory.Adjunction f g) (ε : g ≫ f ⟶ 𝟙 (of Y)) :
    a.counit = ε ↔ ((moved) a).counit = (down).inv ≫ ε := by
  rw [← cancel_epi (down).inv]
  simp [transportLeftAdjoint, transportRightAdjoint]

section Units

variable [Quasicategory (sHom X X)]

set_option backward.isDefEq.respectTransparency false in
/-- The chosen unit transport on the whole mapping fiber restricts
by strict pullback to a homotopy equivalence of eligible units. -/
theorem units :
    ∃ (t : unitMappingFiber f g ⟶ unitMappingFiber f' g') (m : U ⟶ U'),
      HasSimplicialHomotopyInverse t ∧ HasSimplicialHomotopyInverse m ∧
      IsPullback (eligibleUnitRepresentatives f g).ι m t (eligibleUnitRepresentatives f' g').ι ∧
      ∀ c, (eligibleUnitComponentsEquiv f' g' (mapπ₀ m c)).val =
        (eligibleUnitComponentsEquiv f g c).val ≫ (up).hom := by
  obtain ⟨t, ht, h⟩ := cells (Iso.refl (𝟙 (of X))) (up)
  have w (c : π₀ (unitMappingFiber f g)) :
      unitMappingComponentsEquiv f' g' (mapπ₀ t c) = unitMappingComponentsEquiv f g c ≫ (up).hom :=
    (h c).trans (Category.id_comp _)
  let : (unitMappingFiber f g).KanComplex := cylinderMappingFiber_kanComplex _ _
  let : (unitMappingFiber f' g').KanComplex := cylinderMappingFiber_kanComplex _ _
  obtain ⟨m, hm, he, hp⟩ := restrict (A := unitMappingFiber f g)
    (B := unitMappingFiber f' g') t ht
    (fun c ↦ ∃ a : Bicategory.Adjunction f g, a.unit = unitMappingComponentsEquiv f g c)
    (fun c ↦ ∃ a : Bicategory.Adjunction f' g', a.unit = unitMappingComponentsEquiv f' g' c)
    (fun c ↦ by
      rw [w, (onto i j).exists]
      exact exists_congr fun a ↦ unit_test i j a _)
  refine ⟨t, m, ht, hm, hp, fun c ↦ ?_⟩
  change m ≫ (eligibleUnitRepresentatives f' g').ι = (eligibleUnitRepresentatives f g).ι ≫ t at he
  rw [eligibleUnitComponentsEquiv_val, ← mapπ₀_comp_apply, he, mapπ₀_comp_apply, w,
    eligibleUnitComponentsEquiv_val]

end Units

section Cocounits

variable [Quasicategory (sHom Y Y)]

set_option backward.isDefEq.respectTransparency false in
/-- The chosen counit transport on the whole mapping fiber restricts
by strict pullback to a homotopy equivalence of eligible counits. -/
theorem counits :
    ∃ (t : counitMappingFiber f g ⟶ counitMappingFiber f' g') (m : V ⟶ V'),
      HasSimplicialHomotopyInverse t ∧ HasSimplicialHomotopyInverse m ∧
      IsPullback (eligibleCounitRepresentatives f g).ι m t (eligibleCounitRepresentatives f' g').ι ∧
      ∀ c, (eligibleCounitComponentsEquiv f' g' (mapπ₀ m c)).val =
        (down).inv ≫ (eligibleCounitComponentsEquiv f g c).val := by
  obtain ⟨t, ht, h⟩ := cells (down) (Iso.refl (𝟙 (of Y)))
  have w (c : π₀ (counitMappingFiber f g)) :
      counitMappingComponentsEquiv f' g' (mapπ₀ t c) = (down).inv ≫ counitMappingComponentsEquiv f g c :=
    (h c).trans (congrArg ((down).inv ≫ ·) (Category.comp_id _))
  let : (counitMappingFiber f g).KanComplex := cylinderMappingFiber_kanComplex _ _
  let : (counitMappingFiber f' g').KanComplex := cylinderMappingFiber_kanComplex _ _
  obtain ⟨m, hm, he, hp⟩ := restrict (A := counitMappingFiber f g)
    (B := counitMappingFiber f' g') t ht
    (fun c ↦ ∃ a : Bicategory.Adjunction f g, a.counit = counitMappingComponentsEquiv f g c)
    (fun c ↦ ∃ a : Bicategory.Adjunction f' g', a.counit = counitMappingComponentsEquiv f' g' c)
    (fun c ↦ by
      rw [w, (onto i j).exists]
      exact exists_congr fun a ↦ counit_test i j a _)
  refine ⟨t, m, ht, hm, hp, fun c ↦ ?_⟩
  change m ≫ (eligibleCounitRepresentatives f' g').ι = (eligibleCounitRepresentatives f g).ι ≫ t at he
  rw [eligibleCounitComponentsEquiv_val, ← mapπ₀_comp_apply, he, mapπ₀_comp_apply, w,
    eligibleCounitComponentsEquiv_val]

end Cocounits

variable [Quasicategory (sHom X X)] [Quasicategory (sHom Y Y)]

open CartesianMonoidalCategory (tensorHom_fst tensorHom_snd)

/-- Both transports use one and the same changed adjunction. The square
over the product of eligible representatives is a strict pullback. -/
theorem joint :
    ∃ (u : unitMappingFiber f g ⟶ unitMappingFiber f' g')
      (v' : counitMappingFiber f g ⟶ counitMappingFiber f' g')
      (m : U ⟶ U') (n : V ⟶ V') (t : (J : SSet.{v}) ⟶ (J' : SSet.{v})),
      HasSimplicialHomotopyInverse u ∧ HasSimplicialHomotopyInverse v' ∧
      IsPullback (eligibleUnitRepresentatives f g).ι m u (eligibleUnitRepresentatives f' g').ι ∧
      IsPullback (eligibleCounitRepresentatives f g).ι n v' (eligibleCounitRepresentatives f' g').ι ∧
      HasSimplicialHomotopyInverse m ∧ HasSimplicialHomotopyInverse n ∧
      HasSimplicialHomotopyInverse t ∧
      IsPullback (J).ι t (m ⊗ₘ n) (J').ι ∧
      ∀ c, jointAdjunctionComponentsEquiv f' g' (mapπ₀ t c) =
        transportRightAdjoint (transportLeftAdjoint (jointAdjunctionComponentsEquiv f g c)
          i.symm) j.symm := by
  obtain ⟨u, m, hu', hm, pu, hu⟩ := units i j
  obtain ⟨v', n, hv', hn, pv, hv⟩ := counits i j
  have h (c : π₀ (U ⊗ V)) :
      jointAdjunctionComponent f g c ↔ jointAdjunctionComponent f' g' (mapπ₀ (m ⊗ₘ n) c) := by
    unfold jointAdjunctionComponent
    rw [← mapπ₀_comp_apply, tensorHom_fst, mapπ₀_comp_apply,
      ← mapπ₀_comp_apply (m ⊗ₘ n), tensorHom_snd, mapπ₀_comp_apply (snd U V),
      hu, hv, (onto i j).exists]
    exact exists_congr fun a ↦ and_congr (unit_test i j a _) (counit_test i j a _)
  have kan (a : of X ⟶ of Y) (b : of Y ⟶ of X) :
      ((eligibleUnitRepresentatives a b : SSet) ⊗
        (eligibleCounitRepresentatives a b : SSet)).KanComplex := by
    let : (eligibleUnitRepresentatives a b : SSet).KanComplex :=
      eligibleUnitRepresentatives_kanComplex a b
    let : (eligibleCounitRepresentatives a b : SSet).KanComplex :=
      eligibleCounitRepresentatives_kanComplex a b
    exact kanComplex_binaryProduct _ _
  let : (U ⊗ V).KanComplex := kan f g
  let : (U' ⊗ V').KanComplex := kan f' g'
  obtain ⟨t, ht, he, hp⟩ := restrict (m ⊗ₘ n)
    (hasSimplicialHomotopyInverse_binaryProduct m n hm hn) _ _ h
  change (J : SSet.{v}) ⟶ (J' : SSet.{v}) at t
  change t ≫ (J').ι = (J).ι ≫ (m ⊗ₘ n) at he
  refine ⟨u, v', m, n, t, hu', hv', pu, pv, hm, hn, ht, hp, fun c ↦ ?_⟩
  apply Bicategory.Adjunction.ext
  · rw [jointAdjunctionComponentsEquiv_unit, ← mapπ₀_comp_apply t, he, mapπ₀_comp_apply,
      ← mapπ₀_comp_apply (m ⊗ₘ n), tensorHom_fst, mapπ₀_comp_apply (fst U V), hu]
    exact ((unit_test i j _ _).mp (jointAdjunctionComponentsEquiv_unit f g c)).symm
  · rw [jointAdjunctionComponentsEquiv_counit, ← mapπ₀_comp_apply t, he, mapπ₀_comp_apply,
      ← mapπ₀_comp_apply (m ⊗ₘ n), tensorHom_snd, mapπ₀_comp_apply (snd U V), hv]
    exact ((counit_test i j _ _).mp (jointAdjunctionComponentsEquiv_counit f g c)).symm

end

end LeanFormalizations.InfinityCosmos.JointRepresentativeTransport
