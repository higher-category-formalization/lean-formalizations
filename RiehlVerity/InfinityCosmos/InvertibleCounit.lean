module

public import RiehlVerity.InfinityCosmos.FixedCounitEquivalence
public import RiehlVerity.InfinityCosmos.StrictRightAdjointRightInverse
public import RiehlVerity.InfinityCosmos.FixedCounitFiber
import LeanFormalizations.Quasicategories.BasedKanMappingLoops
import all LeanFormalizations.InfinityCosmos.AdjunctionTriangleSpaces
import all RiehlVerity.InfinityCosmos.VaryingTriangleBoundary

/-!
# An invertible prescribed counit and its space of right triangles

[Riehl–Verity, Elements B.4.2](https://raw.githubusercontent.com/emilyriehl/emilyriehl.github.io/6465dc10f67e79a6025fd2508d0a6a3b32c830a2/files/elements.pdf#page=445).
With invertible counit the two whiskering hypotheses give invertible zigzags.
Use the fixed-counit version of the minimal adjunction criterion, including
when the counit is the identity under a section equality.

For a fixed counit edge in an enriched category, compare the actual space
of unit representatives and right triangles with its image under any
simplicial functor between locally quasicategorical enrichments. The map
is determined on both diagrams before using contractibility. This comparison
works for any eligible counit. B.4.2 supplies eligibility without assuming
a corrected unit or a triangle witness. It does not assert that the original
candidate and the given counit satisfy the triangle identities together.

The image witness argument adapts the local FixedCounitFiberTests.both_models
to arbitrary enriched functors. We use Mathlib's
[zigzags and adjunctions](https://github.com/leanprover-community/mathlib4/blob/56a005855ea17e0b0958f73ec801ae140b0a1679/Mathlib/CategoryTheory/Bicategory/Adjunction/Basic.lean#L49-L105)
by Yuma Mizuno and Fernando Chu (copyright (c) 2023 Yuma Mizuno).
All rights reserved. Mathlib is licensed under Apache-2.0
(see `LICENSES/Mathlib-Apache-2.0.txt`).
-/

@[expose] public section

open CategoryTheory Bicategory SimplicialCategory SSet
open scoped Simplicial

universe u v w

namespace LeanFormalizations.InfinityCosmos.InvertibleCounit

open HomotopyTwoCategory

section

variable {M : Type u} [Bicategory.{w, v} M] {A B : M} {f : B ⟶ A} {g : A ⟶ B}

/-- Elements B.4.2 with the original counit. No invertibility of the unit
candidate itself is assumed, and it may have to be corrected. -/
theorem prescribed (ε : g ≫ f ⟶ 𝟙 A) [IsIso ε] (η : 𝟙 B ⟶ f ≫ g)
    (hl : IsIso (η ▷ f)) (hr : IsIso (g ◁ η)) :
    ∃ a : f ⊣ g, a.counit = ε := by
  apply (MinimalAdjunction.exists_adjunction_with_counit_iff ε).mpr
  exact ⟨η, by unfold leftZigzag bicategoricalComp; infer_instance,
    by unfold rightZigzag bicategoricalComp; infer_instance⟩

/-- A section needs no additional isomorphism. Both arrows are unchanged
and the corrected adjunction has the identity counit under the section equality. -/
theorem section_counit (h : g ≫ f = 𝟙 A) (η : 𝟙 B ⟶ f ≫ g)
    (hl : IsIso (η ▷ f)) (hr : IsIso (g ◁ η)) :
    ∃ a : f ⊣ g, a.counit = eqToHom h :=
  prescribed (eqToHom h) η hl hr

theorem strict (h : g ≫ f = 𝟙 A) (η : 𝟙 B ⟶ f ≫ g)
    (hl : IsIso (η ▷ f)) (hr : IsIso (g ◁ η)) :
    ∃ s : StrictRightAdjointRightInverse f, s.right = g := by
  obtain ⟨a, ha⟩ := section_counit h η hl hr
  exact ⟨⟨g, h, a, ha⟩, rfl⟩

end

open AdjunctionTriangles AdjunctionTriangles.FixedCounitFiber Quasicategories
open MonoidalCategory MonoidalClosed MorphismProperty Limits


variable {C : Type u} [Category.{v} C] [SimplicialCategory C] {X Y : C}
  (f : of X ⟶ of Y) (g : of Y ⟶ of X)
local notation "V" => SimplicialCategory.homEquiv'
variable (ε : (sHom Y Y).Edge (V Y Y (g ≫ f)) (V Y Y (𝟙 (of Y))))
  {D : Type w} [Category.{v} D] [SimplicialCategory D] (F : EnrichedFunctor SSet.{v} C D)
local notation "Ff" => imageArrow F f
local notation "Fg" => imageArrow F g
local notation "ε'" => imageCounit f g ε F

/-- Apply the enriched functor to a family of units and right triangles with
the counit held fixed. The two components jointly specify the image family. -/
theorem image_family {T : SSet.{v}} (x : T ⟶ obj f g ε) :
    ∃! y : T ⟶ obj Ff Fg ε',
      y ≫ unit Ff Fg ε' = (x ≫ unit f g ε) ≫ unitMappingFiberMap F f g ∧
      uncurry (y ≫ triangle Ff Fg ε') = uncurry (x ≫ triangle f g ε) ≫ F.map Y X := by
  apply (diagrams Ff Fg ε' _ _).mpr
  obtain ⟨h, i, j⟩ := faces_of_map f g ε x
  refine ⟨?_, ?_, ?_⟩
  · rw [← Category.assoc, h, Category.assoc, Varying.pre_nat g F X]
    unfold Transpose.run
    rw [unitMappingFiberMap_homEquiv, Category.assoc]
  · rw [← Category.assoc, i]
    unfold Transpose.fixed
    rw [Category.assoc, SSet.yonedaEquiv_symm_comp, rightSecond_map]
  · rw [← Category.assoc, j]
    unfold Transpose.fixed
    rw [Category.assoc, SSet.yonedaEquiv_symm_comp, AdjunctionTriangles.mapId]

variable [(sHom X X).Quasicategory] [(sHom X Y).Quasicategory] [(sHom Y X).Quasicategory]
  (hε : IsIso (edgeTwoCell ε)) (η : 𝟙 (of X) ⟶ f ≫ g)
  (hl : IsIso (η ▷ f)) (hr : IsIso (g ◁ η))

include hε hl hr in

/-- A test on 2-cells gives extension of the original families against all monos. -/
theorem extend :
    (monomorphisms SSet).rlp (terminal.from (obj f g ε)) :=
  contractible f g ε (@prescribed _ _ _ _ f g (edgeTwoCell ε) hε η hl hr)

variable [(sHom (F.obj X) (F.obj X)).Quasicategory]
  [(sHom (F.obj X) (F.obj Y)).Quasicategory] [(sHom (F.obj Y) (F.obj X)).Quasicategory]

/-- The target space also admits extension. Transport both triangle witnesses
of an eligible adjunction, keeping the actual image edge of ε. -/
theorem extend_image (h : ∃ a : f ⊣ g, a.counit = edgeTwoCell ε) :
    (monomorphisms SSet).rlp (terminal.from (obj Ff Fg ε')) := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨e, he⟩ := exists_edge a.unit
  have hu : a.unit = edgeTwoCell e :=
    twoCellEquiv.injective (he.symm.trans (twoCellEquiv_edgeTwoCell e).symm)
  obtain ⟨l, r⟩ := (exists_adjunction_iff f g e ε).mp ⟨a, hu, ha⟩
  let e' := imageUnit f g e F
  have hl' := (leftVertexEquiv Ff Fg e' ε').symm
    ((leftMap f g e ε F).app _ (leftVertexEquiv f g e ε l))
  have hr' := (rightVertexEquiv Ff Fg e' ε').symm
    ((rightMap f g e ε F).app _ (rightVertexEquiv f g e ε r))
  obtain ⟨b, _, hb⟩ := (exists_adjunction_iff Ff Fg e' ε').mpr ⟨hl', hr'⟩
  exact contractible _ _ _ ⟨b, hb⟩

/-- On the fixed-counit spaces the map determined by the actual image unit
and image triangle has a simplicial homotopy inverse. -/
theorem eligible_comparison (h : ∃ a : f ⊣ g, a.counit = edgeTwoCell ε) :
    ∃! m : obj f g ε ⟶ obj Ff Fg ε',
      (m ≫ unit Ff Fg ε' = unit f g ε ≫ unitMappingFiberMap F f g ∧
        uncurry (m ≫ triangle Ff Fg ε') = uncurry (triangle f g ε) ≫ F.map Y X) ∧
      HasSimplicialHomotopyInverse m := by
  have ht := image_family f g ε F (𝟙 _)
  simp only [Category.id_comp] at ht
  obtain ⟨m, hm, unique⟩ := ht
  refine ⟨m, ⟨hm, ?_⟩, fun n h ↦ unique n h.1⟩
  let := FixedCounitFiber.kan f g ε
  let := FixedCounitFiber.kan Ff Fg ε'
  exact homotopyInverse_of_terminal_comparison m
    (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ (contractible f g ε h))
    (hasSimplicialHomotopyInverse_of_rlp_monomorphisms _ (extend_image f g ε F h))

include hε hl hr in
/-- In B.4.2 the two whiskerings suffice, without any chosen triangle fillers. -/
theorem comparison :
    ∃! m : obj f g ε ⟶ obj Ff Fg ε',
      (m ≫ unit Ff Fg ε' = unit f g ε ≫ unitMappingFiberMap F f g ∧
        uncurry (m ≫ triangle Ff Fg ε') = uncurry (triangle f g ε) ≫ F.map Y X) ∧
      HasSimplicialHomotopyInverse m :=
  eligible_comparison f g ε F (@prescribed _ _ _ _ f g (edgeTwoCell ε) hε η hl hr)

end LeanFormalizations.InfinityCosmos.InvertibleCounit
