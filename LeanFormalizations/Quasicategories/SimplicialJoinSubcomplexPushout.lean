module

public import LeanFormalizations.Quasicategories.SimplicialJoinMonomorphisms
public import LeanFormalizations.Quasicategories.SubcomplexRangePushout

/-!
# A pushout of joined subcomplexes

The images of the joins with one subcomplex factor intersect in the
image of the join of both subcomplexes. Their union is the pushout
appearing in HTT Lemma 2.1.2.3. This argument also identifies the
comparison from the joined pushout of any two monomorphisms as monic.
-/

public section

open CategoryTheory
open scoped CategoryTheory.Prod Simplicial

universe u

namespace LeanFormalizations.Quasicategories

private theorem augmented_id_mem_range (X : SSet.{u}) (K : AugmentedSimplexCategoryᵒᵖ)
    (z : (terminalAugmentation.obj X).obj K) :
    z ∈ Set.range ((terminalAugmentation.map (𝟙 X)).app K) := by
  refine ⟨z, ?_⟩
  have h := NatTrans.congr_app (CategoryTheory.Functor.map_id terminalAugmentation X) K
  exact ConcreteCategory.congr_hom (CC := fun T : Type u ↦ T) h z

/-- The two images in a join meet in the image of the join of the maps. -/
theorem simplicialJoin_range_inf {A B X Y : SSet.{u}} (k : A ⟶ X) (j : B ⟶ Y) :
    SSet.Subcomplex.range (simplicialJoinBifunctor.map (k ×ₘ 𝟙 Y)) ⊓
      SSet.Subcomplex.range (simplicialJoinBifunctor.map (𝟙 X ×ₘ j)) =
      SSet.Subcomplex.range (simplicialJoinBifunctor.map (k ×ₘ j)) := by
  ext d z
  obtain ⟨⟨c, p⟩, rfl⟩ := (simplicialJoinDegreeEquiv X Y d).surjective z
  change (_ ∈ Set.range ((simplicialJoinBifunctor.map (k ×ₘ 𝟙 Y)).app d) ∧
      _ ∈ Set.range ((simplicialJoinBifunctor.map (𝟙 X ×ₘ j)).app d)) ↔
    _ ∈ Set.range ((simplicialJoinBifunctor.map (k ×ₘ j)).app d)
  simp only [simplicialJoin_map_mem_range_iff]
  constructor
  · rintro ⟨⟨hA, _⟩, ⟨_, hB⟩⟩
    exact ⟨hA, hB⟩
  · rintro ⟨hA, hB⟩
    exact ⟨⟨hA, augmented_id_mem_range Y _ p.2⟩, ⟨augmented_id_mem_range X _ p.1, hB⟩⟩

/-- The intersection of the images obtained from either subcomplex factor is
the image of the join of the two subcomplexes. -/
theorem simplicialJoin_range_subcomplex_inf {X Y : SSet.{u}} (A : X.Subcomplex) (B : Y.Subcomplex) :
    SSet.Subcomplex.range (simplicialJoinBifunctor.map (A.ι ×ₘ 𝟙 Y)) ⊓
      SSet.Subcomplex.range (simplicialJoinBifunctor.map (𝟙 X ×ₘ B.ι)) =
      SSet.Subcomplex.range (simplicialJoinBifunctor.map (A.ι ×ₘ B.ι)) :=
  simplicialJoin_range_inf A.ι B.ι

private theorem subcomplex_image_inf_of_mono {X Y : SSet.{u}} (A B : X.Subcomplex)
    (f : X ⟶ Y) [Mono f] :
    (A ⊓ B).image f = A.image f ⊓ B.image f := by
  ext d x
  change x ∈ f.app d '' (A.obj d ∩ B.obj d) ↔
    x ∈ f.app d '' A.obj d ∩ f.app d '' B.obj d
  rw [Set.image_inter (injective_of_mono (f.app d))]

/-- After an isomorphism of the ambient join, the two joined images of monomorphisms
still form a pushout over the join of their domains. -/
theorem simplicialJoin_isPushout_comp_iso {A B X Y Z : SSet.{u}}
    (k : A ⟶ X) (j : B ⟶ Y) [Mono k] [Mono j] (e : simplicialJoin X Y ≅ Z)
    {Q : Z.Subcomplex}
    (hQ : SSet.Subcomplex.range (simplicialJoinBifunctor.map (k ×ₘ 𝟙 Y) ≫ e.hom) ⊔
      SSet.Subcomplex.range (simplicialJoinBifunctor.map (𝟙 X ×ₘ j) ≫ e.hom) = Q) :
    IsPushout (simplicialJoinBifunctor.map (𝟙 A ×ₘ j))
      (simplicialJoinBifunctor.map (k ×ₘ 𝟙 B))
      (Q.lift (simplicialJoinBifunctor.map (k ×ₘ 𝟙 Y) ≫ e.hom) (hQ ▸ le_sup_left))
      (Q.lift (simplicialJoinBifunctor.map (𝟙 X ×ₘ j) ≫ e.hom) (hQ ▸ le_sup_right)) := by
  let f := simplicialJoinBifunctor.map (𝟙 A ×ₘ j)
  let g := simplicialJoinBifunctor.map (k ×ₘ 𝟙 B)
  let a := simplicialJoinBifunctor.map (k ×ₘ 𝟙 Y)
  let b := simplicialJoinBifunctor.map (𝟙 X ×ₘ j)
  let c := simplicialJoinBifunctor.map (k ×ₘ j)
  have h₁ : f ≫ a = c := by
    dsimp only [f, a, c]
    rw [← Functor.map_comp]
    exact congrArg simplicialJoinBifunctor.map
      (Prod.ext (Category.id_comp _) (Category.comp_id _))
  have h₂ : g ≫ b = c := by
    dsimp only [g, b, c]
    rw [← Functor.map_comp]
    exact congrArg simplicialJoinBifunctor.map
      (Prod.ext (Category.comp_id _) (Category.id_comp _))
  have h₁' : f ≫ (a ≫ e.hom) = c ≫ e.hom := by rw [← Category.assoc, h₁]
  have h₂' : g ≫ (b ≫ e.hom) = c ≫ e.hom := by rw [← Category.assoc, h₂]
  have w : CommSq f g (a ≫ e.hom) (b ≫ e.hom) := ⟨h₁'.trans h₂'.symm⟩
  have : Mono a := simplicialJoin_map_mono k (𝟙 Y)
  have : Mono b := simplicialJoin_map_mono (𝟙 X) j
  have : Mono c := simplicialJoin_map_mono k j
  have : Mono (f ≫ (a ≫ e.hom)) := by rw [h₁']; infer_instance
  exact SSet.Subcomplex.isPushout_of_range_sup_inf w hQ (by
    rw [h₁', SSet.Subcomplex.range_comp, SSet.Subcomplex.range_comp, SSet.Subcomplex.range_comp,
      ← subcomplex_image_inf_of_mono]
    exact congrArg (fun S : (simplicialJoin X Y).Subcomplex ↦ S.image e.hom)
      (simplicialJoin_range_inf k j))

/-- The joined subcomplexes still exhibit their union as a pushout after
identifying the ambient join with an isomorphic simplicial set. -/
theorem simplicialJoin_subcomplex_isPushout_comp_iso {X Y Z : SSet.{u}}
    (A : X.Subcomplex) (B : Y.Subcomplex) (e : simplicialJoin X Y ≅ Z)
    {Q : Z.Subcomplex}
    (hQ : SSet.Subcomplex.range (simplicialJoinBifunctor.map (A.ι ×ₘ 𝟙 Y) ≫ e.hom) ⊔
      SSet.Subcomplex.range (simplicialJoinBifunctor.map (𝟙 X ×ₘ B.ι) ≫ e.hom) = Q) :
    IsPushout (simplicialJoinBifunctor.map (𝟙 (A : SSet) ×ₘ B.ι))
      (simplicialJoinBifunctor.map (A.ι ×ₘ 𝟙 (B : SSet)))
      (Q.lift (simplicialJoinBifunctor.map (A.ι ×ₘ 𝟙 Y) ≫ e.hom) (hQ ▸ le_sup_left))
      (Q.lift (simplicialJoinBifunctor.map (𝟙 X ×ₘ B.ι) ≫ e.hom) (hQ ▸ le_sup_right)) :=
  simplicialJoin_isPushout_comp_iso A.ι B.ι e hQ

/-- The maps from the join of both subcomplexes exhibit the union of the joined
images as a pushout of the actual simplicial maps. -/
theorem simplicialJoin_subcomplex_isPushout {X Y : SSet.{u}} (A : X.Subcomplex) (B : Y.Subcomplex)
    {Q : (simplicialJoin X Y).Subcomplex}
    (hQ : SSet.Subcomplex.range (simplicialJoinBifunctor.map (A.ι ×ₘ 𝟙 Y)) ⊔
      SSet.Subcomplex.range (simplicialJoinBifunctor.map (𝟙 X ×ₘ B.ι)) = Q) :
    IsPushout (simplicialJoinBifunctor.map (𝟙 (A : SSet) ×ₘ B.ι))
      (simplicialJoinBifunctor.map (A.ι ×ₘ 𝟙 (B : SSet)))
      (Q.lift (simplicialJoinBifunctor.map (A.ι ×ₘ 𝟙 Y)) (hQ ▸ le_sup_left))
      (Q.lift (simplicialJoinBifunctor.map (𝟙 X ×ₘ B.ι)) (hQ ▸ le_sup_right)) := by
  have hQ' : SSet.Subcomplex.range (simplicialJoinBifunctor.map (A.ι ×ₘ 𝟙 Y) ≫ 𝟙 _) ⊔
      SSet.Subcomplex.range (simplicialJoinBifunctor.map (𝟙 X ×ₘ B.ι) ≫ 𝟙 _) = Q := by
    simpa only [Category.comp_id] using hQ
  simpa only [Iso.refl_hom, Category.comp_id] using
    (simplicialJoin_subcomplex_isPushout_comp_iso A B (Iso.refl _) hQ')

/-- The comparison from the joined pushout of two monomorphisms is monic. -/
theorem mono_of_isPushout_join {A B X Y Q : SSet.{u}}
    (k : A ⟶ X) (j : B ⟶ Y) [Mono k] [Mono j]
    {s : simplicialJoin A Y ⟶ Q} {t : simplicialJoin X B ⟶ Q}
    (po : IsPushout (simplicialJoinBifunctor.map (𝟙 A ×ₘ j))
      (simplicialJoinBifunctor.map (k ×ₘ 𝟙 B)) s t)
    {v : Q ⟶ simplicialJoin X Y}
    (hs : s ≫ v = simplicialJoinBifunctor.map (k ×ₘ 𝟙 Y))
    (ht : t ≫ v = simplicialJoinBifunctor.map (𝟙 X ×ₘ j)) :
    Mono v := by
  let a := simplicialJoinBifunctor.map (k ×ₘ 𝟙 Y)
  let b := simplicialJoinBifunctor.map (𝟙 X ×ₘ j)
  let W := SSet.Subcomplex.range a ⊔ SSet.Subcomplex.range b
  have hW : SSet.Subcomplex.range (a ≫ 𝟙 _) ⊔ SSet.Subcomplex.range (b ≫ 𝟙 _) = W := by
    simp only [Category.comp_id, W]
  have hp : IsPushout (simplicialJoinBifunctor.map (𝟙 A ×ₘ j))
      (simplicialJoinBifunctor.map (k ×ₘ 𝟙 B))
      (W.lift a le_sup_left) (W.lift b le_sup_right) := by
    simpa only [Iso.refl_hom, Category.comp_id] using
      simplicialJoin_isPushout_comp_iso k j (Iso.refl _) hW
  let e := po.isoIsPushout _ _ hp
  have es : s ≫ e.hom = W.lift a le_sup_left := IsPushout.inl_isoIsPushout_hom _ _ po hp
  have et : t ≫ e.hom = W.lift b le_sup_right := IsPushout.inr_isoIsPushout_hom _ _ po hp
  have h : e.hom ≫ W.ι = v := by
    apply po.hom_ext
    · rw [← Category.assoc s, es, SSet.Subcomplex.lift_ι]
      exact hs.symm
    · rw [← Category.assoc t, et, SSet.Subcomplex.lift_ι]
      exact ht.symm
  rw [← h]
  infer_instance

-- The two proper endpoint faces of the walking arrows give a pushout in their join.
example :
    let A : (Δ[1] : SSet.{u}).Subcomplex := SSet.stdSimplex.face {0}
    let B : (Δ[1] : SSet.{u}).Subcomplex := SSet.stdSimplex.face {1}
    let a := simplicialJoinBifunctor.map (A.ι ×ₘ 𝟙 Δ[1])
    let b := simplicialJoinBifunctor.map (𝟙 Δ[1] ×ₘ B.ι)
    let Q := SSet.Subcomplex.range a ⊔ SSet.Subcomplex.range b
    IsPushout (simplicialJoinBifunctor.map (𝟙 (A : SSet) ×ₘ B.ι))
      (simplicialJoinBifunctor.map (A.ι ×ₘ 𝟙 (B : SSet)))
      (Q.lift a le_sup_left) (Q.lift b le_sup_right) :=
  simplicialJoin_subcomplex_isPushout _ _ rfl

end LeanFormalizations.Quasicategories
