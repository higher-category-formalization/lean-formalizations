module

public import LeanFormalizations.Quasicategories.RightMappingSpaces

/-!
# The cosimplicial collapsed cone for right mapping spaces

For a simplicial set T, collapse the base of T ⋆ Δ[0] to one point.
The collapsed base marks the source and the cone point marks the target.
On standard simplices this gives the cosimplicial simplicial set J of
[HTT §2.2.2](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec2-equivalence.tex#L258-L266).
Maps from J preserving both marks present the simplices of the right mapping
space. This is an input to the [coherent Hom comparison in HTT §2.2.4](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec2-equivalence.tex#L816-L833).
-/

@[expose] public section

open CategoryTheory Limits Opposite
open scoped Simplicial CategoryTheory.Prod

universe u

namespace LeanFormalizations.Quasicategories
noncomputable section

/-- Collapse the first summand of the join with a point to a single vertex. -/
abbrev rightMappingCone (T : SSet.{u}) : SSet.{u} :=
  pushout (simplicialJoinInl T (Δ[0] : SSet.{u})) (SSet.stdSimplex.isTerminalObj₀.from T)

/-- The induced map on collapsed cones acts on the free factor of the join. -/
def rightMappingConeMap {T U : SSet.{u}} (k : T ⟶ U) :
    rightMappingCone T ⟶ rightMappingCone U :=
  pushout.desc (simplicialJoinBifunctor.map (k ×ₘ 𝟙 Δ[0]) ≫ pushout.inl _ _)
    (pushout.inr _ _) (by
      rw [← Category.assoc, simplicialJoinInl_naturality, Category.assoc,
        pushout.condition, ← Category.assoc,
        SSet.stdSimplex.isTerminalObj₀.hom_ext (k ≫ SSet.stdSimplex.isTerminalObj₀.from U)
          (SSet.stdSimplex.isTerminalObj₀.from T)])

@[reassoc]
theorem rightMappingCone_inl_map {T U : SSet.{u}} (k : T ⟶ U) :
    pushout.inl (simplicialJoinInl T Δ[0]) (SSet.stdSimplex.isTerminalObj₀.from T) ≫
      rightMappingConeMap k =
    simplicialJoinBifunctor.map (k ×ₘ 𝟙 Δ[0]) ≫ pushout.inl _ _ :=
  pushout.inl_desc _ _ _

/-- The point to which the whole first summand is collapsed. -/
abbrev rightMappingConeSource (T : SSet.{u}) : (Δ[0] : SSet.{u}) ⟶ rightMappingCone T :=
  pushout.inr _ _

/-- The original cone point, at the right end of the join. -/
abbrev rightMappingConeTarget (T : SSet.{u}) : (Δ[0] : SSet.{u}) ⟶ rightMappingCone T :=
  simplicialJoinInr T Δ[0] ≫ pushout.inl _ _

@[reassoc (attr := simp)]
theorem rightMappingConeSource_map {T U : SSet.{u}} (k : T ⟶ U) :
    rightMappingConeSource T ≫ rightMappingConeMap k = rightMappingConeSource U :=
  pushout.inr_desc _ _ _

@[reassoc (attr := simp)]
theorem rightMappingConeTarget_map {T U : SSet.{u}} (k : T ⟶ U) :
    rightMappingConeTarget T ≫ rightMappingConeMap k = rightMappingConeTarget U := by
  rw [rightMappingConeTarget, Category.assoc, rightMappingCone_inl_map,
    ← Category.assoc, simplicialJoinInr_naturality, Category.id_comp]

/-- The cosimplicial object J obtained by collapsing the first block of
the join of each standard simplex with a point. -/
def rightMappingWeight : CosimplicialObject SSet.{u} where
  obj d := rightMappingCone (SSet.stdSimplex.obj d)
  map k := rightMappingConeMap (SSet.stdSimplex.map k)
  map_id d := by
    rw [CategoryTheory.Functor.map_id]
    apply pushout.hom_ext
    · rw [rightMappingCone_inl_map, Category.comp_id]
      exact (congrArg (· ≫ _) (simplicialJoinBifunctor.map_id _)).trans (Category.id_comp _)
    · rw [rightMappingConeMap, pushout.inr_desc, Category.comp_id]
  map_comp k l := by
    rw [CategoryTheory.Functor.map_comp]
    apply pushout.hom_ext
    · rw [rightMappingCone_inl_map, rightMappingCone_inl_map_assoc,
        rightMappingCone_inl_map, ← Category.assoc, ← simplicialJoinBifunctor.map_comp,
        prod_comp, Category.id_comp]
    · simp only [rightMappingConeMap, pushout.inr_desc, pushout.inr_desc_assoc]

/-- The marked source in J. -/
def rightMappingWeightSource :
    (Functor.const SimplexCategory).obj (Δ[0] : SSet.{u}) ⟶ rightMappingWeight where
  app d := rightMappingConeSource (SSet.stdSimplex.obj d)
  naturality _ _ k := (Category.id_comp _).trans
    (rightMappingConeSource_map (SSet.stdSimplex.map k)).symm

/-- The marked target in J. -/
def rightMappingWeightTarget :
    (Functor.const SimplexCategory).obj (Δ[0] : SSet.{u}) ⟶ rightMappingWeight where
  app d := rightMappingConeTarget (SSet.stdSimplex.obj d)
  naturality _ _ k := (Category.id_comp _).trans
    (rightMappingConeTarget_map (SSet.stdSimplex.map k)).symm

@[reassoc (attr := simp)]
theorem rightMappingWeightSource_map {c d : SimplexCategory} (k : c ⟶ d) :
    rightMappingWeightSource.{u}.app c ≫ rightMappingWeight.map k =
      rightMappingWeightSource.app d :=
  rightMappingConeSource_map (SSet.stdSimplex.map k)

@[reassoc (attr := simp)]
theorem rightMappingWeightTarget_map {c d : SimplexCategory} (k : c ⟶ d) :
    rightMappingWeightTarget.{u}.app c ≫ rightMappingWeight.map k =
      rightMappingWeightTarget.app d :=
  rightMappingConeTarget_map (SSet.stdSimplex.map k)

variable {X : SSet.{u}}

/-- A map from the join constant on the entire base and on the cone point
descends uniquely to a map from the collapsed cone with the prescribed marks. -/
def rightMappingConeDescEquiv (T : SSet.{u}) (x y : X _⦋0⦌) :
    { a : simplicialJoin T (Δ[0] : SSet.{u}) ⟶ X //
      simplicialJoinInl T Δ[0] ≫ a = SSet.const x ∧
      simplicialJoinInr T Δ[0] ≫ a = SSet.const y } ≃
    { g : rightMappingCone T ⟶ X //
      rightMappingConeSource T ≫ g = SSet.const x ∧
      rightMappingConeTarget T ≫ g = SSet.const y } where
  toFun a := ⟨pushout.desc a.val (SSet.const x)
      (a.property.1.trans (SSet.comp_const _ _).symm),
    pushout.inr_desc _ _ _, by
      rw [rightMappingConeTarget, Category.assoc, pushout.inl_desc, a.property.2]⟩
  invFun g := ⟨pushout.inl _ _ ≫ g.val, by
    rw [← Category.assoc, pushout.condition, Category.assoc, ← rightMappingConeSource,
      g.property.1, SSet.comp_const], (Category.assoc _ _ _).symm.trans g.property.2⟩
  left_inv a := Subtype.ext (pushout.inl_desc _ _ _)
  right_inv g := by
    apply Subtype.ext
    apply pushout.hom_ext
    · exact pushout.inl_desc _ _ _
    · exact (pushout.inr_desc _ _ _).trans g.property.1.symm

/-- Restricting the descended map to the join recovers the original extension. -/
theorem rightMappingConeDescEquiv_inl (T : SSet.{u}) (x y : X _⦋0⦌) (a) :
    pushout.inl (simplicialJoinInl T Δ[0]) (SSet.stdSimplex.isTerminalObj₀.from T) ≫
      (rightMappingConeDescEquiv T x y a).val = a.val :=
  pushout.inl_desc _ _ _

/-- Maps into the right mapping space are represented by the collapsed cone
with prescribed source and target, for arbitrary test simplicial sets. -/
def rightMappingSpaceConeEquiv (T : SSet.{u}) (x y : X _⦋0⦌) :
    (T ⟶ rightMappingSpace x y) ≃
      { g : rightMappingCone T ⟶ X //
        rightMappingConeSource T ≫ g = SSet.const x ∧
        rightMappingConeTarget T ≫ g = SSet.const y } :=
  (rightMappingSpaceHomEquiv T x y).trans (rightMappingConeDescEquiv T x y)

/-- Restriction along any map of test simplicial sets acts by the cone map. -/
theorem rightMappingSpaceConeEquiv_pre {T U : SSet.{u}} (x y : X _⦋0⦌)
    (k : U ⟶ T) (a : T ⟶ rightMappingSpace x y) :
    (rightMappingSpaceConeEquiv U x y (k ≫ a)).val =
      rightMappingConeMap k ≫ (rightMappingSpaceConeEquiv T x y a).val := by
  apply pushout.hom_ext
  · simp only [rightMappingSpaceConeEquiv, Equiv.trans_apply, rightMappingCone_inl_map_assoc,
      rightMappingConeDescEquiv_inl]
    exact rightMappingSpaceHomEquiv_naturality x y k a
  · rw [← rightMappingConeSource, rightMappingConeSource_map_assoc]
    exact (rightMappingSpaceConeEquiv U x y (k ≫ a)).property.1.trans
      (rightMappingSpaceConeEquiv T x y a).property.1.symm

/-- An ambient map acts on the representing map by postcomposition. -/
theorem rightMappingSpaceConeEquiv_post {Y T : SSet.{u}} (f : X ⟶ Y) (x y : X _⦋0⦌)
    (a : T ⟶ rightMappingSpace x y) :
    (rightMappingSpaceConeEquiv T (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y)
      (a ≫ rightMappingSpaceMap f x y)).val = (rightMappingSpaceConeEquiv T x y a).val ≫ f := by
  apply pushout.hom_ext
  · rw [← Category.assoc]
    simp only [rightMappingSpaceConeEquiv, Equiv.trans_apply, rightMappingConeDescEquiv_inl,
      rightMappingSpaceMap_homEquiv]
  · rw [← Category.assoc, ← rightMappingConeSource,
      (rightMappingSpaceConeEquiv T x y a).property.1, SSet.const_comp]
    exact (rightMappingSpaceConeEquiv T _ _ _).property.1

/-- The simplices of the right mapping space are the maps from J carrying
its ordered marked points to the given vertices. -/
def rightMappingSpaceSimplexEquiv (d : SimplexCategory) (x y : X _⦋0⦌) :
    (rightMappingSpace x y).obj (op d) ≃
      { g : rightMappingWeight.obj d ⟶ X //
        rightMappingWeightSource.app d ≫ g = SSet.const x ∧
        rightMappingWeightTarget.app d ≫ g = SSet.const y } :=
  SSet.yonedaEquiv.symm.trans (rightMappingSpaceConeEquiv (SSet.stdSimplex.obj d) x y)

/-- Every simplex operator acts by precomposition with the corresponding map of J. -/
theorem rightMappingSpaceSimplexEquiv_naturality {c d : SimplexCategory} (x y : X _⦋0⦌)
    (k : c ⟶ d) (a : (rightMappingSpace x y).obj (op d)) :
    (rightMappingSpaceSimplexEquiv c x y ((rightMappingSpace x y).map k.op a)).val =
      rightMappingWeight.map k ≫ (rightMappingSpaceSimplexEquiv d x y a).val := by
  have h := rightMappingSpaceConeEquiv_pre x y (SSet.stdSimplex.map k) (SSet.yonedaEquiv.symm a)
  rw [SSet.yonedaEquiv_symm_naturality_left] at h
  exact h

/-- Postcomposition on the right mapping space postcomposes the marked map from J. -/
theorem rightMappingSpaceSimplexEquiv_map {Y : SSet.{u}} (f : X ⟶ Y)
    (d : SimplexCategory) (x y : X _⦋0⦌) (a : (rightMappingSpace x y).obj (op d)) :
    (rightMappingSpaceSimplexEquiv d (f.app (op ⦋0⦌) x) (f.app (op ⦋0⦌) y)
      ((rightMappingSpaceMap f x y).app (op d) a)).val =
        (rightMappingSpaceSimplexEquiv d x y a).val ≫ f := by
  have h := rightMappingSpaceConeEquiv_post f x y (SSet.yonedaEquiv.symm a)
  rw [SSet.yonedaEquiv_symm_comp] at h
  exact h

end
end LeanFormalizations.Quasicategories
