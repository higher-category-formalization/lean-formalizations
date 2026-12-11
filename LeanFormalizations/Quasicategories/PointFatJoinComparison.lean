module

public import LeanFormalizations.Quasicategories.StandardCylinderPointJoin

/-!
# The fat join with a point

Collapse the lower side of a simplicial cylinder to a point, then compare
with the ordinary prefixed point join. The comparison is computed using
the standard cylinder comparison in every degree. See HTT Definition 4.2.1.1 and Proposition 4.2.1.2.
-/

public section

open CategoryTheory Limits MonoidalCategory Opposite
open scoped CategoryTheory.Prod Simplicial

universe u

namespace LeanFormalizations.Quasicategories

noncomputable section

private def pointJoinMap {T U : SSet.{u}} (f : T ⟶ U) :
    simplicialJoin Δ[0] T ⟶ simplicialJoin Δ[0] U :=
  simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ f)

private theorem pointJoinMap_comp {T U V : SSet.{u}} (f : T ⟶ U) (g : U ⟶ V) :
    pointJoinMap (f ≫ g) = pointJoinMap f ≫ pointJoinMap g := by
  rw [pointJoinMap, pointJoinMap, pointJoinMap, ← Functor.map_comp]
  rfl

private theorem simplexGenerator_naturality {n m : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌) :
    (Δ[n] : SSet.{u}).map f.op (SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u}))) =
      (SSet.stdSimplex.map f).app _ (SSet.yonedaEquiv (𝟙 (Δ[m] : SSet.{u}))) := by
  rw [SSet.yonedaEquiv_naturality, Category.comp_id, ← SSet.yonedaEquiv_comp, Category.id_comp]

/-- Collapse the lower endpoint of a cylinder on any simplicial set to the prefixed point of its join. -/
def cylinderToPrefixJoin (T : SSet.{u}) : (Δ[1] : SSet.{u}) ⊗ T ⟶ simplicialJoin Δ[0] T where
  app d := ↾fun a ↦
    (cylinderToPrefixPointJoin d.unop.len ≫ pointJoinMap (SSet.yonedaEquiv.symm a.2)).app d
      (a.1, SSet.yonedaEquiv (𝟙 (Δ[d.unop.len] : SSet.{u})))
  naturality d e g := by
    rcases d with ⟨⟨n⟩⟩
    rcases e with ⟨⟨m⟩⟩
    apply ConcreteCategory.hom_ext
    rintro ⟨τ, σ⟩
    let f : (Δ[n] : SSet.{u}) ⟶ T := SSet.yonedaEquiv.symm σ
    let top := SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u}))
    let bot := SSet.yonedaEquiv (𝟙 (Δ[m] : SSet.{u}))
    let g' : ⦋m⦌ ⟶ ⦋n⦌ := g.unop
    have hσ : SSet.yonedaEquiv.symm (T.map g σ) = SSet.stdSimplex.map g' ≫ f :=
      (SSet.yonedaEquiv_symm_naturality_left g' σ).symm
    let rightPair : ((Δ[1] : SSet.{u}) ⊗ Δ[n]) _⦋n⦌ := (τ, top)
    let leftPair : ((Δ[1] : SSet.{u}) ⊗ Δ[m]) _⦋m⦌ := ((Δ[1] : SSet.{u}).map g τ, bot)
    change (cylinderToPrefixPointJoin m ≫ pointJoinMap (SSet.yonedaEquiv.symm (T.map g σ))).app _
      leftPair =
      (simplicialJoin Δ[0] T).map g ((cylinderToPrefixPointJoin n ≫ pointJoinMap f).app _ rightPair)
    have hcollapse : cylinderToPrefixPointJoin m ≫ pointJoinMap (SSet.stdSimplex.map g') =
        ((Δ[1] : SSet.{u}) ◁ SSet.stdSimplex.map g') ≫ cylinderToPrefixPointJoin n :=
      (cylinderToPrefixPointJoin_naturality g').symm
    rw [hσ, pointJoinMap_comp, ← Category.assoc, hcollapse, Category.assoc]
    have hp : ((Δ[1] : SSet.{u}) ◁ SSet.stdSimplex.map g').app _ leftPair =
        ((Δ[1] : SSet.{u}) ⊗ Δ[n]).map g rightPair :=
      Prod.ext rfl (simplexGenerator_naturality g').symm
    change (cylinderToPrefixPointJoin n ≫ pointJoinMap f).app _
      (((Δ[1] : SSet.{u}) ◁ SSet.stdSimplex.map g').app _ leftPair) = _
    rw [hp]
    exact ConcreteCategory.congr_hom
      ((cylinderToPrefixPointJoin n ≫ pointJoinMap f).naturality g) rightPair

/-- The lower endpoint of the actual cylinder collapse is the constant map to the added point. -/
theorem leftCylinderEndpoint_zero_cylinderToPrefixJoin (T : SSet.{u}) :
    leftCylinderEndpoint 0 T ≫ cylinderToPrefixJoin T =
      SSet.stdSimplex.isTerminalObj₀.from T ≫ simplicialJoinInl Δ[0] T := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro a
  let f : (Δ[n] : SSet.{u}) ⟶ T := SSet.yonedaEquiv.symm a
  let top := SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u}))
  have h : leftCylinderEndpoint 0 (Δ[n] : SSet.{u}) ≫ cylinderToPrefixPointJoin n ≫ pointJoinMap f =
      SSet.stdSimplex.isTerminalObj₀.from (Δ[n] : SSet.{u}) ≫ simplicialJoinInl Δ[0] T := by
    rw [← Category.assoc, (cylinderToPrefixPointJoin_endpoints n).1, Category.assoc]
    rw [pointJoinMap, simplicialJoinInl_naturality, Category.id_comp]
    exact congrArg (· ≫ simplicialJoinInl Δ[0] T) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  have he := ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋n⦌)) top
  exact he

/-- The upper endpoint of the actual cylinder collapse is the unchanged join factor. -/
theorem leftCylinderEndpoint_one_cylinderToPrefixJoin (T : SSet.{u}) :
    leftCylinderEndpoint 1 T ≫ cylinderToPrefixJoin T = simplicialJoinInr Δ[0] T := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  intro a
  let f : (Δ[n] : SSet.{u}) ⟶ T := SSet.yonedaEquiv.symm a
  let top := SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u}))
  have h : leftCylinderEndpoint 1 (Δ[n] : SSet.{u}) ≫ cylinderToPrefixPointJoin n ≫ pointJoinMap f =
      f ≫ simplicialJoinInr Δ[0] T := by
    rw [← Category.assoc, (cylinderToPrefixPointJoin_endpoints n).2]
    exact simplicialJoinInr_naturality (𝟙 (Δ[0] : SSet.{u})) f
  have he := ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋n⦌)) top
  change _ = (simplicialJoinInr Δ[0] T).app _ (f.app _ top) at he
  have heval : f.app _ top = a := by
    rw [← SSet.yonedaEquiv_comp, Category.id_comp, Equiv.apply_symm_apply]
  rw [heval] at he
  exact he

/-- Postcomposition on the cylinder base agrees with the actual join map. -/
theorem cylinderToPrefixJoin_naturality {T U : SSet.{u}} (f : T ⟶ U) :
    ((Δ[1] : SSet.{u}) ◁ f) ≫ cylinderToPrefixJoin U = cylinderToPrefixJoin T ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ f) := by
  apply SSet.hom_ext
  rintro ⟨⟨n⟩⟩
  apply ConcreteCategory.hom_ext
  rintro ⟨τ, σ⟩
  let s : (Δ[n] : SSet.{u}) ⟶ T := SSet.yonedaEquiv.symm σ
  let g : ((Δ[1] : SSet.{u}) ⊗ Δ[n]) _⦋n⦌ := (τ, SSet.yonedaEquiv (𝟙 (Δ[n] : SSet.{u})))
  have hs : SSet.yonedaEquiv.symm (f.app _ σ) = s ≫ f := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp, show SSet.yonedaEquiv s = σ from Equiv.apply_symm_apply _ _]
  change (cylinderToPrefixPointJoin n ≫ pointJoinMap (SSet.yonedaEquiv.symm (f.app _ σ))).app _ g =
    ((cylinderToPrefixPointJoin n ≫ pointJoinMap s) ≫ pointJoinMap f).app _ g
  rw [hs, pointJoinMap_comp, Category.assoc]

/-- On a standard simplex the natural comparison is the previously defined ordinal collapse. -/
theorem cylinderToPrefixJoin_stdSimplex (n : ℕ) :
    cylinderToPrefixJoin (Δ[n] : SSet.{u}) = cylinderToPrefixPointJoin n := by
  apply SSet.hom_ext
  rintro ⟨⟨m⟩⟩
  apply ConcreteCategory.hom_ext
  rintro ⟨τ, σ⟩
  let f := SSet.stdSimplex.objEquiv σ
  let top := SSet.yonedaEquiv (𝟙 (Δ[m] : SSet.{u}))
  let g : ((Δ[1] : SSet.{u}) ⊗ Δ[m]) _⦋m⦌ := (τ, top)
  let p : ((Δ[1] : SSet.{u}) ⊗ Δ[n]) _⦋m⦌ := (τ, σ)
  have hs : SSet.yonedaEquiv.symm σ = SSet.stdSimplex.map f := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_map]
    exact (Equiv.symm_apply_apply _ _).symm
  change (cylinderToPrefixPointJoin m ≫ pointJoinMap (SSet.yonedaEquiv.symm σ)).app _ g =
    (cylinderToPrefixPointJoin n).app _ p
  have hcollapse : cylinderToPrefixPointJoin m ≫ pointJoinMap (SSet.stdSimplex.map f) =
      ((Δ[1] : SSet.{u}) ◁ SSet.stdSimplex.map f) ≫ cylinderToPrefixPointJoin n :=
    (cylinderToPrefixPointJoin_naturality f).symm
  rw [hs, hcollapse]
  change (cylinderToPrefixPointJoin n).app _
    (((Δ[1] : SSet.{u}) ◁ SSet.stdSimplex.map f).app _ g) = _
  congr 1
  apply Prod.ext
  · rfl
  · change (SSet.stdSimplex.map f).app _ top = σ
    rw [← SSet.yonedaEquiv_comp, Category.id_comp, SSet.yonedaEquiv_map]
    exact Equiv.symm_apply_apply _ _

/-- The fat join of a point with a simplicial set collapses the lower side of its cylinder. -/
@[expose]
def pointFatJoin (T : SSet.{u}) : SSet.{u} :=
  pushout (leftCylinderEndpoint 0 T) (SSet.stdSimplex.isTerminalObj₀.from T)

/-- The comparison from the fat point join to the ordinary point join. -/
def pointFatJoinComparison (T : SSet.{u}) : pointFatJoin T ⟶ simplicialJoin Δ[0] T :=
  pushout.desc (cylinderToPrefixJoin T) (simplicialJoinInl Δ[0] T)
    (leftCylinderEndpoint_zero_cylinderToPrefixJoin T)

/-- The cylinder inclusion into the fat point join. -/
@[expose]
def pointFatJoinCylinder (T : SSet.{u}) : (Δ[1] : SSet.{u}) ⊗ T ⟶ pointFatJoin T :=
  pushout.inl (leftCylinderEndpoint 0 T) (SSet.stdSimplex.isTerminalObj₀.from T)

/-- The point included at the collapsed endpoint of the fat point join. -/
@[expose]
def pointFatJoinPoint (T : SSet.{u}) : (Δ[0] : SSet.{u}) ⟶ pointFatJoin T :=
  pushout.inr (leftCylinderEndpoint 0 T) (SSet.stdSimplex.isTerminalObj₀.from T)

/-- The comparison restricted to the actual cylinder is the natural prefix collapse. -/
@[reassoc]
theorem pointFatJoinComparison_onCylinder (T : SSet.{u}) :
    pointFatJoinCylinder T ≫ pointFatJoinComparison T = cylinderToPrefixJoin T := by
  unfold pointFatJoinCylinder pointFatJoinComparison
  exact pushout.inl_desc _ _ _

/-- The comparison restricted to the actual point is the prefix join inclusion. -/
@[reassoc]
theorem pointFatJoinComparison_onPoint (T : SSet.{u}) :
    pointFatJoinPoint T ≫ pointFatJoinComparison T = simplicialJoinInl Δ[0] T := by
  unfold pointFatJoinPoint pointFatJoinComparison
  exact pushout.inr_desc _ _ _

/-- The map of actual fat point joins induced by a map of cylinder bases. -/
def pointFatJoinMap {T U : SSet.{u}} (f : T ⟶ U) : pointFatJoin T ⟶ pointFatJoin U := by
  have h : leftCylinderEndpoint 0 T ≫ (Δ[1] : SSet.{u}) ◁ f = f ≫ leftCylinderEndpoint 0 U := by
    apply CartesianMonoidalCategory.hom_ext <;> simp [leftCylinderEndpoint]
  refine pushout.desc (((Δ[1] : SSet.{u}) ◁ f) ≫ pointFatJoinCylinder U) (pointFatJoinPoint U) ?_
  rw [← Category.assoc, h, Category.assoc]
  have hpush : leftCylinderEndpoint 0 U ≫ pointFatJoinCylinder U =
      SSet.stdSimplex.isTerminalObj₀.from U ≫ pointFatJoinPoint U := pushout.condition
  rw [hpush, ← Category.assoc]
  exact congrArg (· ≫ pointFatJoinPoint U) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- On the cylinder, the actual fat point join map is induced by the base map whiskered by the interval. -/
@[reassoc]
theorem pointFatJoinMap_onCylinder {T U : SSet.{u}} (f : T ⟶ U) :
    pointFatJoinCylinder T ≫ pointFatJoinMap f = ((Δ[1] : SSet.{u}) ◁ f) ≫ pointFatJoinCylinder U := by
  unfold pointFatJoinCylinder pointFatJoinMap
  exact pushout.inl_desc (f := leftCylinderEndpoint 0 T) (g := SSet.stdSimplex.isTerminalObj₀.from T) _ _ _

/-- On the point, the actual fat point join map is induced by the identity on the distinguished point. -/
@[reassoc]
theorem pointFatJoinMap_onPoint {T U : SSet.{u}} (f : T ⟶ U) :
    pointFatJoinPoint T ≫ pointFatJoinMap f = pointFatJoinPoint U := by
  unfold pointFatJoinPoint pointFatJoinMap
  exact pushout.inr_desc (f := leftCylinderEndpoint 0 T) (g := SSet.stdSimplex.isTerminalObj₀.from T) _ _ _

/-- The actual fat point join comparison is natural in the simplicial set being joined. -/
theorem pointFatJoinComparison_naturality {T U : SSet.{u}} (f : T ⟶ U) :
    pointFatJoinMap f ≫ pointFatJoinComparison U = pointFatJoinComparison T ≫
      simplicialJoinBifunctor.map (𝟙 (Δ[0] : SSet.{u}) ×ₘ f) := by
  apply pushout.hom_ext
  · change pointFatJoinCylinder T ≫ pointFatJoinMap f ≫ pointFatJoinComparison U =
      pointFatJoinCylinder T ≫ pointFatJoinComparison T ≫ _
    rw [← Category.assoc, pointFatJoinMap_onCylinder, Category.assoc, pointFatJoinComparison_onCylinder,
      pointFatJoinComparison_onCylinder_assoc, cylinderToPrefixJoin_naturality]
  · change pointFatJoinPoint T ≫ pointFatJoinMap f ≫ pointFatJoinComparison U =
      pointFatJoinPoint T ≫ pointFatJoinComparison T ≫ _
    rw [← Category.assoc, pointFatJoinMap_onPoint, pointFatJoinComparison_onPoint,
      pointFatJoinComparison_onPoint_assoc, simplicialJoinInl_naturality, Category.id_comp]

end

end LeanFormalizations.Quasicategories
