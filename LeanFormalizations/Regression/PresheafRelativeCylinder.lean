import LeanFormalizations

open CategoryTheory Limits HomotopicalAlgebra SSet
open LeanFormalizations.Quasicategories LeanFormalizations.Quasicategories.RightAnodyneInterval
open LeanFormalizations.PresheafCylinder
open scoped Simplicial

namespace LeanFormalizations.Regression.PresheafRelativeCylinder

noncomputable section

local instance : ModelCategory SSet.{0} := KanQuillen.model

private theorem mono_cof {X Y : SSet.{0}} {f : X ⟶ Y} (h : Mono f) : Cofibration f :=
  (cofibration_iff _).2 h

private def I : RelativeCylinderData SSet.{0} where
  cylinder := cylinder
  endpoint₀ := endpoint false
  endpoint₁ := endpoint true
  projection := projection
  endpoint₀_projection X := by simp [endpoint, projection]
  endpoint₁_projection X := by simp [endpoint, projection]
  weakEquivalence_projection X := (weakEquivalence_iff _).2 (projection_trivial X).2
  mono_map j := by
    intro hj
    have := preserves.{0}.2
    infer_instance
  mono_boundary X := (boundary_projection X).1
  pullback₀ j := (cartesian false j).flip
  pullback₁ j := (cartesian true j).flip

private def reversed : RelativeCylinderData SSet.{0} where
  __ := I
  endpoint₀ := I.endpoint₁
  endpoint₁ := I.endpoint₀
  endpoint₀_projection := I.endpoint₁_projection
  endpoint₁_projection := I.endpoint₀_projection
  mono_boundary X := by
    have e : (coprod.braiding X X).hom ≫ coprod.desc (I.endpoint₀.app X) (I.endpoint₁.app X) =
        coprod.desc (I.endpoint₁.app X) (I.endpoint₀.app X) := by
      apply coprod.hom_ext <;> simp
    rw [← e]
    exact @mono_comp _ _ _ _ _ (coprod.braiding X X).hom inferInstance _ (I.mono_boundary X)
  pullback₀ := I.pullback₁
  pullback₁ := I.pullback₀

private abbrev j := vertex.{0} false
private abbrev constant : coherentIso.{0} ⟶ coherentIso.{0} := collapse ≫ j

private instance : Mono j := by
  have := mono_ends.{0}
  have h : Mono (coprod.inl ≫ ends.{0}) := inferInstance
  simpa only [j, ends, coprod.inl_desc] using h

private instance : IsFibrant coherentIso.{0} :=
  (KanQuillen.model_spec.2.1 _).2 contractible.1

example : I.BoundaryHomotopic j (𝟙 coherentIso.{0}) (𝟙 coherentIso.{0}) :=
  (I.boundaryHomotopic_equivalence j mono_cof).refl _

example : I.BoundaryHomotopic j (𝟙 coherentIso.{0}) constant ↔
    reversed.BoundaryHomotopic j (𝟙 coherentIso.{0}) constant :=
  I.boundaryHomotopic_iff_of_cylinder j mono_cof reversed _ _

local instance (A : SSet.{0}) : ModelCategory (Under A) := RelativeInterval.underModel A

private theorem distinctRelativeMaps : (𝟙 coherentIso.{0}) ≠ constant ∧
    I.BoundaryHomotopic j (𝟙 coherentIso.{0}) constant := by
  constructor
  · intro e
    have he : (𝟙 coherentIso.{0}) = SSet.const coherentIso.x₀ := by
      simpa only [constant, j, vertex, Bool.false_eq_true, ite_false, SSet.comp_const] using e
    have hv := congrArg (fun f : coherentIso.{0} ⟶ coherentIso.{0} ↦
      f.app (Opposite.op ⦋0⦌) coherentIso.x₁) he
    have hv' : coherentIso.x₁.{0} = coherentIso.x₀ := by simpa [SSet.const] using hv
    exact Bool.false_ne_true (congrArg (fun z : coherentIso.{0} _⦋0⦌ ↦
      WalkingIso.equivBool (z.obj 0)) hv'.symm)
  · let J := Under.mk j
    let f : J ⟶ J := 𝟙 J
    let g : J ⟶ J := Under.homMk constant (by
      change j ≫ (collapse ≫ j) = j
      rw [← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext (j ≫ collapse) (𝟙 _),
        Category.id_comp])
    let P := I.relativeCylinder j mono_cof
    have hGood : P.IsGood := I.relativeCylinder_isGood j mono_cof
    let d : J ⨿ J ⟶ J := coprod.desc f g
    have hMono : Mono P.i.right :=
      ((cofibration_iff _).1 ((RelativeInterval.under_classes P.i).1.mp hGood.cofibration_i))
    let sq : CommSq d.right P.i.right (terminal.from coherentIso.{0}) (terminal.from P.I.right) :=
      ⟨terminal.hom_ext _ _⟩
    have : HasLiftingProperty P.i.right (terminal.from coherentIso.{0}) :=
      coherentIso.rlp_terminal_from _ hMono
    have h₀ : P.i₀.right ≫ sq.lift = f.right := by
      have h := congrArg Under.Hom.right P.inl_i
      rw [Under.comp_right] at h
      rw [← h, Category.assoc, sq.fac_left]
      exact congrArg Under.Hom.right (coprod.inl_desc f g)
    have h₁ : P.i₁.right ≫ sq.lift = g.right := by
      have h := congrArg Under.Hom.right P.inr_i
      rw [Under.comp_right] at h
      rw [← h, Category.assoc, sq.fac_left]
      exact congrArg Under.Hom.right (coprod.inr_desc f g)
    let k : P.I ⟶ J := Under.homMk sq.lift (by
      rw [← Under.w P.i₀, Category.assoc, h₀]
      exact Under.w f)
    exact (I.boundaryHomotopic_iff_nonempty_leftHomotopy j mono_cof f g).2
      ⟨⟨k, Under.UnderMorphism.ext h₀, Under.UnderMorphism.ext h₁⟩⟩

-- The comparison uses two cylinders that agree on a nonempty boundary and
-- on the opposite endpoint. The sections at the remaining endpoint differ.
example : (𝟙 coherentIso.{0}) ≠ constant ∧
    I.BoundaryHomotopic j (𝟙 coherentIso.{0}) constant := by
  obtain ⟨hne, _, H, h₀, h₁, hA⟩ := distinctRelativeMaps
  let K := I.projection.app coherentIso.{0} ≫ constant
  have hK₀ : I.endpoint₀.app coherentIso.{0} ≫ K = constant := by
    change I.endpoint₀.app coherentIso.{0} ≫ (I.projection.app coherentIso.{0} ≫ constant) = _
    rw [← Category.assoc, I.endpoint₀_projection]
    exact Category.id_comp constant
  have hK₁ : I.endpoint₁.app coherentIso.{0} ≫ K = constant := by
    change I.endpoint₁.app coherentIso.{0} ≫ (I.projection.app coherentIso.{0} ≫ constant) = _
    rw [← Category.assoc, I.endpoint₁_projection]
    exact Category.id_comp constant
  have hj : j ≫ constant = j := by
    change j ≫ (collapse ≫ j) = j
    rw [← Category.assoc, stdSimplex.isTerminalObj₀.hom_ext (j ≫ collapse) (𝟙 _),
      Category.id_comp]
  let u := I.endpointUnionInclusion I.endpoint₁ j
  have hLeft : pushout.inl _ j ≫ u = I.cylinder.map j := pushout.inl_desc _ _ _
  have hRight : pushout.inr _ j ≫ u = I.endpoint₁.app coherentIso.{0} :=
    pushout.inr_desc _ _ _
  have hAgree : u ≫ H = u ≫ K := by
    apply pushout.hom_ext
    · rw [← Category.assoc, hLeft, ← Category.assoc, hLeft, hA]
      change I.projection.app _ ≫ j ≫ 𝟙 _ =
        I.cylinder.map j ≫ (I.projection.app coherentIso.{0} ≫ constant)
      have hn : I.cylinder.map j ≫ I.projection.app coherentIso.{0} =
          I.projection.app _ ≫ j := I.projection.naturality j
      rw [← Category.assoc (I.cylinder.map j), hn]
      exact (congrArg (I.projection.app _ ≫ ·) ((Category.comp_id j).trans hj.symm)).trans
        (Category.assoc ..).symm
    · rw [← Category.assoc, hRight, ← Category.assoc, hRight, h₁, hK₁]
  have hBoundary : j ≫ (I.endpoint₀.app coherentIso.{0} ≫ H) =
      j ≫ (I.endpoint₀.app coherentIso.{0} ≫ K) := by
    simpa only [h₀, hK₀, Category.comp_id] using hj.symm
  have result := I.boundaryHomotopic_of_agree_on_opposite_endpoint mono_cof j false
    H K hAgree hBoundary
  exact ⟨hne, by simpa only [RelativeCylinderData.endpointAt, Bool.false_eq_true, ite_false,
    h₀, hK₀] using result⟩

example (h k : I.cylinder.obj coherentIso.{0} ⟶ coherentIso.{0})
    (hAgree : I.endpointUnionInclusion I.endpoint₀ j ≫ h = I.endpointUnionInclusion I.endpoint₀ j ≫ k)
    (hBoundary : j ≫ (I.endpoint₁.app coherentIso.{0} ≫ h) =
      j ≫ (I.endpoint₁.app coherentIso.{0} ≫ k)) :
    I.BoundaryHomotopic j (I.endpoint₁.app coherentIso.{0} ≫ h)
      (I.endpoint₁.app coherentIso.{0} ≫ k) :=
  I.boundaryHomotopic_of_agree_on_opposite_endpoint mono_cof j true h k hAgree hBoundary

end

end LeanFormalizations.Regression.PresheafRelativeCylinder
