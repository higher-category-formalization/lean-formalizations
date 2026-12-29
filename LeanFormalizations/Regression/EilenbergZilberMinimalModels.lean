import LeanFormalizations

open CategoryTheory CategoryTheory.Limits CategoryTheory.CartesianMonoidalCategory Opposite HomotopicalAlgebra LeanFormalizations
open LeanFormalizations.PresheafCylinder

open SSet MorphismProperty SimplexCategory
open LeanFormalizations.Quasicategories LeanFormalizations.Quasicategories.RightAnodyneInterval
open scoped Simplicial
namespace LeanFormalizations.Regression.EilenbergZilberMinimalModels

noncomputable section
private lemma identityOfIso {a b : SimplexCategory} (f : a ⟶ b) [IsIso f] :
    identities _ f := by
  have hab : a = b := SimplexCategory.ext (len_eq_of_isIso f)
  subst b
  rw [SimplexCategory.eq_id_of_isIso f]
  exact (identities _).id_mem a

private lemma sectionThrough {a b : SimplexCategory} (f : a ⟶ b) [Epi f]
    (i : Fin (a.len + 1)) :
    ∃ s : b ⟶ a, s ≫ f = 𝟙 b ∧ s.toOrderHom (f.toOrderHom i) = i := by
  classical
  obtain ⟨⟨s, hs⟩⟩ := isSplitEpi_of_epi f
  let k (j : Fin (b.len + 1)) := if j = f.toOrderHom i then i else s.toOrderHom j
  have hs' (j : Fin (b.len + 1)) : f.toOrderHom (s.toOrderHom j) = j :=
    congrArg (fun h : b ⟶ b => h.toOrderHom j) hs
  have hk (j : Fin (b.len + 1)) : f.toOrderHom (k j) = j := by
    by_cases hj : j = f.toOrderHom i
    · simp [k, hj]
    · simp [k, hj, hs' j]
  have m : Monotone k := by
    intro j j' hj
    by_contra! hn
    have hrev := f.toOrderHom.monotone hn.le
    rw [hk, hk] at hrev
    obtain rfl := le_antisymm hj hrev
    exact (lt_irrefl _ hn)
  let s' : b ⟶ a := Hom.mk ⟨k, m⟩
  refine ⟨s', Hom.ext _ _ (OrderHom.ext _ _ (funext hk)), ?_⟩
  change k (f.toOrderHom i) = i
  simp [k]

private noncomputable def simplexEZ : EilenbergZilber SimplexCategory where
  positive := monomorphisms _
  negative := epimorphisms _
  degree := SimplexCategory.len
  positive_wide := {
    id_mem := fun _ => inferInstanceAs (Mono _)
    comp_mem := fun f g hf hg => by
      let : Mono f := hf
      let : Mono g := hg
      exact inferInstanceAs (Mono (f ≫ g)) }
  negative_wide := {
    id_mem := fun _ => inferInstanceAs (Epi _)
    comp_mem := fun f g hf hg => by
      let : Epi f := hf
      let : Epi g := hg
      exact inferInstanceAs (Epi (f ≫ g)) }
  positive_iso := fun _ _ f hf => by
    let : IsIso f := hf
    exact inferInstanceAs (Mono f)
  negative_iso := fun _ _ f hf => by
    let : IsIso f := hf
    exact inferInstanceAs (Epi f)
  degree_iso e := len_eq_of_isIso e.hom
  positive_degree f hf hne := by
    let : Mono f := hf
    exact lt_of_le_of_ne (len_le_of_mono f) (fun e => hne (by
      let := (isIso_iff_of_mono f).mpr e
      exact identityOfIso f))
  negative_degree f hf hne := by
    let : Epi f := hf
    exact lt_of_le_of_ne (len_le_of_epi f) (fun e => hne (by
      let := (isIso_iff_of_epi f).mpr e.symm
      exact identityOfIso f))
  factorization f := ⟨⟨image f, factorThruImage f, image.ι f, image.fac f, inferInstanceAs (Epi _), inferInstanceAs (Mono _)⟩⟩
  factorization_unique {a b f} P Q := by
    obtain ⟨p, i, j, hp, hi, hj⟩ := P
    obtain ⟨q, i', j', hq, hi', hj'⟩ := Q
    let : Epi i := hi
    let : Epi i' := hi'
    let : Mono j := hj
    let : Mono j' := hj'
    have ep := SimplexCategory.image_eq hp
    have eq := SimplexCategory.image_eq hq
    subst p
    subst q
    obtain rfl := (SimplexCategory.factorThruImage_eq hp).symm.trans (SimplexCategory.factorThruImage_eq hq)
    obtain rfl := (SimplexCategory.image_ι_eq hp).symm.trans (SimplexCategory.image_ι_eq hq)
    rfl
  negative_split f hf := by
    let : Epi f := hf
    exact isSplitEpi_of_epi f
  negative_eq_of_same_sections {a b f g} hf _ hg := by
    let : Epi f := hf
    apply Hom.ext
    apply OrderHom.ext
    funext i
    obtain ⟨s, hs, hsi⟩ := sectionThrough f i
    have hsg := (hg s).mp hs
    have eq := congrArg (fun h => h.toOrderHom (f.toOrderHom i)) hsg
    change g.toOrderHom (s.toOrderHom (f.toOrderHom i)) = f.toOrderHom i at eq
    rw [hsi] at eq
    exact eq.symm

/-- The category of elements of an arbitrary simplicial set has the projected
degree and classes, and projection detects its actual representable boundary. -/
example (Y : SSet.{0}) {a b : CostructuredArrow yoneda Y} (f : a ⟶ b) :
    let E := simplexEZ.costructuredArrow yoneda Y
    E.degree b = b.left.len ∧
      (E.positive f ↔ Mono f.left) ∧ (E.negative f ↔ Epi f.left) ∧
      (E.boundary b f ↔ simplexEZ.boundary b.left f.left) :=
  ⟨simplexEZ.costructuredArrow_degree b, simplexEZ.costructuredArrow_positive_iff f,
    simplexEZ.costructuredArrow_negative_iff f, simplexEZ.mem_boundary_costructuredArrow_iff f⟩

/-- The product of simplex categories retains both components of the classes
and detects its actual two-variable representable boundary. -/
example {a b : SimplexCategory × SimplexCategory} (f : a ⟶ b) :
    let E := simplexEZ.product simplexEZ
    E.degree b = b.1.len + b.2.len ∧
      (E.positive f ↔ Mono f.1 ∧ Mono f.2) ∧ (E.negative f ↔ Epi f.1 ∧ Epi f.2) ∧
      (E.boundary b f ↔ simplexEZ.boundary b.1 f.1 ∨ simplexEZ.boundary b.2 f.2) :=
  ⟨simplexEZ.product_degree simplexEZ b, simplexEZ.product_positive_iff simplexEZ f,
    simplexEZ.product_negative_iff simplexEZ f, simplexEZ.mem_boundary_product_iff simplexEZ f⟩

/-- The general skeletal induction principle uses the original object-class
closure properties on the presheaves of the simplex category. -/
example (P : SSet.{0} → Prop) (h : EilenbergZilber.SaturatedByMonomorphisms P)
    (hΔ : ∀ a : SimplexCategory, P (uliftYoneda.{0}.obj a)) (X : SSet.{0}) : P X :=
  simplexEZ.skeletalInduction h hΔ X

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

example (X : SSet.{0}) [IsFibrant X] :
    ∃ (S' : Subfunctor X) (r : X ⟶ S'.toFunctor) (H : I.cylinder.obj X ⟶ X),
      IsFibrant S'.toFunctor ∧ trivialCofibrations _ S'.ι ∧
      (∀ (a : SimplexCategory) (x y : S'.toFunctor.obj (op a)),
        simplexEZ.SectionBoundaryHomotopic I x y → x = y) ∧
      S'.ι ≫ r = 𝟙 S'.toFunctor ∧ I.endpoint₀.app X ≫ H = 𝟙 X ∧
      I.endpoint₁.app X ≫ H = r ≫ S'.ι ∧
      I.cylinder.map S'.ι ≫ H = I.projection.app S'.toFunctor ≫ S'.ι := by
  have : PreservesColimitsOfSize.{0, 0} I.cylinder := preserves.{0}.1
  exact simplexEZ.exists_minimalModel_with_relativeDeformationRetraction I (fun h => mono_cof h)


/-- Every retraction of the constructed minimal model is a trivial fibration.
The existence claim comes from a lift against its terminal map. -/
example (X : SSet.{0}) [IsFibrant X] :
    ∃ S' : Subfunctor X, (∃ r : X ⟶ S'.toFunctor, S'.ι ≫ r = 𝟙 S'.toFunctor) ∧
      ∀ r : X ⟶ S'.toFunctor, S'.ι ≫ r = 𝟙 S'.toFunctor → trivialFibrations SSet r := by
  have : PreservesColimitsOfSize.{0, 0} I.cylinder := preserves.{0}.1
  obtain ⟨S', hf, hi, hmin⟩ := simplexEZ.exists_minimalModel I (F := X) (fun h => mono_cof h)
  let : IsFibrant S'.toFunctor := hf
  obtain ⟨r, hr, _⟩ := simplexEZ.exists_trivialFibration_retraction_of_minimalModel I
    (fun f => cofibration_iff f) S'.ι hi hmin
  exact ⟨S', ⟨r, hr⟩,
    simplexEZ.trivialFibration_of_minimalModel_retraction I (fun f => cofibration_iff f) S'.ι hi hmin⟩

example {U V X Y : SSet.{0}} (p : X ⟶ Y)
    (h : ∀ a : SimplexCategory, HasLiftingProperty
      (simplexEZ.boundary a).uliftFunctorInclusion p)
    (i : U ⟶ V) [Mono i] : HasLiftingProperty i p :=
  simplexEZ.hasLiftingProperty_mono_of_boundary p h i


/-- A Kan–Quillen minimal model has only invertible endomorphisms homotopic
to the identity for the actual interval cylinder. -/
example (X : SSet.{0}) [IsFibrant X] :
    ∃ S' : Subfunctor X, IsFibrant S'.toFunctor ∧
      trivialCofibrations SSet S'.ι ∧
      ∀ (f : S'.toFunctor ⟶ S'.toFunctor) (H : I.cylinder.obj S'.toFunctor ⟶ S'.toFunctor),
        I.endpoint₀.app S'.toFunctor ≫ H = 𝟙 S'.toFunctor →
        I.endpoint₁.app S'.toFunctor ≫ H = f → IsIso f := by
  have : PreservesColimitsOfSize.{0, 0} I.cylinder := preserves.{0}.1
  obtain ⟨S', hf, hi, hmin⟩ := simplexEZ.exists_minimalModel I (F := X) (fun h => mono_cof h)
  let : IsFibrant S'.toFunctor := hf
  exact ⟨S', hf, hi, fun f =>
    simplexEZ.isIso_of_homotopy_from_id_of_minimal f I (fun h => mono_cof h) hmin⟩


/-- Any weak equivalence between the actual Kan–Quillen minimal models is an
isomorphism. Both models use the same interval and representable boundaries. -/
example (X Y : SSet.{0}) [IsFibrant X] [IsFibrant Y] :
    ∃ (S : Subfunctor X) (T : Subfunctor Y),
      trivialCofibrations SSet S.ι ∧ trivialCofibrations SSet T.ι ∧
      ∀ f : S.toFunctor ⟶ T.toFunctor, WeakEquivalence f → IsIso f := by
  have : PreservesColimitsOfSize.{0, 0} I.cylinder := preserves.{0}.1
  obtain ⟨S, hfS, hS, hminS⟩ := simplexEZ.exists_minimalModel I (F := X) (fun hf => mono_cof hf)
  obtain ⟨T, hfT, hT, hminT⟩ := simplexEZ.exists_minimalModel I (F := Y) (fun hf => mono_cof hf)
  let : IsFibrant S.toFunctor := hfS
  let : IsFibrant T.toFunctor := hfT
  exact ⟨S, T, hS, hT, fun f hf =>
    let : WeakEquivalence f := hf
    simplexEZ.isIso_of_weakEquivalence_between_minimal I (fun hg => mono_cof hg) hminS hminT f⟩

/-- All five numbered criteria use the Kan–Quillen model and its actual cylinder. -/
example (X : SSet.{0}) [IsFibrant X] :
    List.TFAE
      [IsFibrant X ∧ ∀ (a : SimplexCategory) (x y : uliftYoneda.{0}.obj a ⟶ X),
         I.BoundaryHomotopic (simplexEZ.boundary a).uliftFunctorInclusion x y → x = y,
       ∀ (S : SSet.{0}) (p : X ⟶ S), trivialFibrations SSet p → IsIso p,
       ∀ (S : SSet.{0}) (i : S ⟶ X), IsFibrant S → trivialCofibrations SSet i → IsIso i,
       ∀ (S : SSet.{0}) (p : X ⟶ S), simplexEZ.IsMinimalComplex I S → WeakEquivalence p → IsIso p,
       ∀ (S : SSet.{0}) (i : S ⟶ X), simplexEZ.IsMinimalComplex I S → WeakEquivalence i → IsIso i] := by
  have : PreservesColimitsOfSize.{0, 0} I.cylinder := preserves.{0}.1
  exact simplexEZ.minimality_tfae I (fun f => cofibration_iff f) X


/-- Over an arbitrary simplicial set the induced cylinder uses the original
projection followed by the given structural map. -/
example (Y : SSet.{0}) (X : Over Y) :
    (I.slice Y).cylinder.obj X = Over.mk (I.projection.app X.left ≫ X.hom) :=
  I.slice_obj Y X

/-- The identity fibration is a minimal complex in the actual induced
Kan–Quillen slice model, because its corresponding presheaf is terminal. -/
example (Y : SSet.{0}) : simplexEZ.IsMinimalFibration I (𝟙 Y) := by
  refine ⟨(EilenbergZilber.isFibrant_slicePresheaf_iff (𝟙 Y)).2 inferInstance, ?_⟩
  intro a x y _
  let e := overEquivPresheafCostructuredArrow Y
  exact (Over.mkIdTerminal.isTerminalObj e.functor).hom_ext x y


private abbrev j := vertex.{0} false

private instance : Mono j := by
  have := mono_ends.{0}
  have h : Mono (coprod.inl ≫ ends.{0}) := inferInstance
  simpa only [j, ends, coprod.inl_desc] using h

private instance : IsFibrant coherentIso.{0} :=
  (KanQuillen.model_spec.2.1 _).2 contractible.1

private abbrev H : I.cylinder.obj coherentIso ⟶ coherentIso :=
  fst coherentIso coherentIso

private abbrev K : I.cylinder.obj coherentIso ⟶ coherentIso :=
  SSet.const coherentIso.x₁

private abbrev ell : I.cylinder.obj Δ[0] ⟶ coherentIso := I.cylinder.map j ≫ H

private theorem finalFace :
    I.endpoint₀.app coherentIso ≫ K = I.endpoint₁.app coherentIso ≫ H := by
  simp [I, K, H, endpoint, SSet.comp_const]

private theorem K_fixed :
    I.cylinder.map j ≫ K = I.projection.app Δ[0] ≫ I.endpoint₁.app Δ[0] ≫ ell := by
  have hh : I.endpoint₁.app (Δ[0] : SSet) ≫ ell = vertex true := by
    simp [I, endpoint, H, ell, cylinder, vertex]
  change I.cylinder.map j ≫ K = I.projection.app Δ[0] ≫ I.endpoint₁.app Δ[0] ≫ ell
  rw [hh]
  simp [K, vertex, SSet.comp_const]

example :
    ∃ L : I.cylinder.obj coherentIso ⟶ coherentIso,
      I.endpoint₀.app coherentIso ≫ L = I.endpoint₀.app coherentIso ≫ H ∧
      I.endpoint₁.app coherentIso ≫ L = I.endpoint₁.app coherentIso ≫ K ∧ I.cylinder.map j ≫ L = ell := by
  have : PreservesColimitsOfSize.{0, 0} I.cylinder := preserves.{0}.1
  exact I.exists_append_homotopy_with_moving_boundary (fun h => mono_cof h) j H K ell rfl finalFace K_fixed


example :
    ∃ L : I.cylinder.obj coherentIso ⟶ coherentIso,
      I.endpoint₁.app coherentIso ≫ L = SSet.const coherentIso.x₁ ∧ I.cylinder.map j ≫ L = ell := by
  apply I.exists_homotopy_from_terminal_endpoint (fun h => mono_cof h)
  simp [I, endpoint, H, ell, cylinder, SSet.comp_const]

example : I.endpoint₀.app (Δ[0] : SSet) ≫ ell ≠ I.endpoint₁.app (Δ[0] : SSet) ≫ ell := by
  have hl : I.endpoint₀.app (Δ[0] : SSet) ≫ ell = vertex false := by
    simp [I, endpoint, H, ell, cylinder, vertex]
  have hr : I.endpoint₁.app (Δ[0] : SSet) ≫ ell = vertex true := by
    simp [I, endpoint, H, ell, cylinder, vertex]
  rw [hl, hr]
  intro heq
  have hh := congrArg (fun f : (Δ[0] : SSet) ⟶ coherentIso =>
    f.app (Opposite.op ⦋0⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))) heq
  have he : coherentIso.x₀.{0} = coherentIso.x₁.{0} := by simpa [vertex] using hh
  have hBool := congrArg (fun z : coherentIso.{0} _⦋0⦌ ↦ WalkingIso.equivBool (z.obj 0)) he
  simp [coherentIso.x₀, coherentIso.x₁] at hBool
  exact (by decide : WalkingIso.zero ≠ WalkingIso.one) hBool

end
end LeanFormalizations.Regression.EilenbergZilberMinimalModels
