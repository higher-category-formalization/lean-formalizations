module

public import LeanFormalizations.Quasicategories.SimplicialWalkingArrow
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.RelativeCellComplex
public import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.Adjunction.Limits
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected

/-!
# Cells in the forward hom of a simplicial walking arrow

The [opening of HTT 2.2.5.1](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap2sec2-equivalence.tex#L1248-L1276)
uses a walking-arrow inclusion on a cubical boundary. In contrast, the walking-arrow
generators in [HTT A.3.2.4](https://github.com/mjdonovan/HTT/blob/38bec533b6c3f80180a4d33425dd329e21602a67/chap0-appendix.tex#L3093-L3115)
use simplicial boundaries in every dimension. We transport the actual cells, keeping the common
endpoints when attaching several cells at once. In the unmarked category `W` preserves
connected colimits, **not** arbitrary coproducts.
-/

public section

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty Opposite
open scoped Simplicial

universe u w v v' t

namespace LeanFormalizations.Quasicategories.SimplicialWalkingArrow

open RightMappingComparison
attribute [local instance] enrichedFunctorCategory
noncomputable section

private abbrev M (K : SSet.{u}) {C : SCat.{u}} (x y : C) :=
  MarkedEnrichedFunctor (A := asSCat K) .source .target x y

private def pre {K L : SSet.{u}} (i : K ⟶ L) {C : SCat.{u}} {x y : C} (a : M L x y) : M K x y :=
  ⟨walkingSimplicialArrow.map i ≫ a.val, a.property⟩

private theorem pre_eq_iff {K L : SSet.{u}} (i : K ⟶ L) {C : SCat.{u}} {x y : C}
    (a : M L x y) (b : M K x y) : walkingSimplicialArrow.map i ≫ a.val = b.val ↔
      i ≫ markedFunctorEquiv L x y a = markedFunctorEquiv K x y b := by
  change (pre i a).val = b.val ↔ _
  rw [← Subtype.ext_iff, ← (markedFunctorEquiv K x y).injective.eq_iff]
  exact iff_of_eq (congrArg (fun q ↦ q = markedFunctorEquiv K x y b) (markedFunctorEquiv_precomp i x y a))

/-- The two marked objects of the walking arrow remain present even when its hom is empty. -/
abbrev endpoints := asSCat (⊥_ SSet.{u})

/-- Add a forward hom under the two specified endpoints. -/
def withEndpoints : SSet.{u} ⥤ Under endpoints.{u} where
  obj K := Under.mk (walkingSimplicialArrow.map (initial.to K))
  map i := Under.homMk (walkingSimplicialArrow.map i) (by
    change walkingSimplicialArrow.map _ ≫ walkingSimplicialArrow.map _ = walkingSimplicialArrow.map _
    rw [← walkingSimplicialArrow.map_comp]; exact congrArg walkingSimplicialArrow.map (initial.hom_ext _ _))
  map_id _ := Under.UnderMorphism.ext (walkingSimplicialArrow.map_id _)
  map_comp _ _ := Under.UnderMorphism.ext (walkingSimplicialArrow.map_comp _ _)

private abbrev src (B : Under endpoints.{u}) := B.hom.obj .source
private abbrev tgt (B : Under endpoints.{u}) := B.hom.obj .target

private def markedEquiv (K : SSet.{u}) (B : Under endpoints.{u}) :
    (withEndpoints.obj K ⟶ B) ≃ M K (src B) (tgt B) where
  toFun f := ⟨f.right, congrArg (fun k : endpoints ⟶ B.right ↦ k.obj .source) (Under.w f),
    congrArg (fun k : endpoints ⟶ B.right ↦ k.obj .target) (Under.w f)⟩
  invFun a := Under.homMk a.val (by
    let b : M (⊥_ SSet.{u}) (src B) (tgt B) := ⟨B.hom, rfl, rfl⟩
    exact (pre_eq_iff (initial.to K) a b).2 (initial.hom_ext _ _))
  left_inv _ := Under.UnderMorphism.ext rfl
  right_inv _ := Subtype.ext rfl

/-- A strict functor under the two endpoints is exactly a simplicial map into their hom. -/
def endpointHomEquiv (K : SSet.{u}) (B : Under endpoints.{u}) :
    (withEndpoints.obj K ⟶ B) ≃ (K ⟶ B.hom.obj .source ⟶[SSet] B.hom.obj .target) :=
  (markedEquiv K B).trans (markedFunctorEquiv K _ _)

private theorem endpoint_natural (K L : SSet.{u}) (B : Under endpoints.{u}) (i : K ⟶ L)
    (g : withEndpoints.obj L ⟶ B) : endpointHomEquiv K B (withEndpoints.map i ≫ g) =
      i ≫ endpointHomEquiv L B g := markedFunctorEquiv_precomp i _ _ (markedEquiv L B g)

/-- With marked endpoints the walking arrow is left adjoint to taking the selected hom. -/
def endpointAdjunction : withEndpoints.{u} ⊣ Adjunction.rightAdjointOfEquiv endpointHomEquiv
    (fun K L B i g ↦ by exact endpoint_natural K L B i g) :=
  Adjunction.adjunctionOfEquivRight endpointHomEquiv (fun K L B i g ↦ by exact endpoint_natural K L B i g)

/-- After forgetting the endpoints, every connected colimit is still preserved. -/
instance preservesConnectedColimits (J : Type v) [Category.{v'} J] [IsConnected J] :
    PreservesColimitsOfShape J walkingSimplicialArrow.{u} := by
  let : withEndpoints.{u}.IsLeftAdjoint := ⟨_, ⟨endpointAdjunction⟩⟩
  change PreservesColimitsOfShape J (withEndpoints ⋙ Under.forget endpoints)
  infer_instance

/-- Two copies of the empty forward hom have equal coproduct injections in `SSet`.
Their images cannot be a coproduct: unmarked functors may send the two copies to
*different* objects of the same target. -/
theorem not_preserves_empty_pair :
    ¬ PreservesColimit (pair (⊥_ SSet.{u}) (⊥_ SSet.{u})) walkingSimplicialArrow := by
  intro h
  let z := ⊥_ SSet.{u}
  let left : M z (C := endpoints) .source .source := (markedFunctorEquiv z _ _).symm (initial.to _)
  let right : M z (C := endpoints) .target .target := (markedFunctorEquiv z _ _).symm (initial.to _)
  let hc := isColimitOfHasBinaryCoproductOfPreservesColimit walkingSimplicialArrow z z
  have same : (coprod.inl : z ⟶ z ⨿ z) = coprod.inr := initial.hom_ext _ _
  let d := BinaryCofan.IsColimit.desc hc left.val right.val
  have eq : left.val = right.val :=
    (BinaryCofan.IsColimit.inl_desc hc left.val right.val).symm.trans
      ((congrArg (fun i : z ⟶ z ⨿ z ↦ walkingSimplicialArrow.map i ≫ d) same).trans
        (BinaryCofan.IsColimit.inr_desc hc left.val right.val))
  exact (markedShape z).distinct (left.property.1.symm.trans
    ((congrArg (fun k : endpoints ⟶ endpoints ↦ k.obj .source) eq).trans right.property.1))

/-- The strict predecessors of a nonminimal limit form a nonempty connected chain. -/
instance preservesWellOrder (J : Type v) [LinearOrder J] [OrderBot J] :
    PreservesWellOrderContinuousOfShape J walkingSimplicialArrow.{u} where
  preservesColimitsOfShape j hj := by
    have : Nonempty (Set.Iio j) := ⟨⟨⊥, bot_lt_iff_ne_bot.mpr (fun h ↦ hj.not_isMin (h ▸ isMin_bot))⟩⟩
    infer_instance

section Attachment

variable {α : Type t} {A B : α → SSet.{u}} {g : (k : α) → A k ⟶ B k}
    {X Y : SSet.{u}} {f : X ⟶ Y} (c : AttachCells.{w} g f)

/-- The original attaching map for the cell with index `j`. -/
abbrev attaching (j : c.ι) := c.cofan₁.inj j ≫ c.g₁
private theorem cell_square (j : c.ι) : attaching c j ≫ f = g (c.π j) ≫ c.cell j := by
  rw [attaching, Category.assoc, c.isPushout.w, ← Category.assoc, c.hm, AttachCells.cell_def, Category.assoc]

variable {D : SCat.{u}} (old : asSCat X ⟶ D) (piece : ∀ j : c.ι, asSCat (B (c.π j)) ⟶ D)
  (comm : ∀ j, walkingSimplicialArrow.map (g (c.π j)) ≫ piece j =
    walkingSimplicialArrow.map (attaching c j) ≫ old)

private abbrev oldM : M X (old.obj .source) (old.obj .target) := ⟨old, rfl, rfl⟩
private def pieceM (j : c.ι) : M (B (c.π j)) (old.obj .source) (old.obj .target) :=
  ⟨piece j, congrArg (fun k : asSCat (A (c.π j)) ⟶ D ↦ k.obj .source) (comm j),
    congrArg (fun k : asSCat (A (c.π j)) ⟶ D ↦ k.obj .target) (comm j)⟩

private def foldHom : c.cofan₂.pt ⟶ (old.obj .source ⟶[SSet] old.obj .target) :=
  c.isColimit₂.desc (Cofan.mk _ fun j ↦ markedFunctorEquiv (B (c.π j)) _ _ (pieceM c old piece comm j))
private theorem fold_fac (j : c.ι) : c.cofan₂.inj j ≫ foldHom c old piece comm =
    markedFunctorEquiv _ _ _ (pieceM c old piece comm j) := c.isColimit₂.fac _ (.mk j)

private theorem hom_square :
    c.g₁ ≫ markedFunctorEquiv _ _ _ (oldM old) = c.m ≫ foldHom c old piece comm := by
  apply Cofan.IsColimit.hom_ext c.isColimit₁
  intro j
  have h : pre (g (c.π j)) (pieceM c old piece comm j) = pre (attaching c j) (oldM old) :=
    Subtype.ext (comm j)
  have k := congrArg (markedFunctorEquiv _ _ _) h
  erw [markedFunctorEquiv_precomp, markedFunctorEquiv_precomp] at k
  rw [← Category.assoc, ← Category.assoc, c.hm, Category.assoc (g (c.π j)), fold_fac]
  exact k.symm

private def glued : M Y (old.obj .source) (old.obj .target) :=
  (markedFunctorEquiv Y _ _).symm (c.isPushout.desc (markedFunctorEquiv _ _ _ (oldM old))
    (foldHom c old piece comm) (hom_square c old piece comm))

/-- Glue unmarked functors defined on the old shape and on the individual new cells.
Compatibility on a cell fixes its endpoint *objects* even for an empty attaching hom. -/
def descCells : asSCat Y ⟶ D := (glued c old piece comm).val

/-- The mediator extends the original old leg exactly. -/
theorem descCells_old : walkingSimplicialArrow.map f ≫ descCells c old piece comm = old := by
  apply (pre_eq_iff f (glued c old piece comm) (oldM old)).2
  rw [glued, Equiv.apply_symm_apply, IsPushout.inl_desc]

/-- The mediator recovers the data on each labelled characteristic map. -/
theorem descCells_cell (j : c.ι) :
    walkingSimplicialArrow.map (c.cell j) ≫ descCells c old piece comm = piece j := by
  apply (pre_eq_iff (c.cell j) (glued c old piece comm) (pieceM c old piece comm j)).2
  rw [glued, Equiv.apply_symm_apply, AttachCells.cell_def, Category.assoc, IsPushout.inr_desc, fold_fac]

/-- Unmarked enriched functors out of the image attachment are determined by the old leg
and all the original labelled cells, without assuming the enriched coproducts exist. -/
theorem cell_hom_ext {D : SCat.{u}} {m n : asSCat Y ⟶ D}
    (h : walkingSimplicialArrow.map f ≫ m = walkingSimplicialArrow.map f ≫ n)
    (e : ∀ j : c.ι,
      walkingSimplicialArrow.map (c.cell j) ≫ m = walkingSimplicialArrow.map (c.cell j) ≫ n) : m = n := by
  let a : M Y (m.obj .source) (m.obj .target) := ⟨m, rfl, rfl⟩
  let b : M Y (m.obj .source) (m.obj .target) := ⟨n,
    (congrArg (fun k : asSCat X ⟶ D ↦ k.obj .source) h).symm,
    (congrArg (fun k : asSCat X ⟶ D ↦ k.obj .target) h).symm⟩
  suffices a = b from congrArg Subtype.val this
  apply (markedFunctorEquiv _ _ _).injective
  have leg {T : SSet.{u}} (i : T ⟶ Y)
      (hi : walkingSimplicialArrow.map i ≫ m = walkingSimplicialArrow.map i ≫ n) :=
    congrArg (markedFunctorEquiv T _ _) (show pre i a = pre i b from Subtype.ext hi)
  apply c.hom_ext
  · exact (markedFunctorEquiv_precomp f _ _ a).symm.trans ((leg f h).trans (markedFunctorEquiv_precomp f _ _ b))
  · intro j
    exact (markedFunctorEquiv_precomp _ _ _ a).symm.trans
      ((leg _ (e j)).trans (markedFunctorEquiv_precomp _ _ _ b))

variable [HasCoproduct (fun j : c.ι ↦ walkingSimplicialArrow.obj (A (c.π j)))]
  [HasCoproduct (fun j : c.ι ↦ walkingSimplicialArrow.obj (B (c.π j)))]

/-- Attach the same labelled cells using coproducts in the unmarked enriched category.
The common endpoints are enforced by the square, not by identifying the endpoints
in the coproducts. Only the two coproducts used at this stage are required. -/
@[expose] def mapAttachCells : AttachCells.{w} (fun k ↦ walkingSimplicialArrow.map (g k))
    (walkingSimplicialArrow.map f) :=
  let FA := fun j : c.ι ↦ walkingSimplicialArrow.obj (A (c.π j))
  let FB := fun j : c.ι ↦ walkingSimplicialArrow.obj (B (c.π j))
  { ι := c.ι
    π := c.π
    cofan₁ := _
    cofan₂ := _
    isColimit₁ := coproductIsCoproduct _
    isColimit₂ := coproductIsCoproduct _
    m := Sigma.desc (fun j ↦ walkingSimplicialArrow.map (g (c.π j)) ≫ Sigma.ι FB j)
    hm j := Sigma.ι_comp_desc _ j
    g₁ := Sigma.desc (fun j ↦ walkingSimplicialArrow.map (attaching c j))
    g₂ := Sigma.desc (fun j ↦ walkingSimplicialArrow.map (c.cell j))
    isPushout := by
      have w : Sigma.desc (fun j ↦ walkingSimplicialArrow.map (attaching c j)) ≫ walkingSimplicialArrow.map f =
          Sigma.desc (fun j ↦ walkingSimplicialArrow.map (g (c.π j)) ≫ Sigma.ι FB j) ≫
            Sigma.desc (fun j ↦ walkingSimplicialArrow.map (c.cell j)) := by
        apply Sigma.hom_ext
        intro j
        simp only [Sigma.ι_comp_desc_assoc, Category.assoc, Sigma.ι_comp_desc, ← Functor.map_comp]
        exact congrArg walkingSimplicialArrow.map (cell_square c j)
      refine IsPushout.of_isColimit (PushoutCocone.IsColimit.mk w (fun s ↦ ?_) ?_ ?_ ?_)
      · refine descCells c s.inl (fun j ↦ Sigma.ι FB j ≫ s.inr) (fun j ↦ ?_)
        have e := congrArg (Sigma.ι FA j ≫ ·) s.condition.symm
        simp only [Sigma.ι_comp_desc_assoc, Category.assoc] at e
        exact e
      · intro s
        exact descCells_old ..
      · intro s
        apply Sigma.hom_ext
        intro j
        erw [Sigma.ι_comp_desc_assoc, descCells_cell]
        rfl
      · intro s m h₁ h₂
        apply cell_hom_ext c
        · exact h₁.trans (descCells_old ..).symm
        · intro j
          erw [descCells_cell]
          have e := congrArg (Sigma.ι FB j ≫ ·) h₂
          simp only [Sigma.ι_comp_desc_assoc] at e
          exact e }

/-- The attaching and characteristic maps are the images of the original labelled maps. -/
theorem mapAttachCells_legs (j : c.ι) :
    (mapAttachCells c).cofan₁.inj j ≫ (mapAttachCells c).g₁ =
      walkingSimplicialArrow.map (attaching c j) ∧
      (mapAttachCells c).cell j = walkingSimplicialArrow.map (c.cell j) :=
  ⟨Sigma.ι_comp_desc _ _, Sigma.ι_comp_desc _ _⟩

end Attachment

section Complex

variable {J : Type v} [LinearOrder J] [OrderBot J] [SuccOrder J] [WellFoundedLT J]
  {α : J → Type t} {A B : (j : J) → α j → SSet.{u}} {g : (j : J) → (a : α j) → A j a ⟶ B j a}
  {X Y : SSet.{u}} {f : X ⟶ Y} (c : RelativeCellComplex.{w} g f)
  (hA : ∀ j hj, HasCoproduct (fun k : (c.attachCells j hj).ι ↦
    walkingSimplicialArrow.obj (A j ((c.attachCells j hj).π k))))
  (hB : ∀ j hj, HasCoproduct (fun k : (c.attachCells j hj).ι ↦
    walkingSimplicialArrow.obj (B j ((c.attachCells j hj).π k))))

/-- Map an entire relative cell presentation, preserving its limit stages and its final
colimit. Coproducts are needed only for the families in each successor step. -/
@[expose] def mapRelativeCellComplex : RelativeCellComplex.{w}
    (fun j a ↦ walkingSimplicialArrow.map (g j a)) (walkingSimplicialArrow.map f) where
  toTransfiniteCompositionOfShape := c.toTransfiniteCompositionOfShape.map walkingSimplicialArrow
  attachCells j hj := by
    letI := hA j hj
    letI := hB j hj
    exact mapAttachCells (c.attachCells j hj)

/-- Keep the label of a cell and its characteristic map into the final colimit. -/
theorem mapRelativeCellComplex_ι (γ : c.Cells) :
    let image : (mapRelativeCellComplex c hA hB).Cells := ⟨γ.j, γ.hj, γ.k⟩
    image.ι = walkingSimplicialArrow.map γ.ι := by
  let := hA γ.j γ.hj
  let := hB γ.j γ.hj
  change (mapAttachCells (c.attachCells γ.j γ.hj)).cell γ.k ≫
    (walkingSimplicialArrow.map (c.incl.app (Order.succ γ.j)) ≫ 𝟙 _) = _
  rw [Category.comp_id, (mapAttachCells_legs _ _).2]
  exact (walkingSimplicialArrow.map_comp _ _).symm

end Complex

/-- In particular the image of a simplicial mono has a relative presentation by
walking arrows on simplex boundary inclusions, with the original nondegenerate cells. -/
@[expose] def boundaryComplexOfMono {X Y : SSet.{u}} (i : X ⟶ Y) [Mono i]
    (hA : ∀ n, HasCoproduct (fun _ : SSet.relativeCellComplexOfMono.Cell i n ↦
      walkingSimplicialArrow.obj (∂Δ[n] : SSet.{u})))
    (hB : ∀ n, HasCoproduct (fun _ : SSet.relativeCellComplexOfMono.Cell i n ↦
      walkingSimplicialArrow.obj (Δ[n] : SSet.{u}))) :
    RelativeCellComplex.{u} (fun (n : ℕ) (_ : Unit) ↦ walkingSimplicialArrow.map ∂Δ[n].ι)
      (walkingSimplicialArrow.map i) :=
  mapRelativeCellComplex (SSet.relativeCellComplexOfMono i) (fun j _ ↦ hA j) (fun j _ ↦ hB j)

end
end LeanFormalizations.Quasicategories.SimplicialWalkingArrow
