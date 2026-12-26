import LeanFormalizations

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite SSet
open scoped Simplicial

namespace LeanFormalizations.Quasicategories

/-- A simplex is an arbitrary Boolean labeling of its 1-simplices, including degeneracies. -/
private abbrev edgeLabels : SSet.{0} where
  obj n := ((⦋1⦌ ⟶ n.unop) → Bool)
  map f := ↾fun s θ ↦ s (θ ≫ f.unop)
  map_id _ := by ext s θ; simp
  map_comp f g := by ext s θ; simp [Category.assoc]

private def fromLabels {K : SSet.{0}} (label : K _⦋1⦌ → Bool) : K ⟶ edgeLabels where
  app n := ↾fun s θ ↦ label (K.map θ.op s)
  naturality n m f := by
    ext s θ
    change label (K.map θ.op (K.map f s)) = label (K.map (θ ≫ f.unop).op s)
    rw [op_comp, Quiver.Hom.op_unop, Functor.map_comp_apply]

private theorem label_ext {K : SSet.{0}} {f g : K ⟶ edgeLabels}
    (h : ∀ s : K _⦋1⦌, f.app (op ⦋1⦌) s (𝟙 _) = g.app (op ⦋1⦌) s (𝟙 _)) :
    f = g := by
  ext n s θ
  have labelAt (k : K ⟶ edgeLabels) :
      k.app (op ⦋1⦌) (K.map θ.op s) (𝟙 _) = k.app n s θ := by
    have e := congrFun (NatTrans.naturality_apply k θ.op s) (𝟙 _)
    change k.app (op ⦋1⦌) (K.map θ.op s) (𝟙 _) = k.app n s (𝟙 _ ≫ θ) at e
    rwa [Category.id_comp] at e
  exact (labelAt f).symm.trans ((h _).trans (labelAt g))

private instance : edgeLabels.Quasicategory := by
  apply (quasicategory_iff_innerFibration _).2
  constructor
  intro A B i hi
  constructor
  intro f g sq
  let : Mono i := innerHornInclusions_le_monomorphisms _ hi
  let u := i.app (op ⦋1⦌)
  let label := fun a : A _⦋1⦌ ↦ f.app (op ⦋1⦌) a (𝟙 _)
  let extension := Function.extend u label fun _ ↦ false
  refine ⟨⟨fromLabels extension, label_ext ?_, terminalIsTerminal.hom_ext _ _⟩⟩
  intro a
  change extension (B.map (𝟙 _).op (u a)) = label a
  rw [op_id, CategoryTheory.Functor.map_id]
  exact (injective_of_mono u).extend_apply _ _ _

private def vertex : edgeLabels _⦋0⦌ := fun _ ↦ false

private noncomputable def cylinder : edgeLabels ⊗ (Δ[1] : SSet.{0}) ⟶ edgeLabels :=
  fromLabels fun s ↦
    if s.2 1 = 0 then s.1 (𝟙 _) else decide (s.2 0 = 0)

private noncomputable def contraction : SSet.Homotopy (𝟙 edgeLabels) (SSet.const vertex) where
  h := cylinder
  h₀ := by
    apply label_ext
    intro s
    change (if ((SSet.ι₀.app _ s).2 1) = 0 then (SSet.ι₀.app _ s).1 (𝟙 _)
      else decide ((SSet.ι₀.app _ s).2 0 = 0)) = s (𝟙 _)
    rfl
  h₁ := by
    apply label_ext
    intro s
    change (if ((SSet.ι₁.app _ s).2 1) = 0 then (SSet.ι₁.app _ s).1 (𝟙 _)
      else decide ((SSet.ι₁.app _ s).2 0 = 0)) = false
    rfl
  rel := by
    ext n s
    exact s.1.property.elim

private theorem componentLabel (θ : ⦋1⦌ ⟶ ⦋1⦌) :
    (contractionEdgeAt vertex contraction).edge θ =
      decide (θ.toOrderHom 0 = 0 ∧ θ.toOrderHom 1 = 1) := by
  have h := congrArg SSet.yonedaEquiv (contractionEdgeAt_yonedaEquiv_symm vertex contraction)
  rw [Equiv.apply_symm_apply] at h
  rw [h]
  change (if θ.toOrderHom 1 = 0 then false else decide (θ.toOrderHom 0 = 0)) = _
  generalize θ.toOrderHom 0 = x
  generalize θ.toOrderHom 1 = y
  fin_cases x <;> fin_cases y <;> decide

private def triangle : edgeLabels _⦋2⦌ := fun θ ↦
  decide (θ.toOrderHom 0 = 1 ∧ θ.toOrderHom 1 = 2)

private theorem componentClass :
    HomotopyCategory.homMk (contractionEdgeAt vertex contraction) =
      𝟙 (HomotopyCategory.mk vertex) := by
  let e := contractionEdgeAt vertex contraction
  let i := Edge.id vertex
  have T : Edge.CompStruct i e i := Edge.CompStruct.ofTruncated {
    simplex := triangle
    d₂ := by
      funext θ
      change decide ((2 : Fin 3).succAbove (θ.toOrderHom 0) = 1 ∧
        (2 : Fin 3).succAbove (θ.toOrderHom 1) = 2) = false
      generalize θ.toOrderHom 1 = y
      fin_cases y <;> simp
    d₀ := by
      funext θ
      change triangle (θ ≫ SimplexCategory.δ 0) = e.edge θ
      rw [componentLabel]
      change decide ((0 : Fin 3).succAbove (θ.toOrderHom 0) = 1 ∧
        (0 : Fin 3).succAbove (θ.toOrderHom 1) = 2) = _
      generalize θ.toOrderHom 0 = x
      generalize θ.toOrderHom 1 = y
      fin_cases x <;> fin_cases y <;> decide
    d₁ := by
      funext θ
      change decide ((1 : Fin 3).succAbove (θ.toOrderHom 0) = 1 ∧
        (1 : Fin 3).succAbove (θ.toOrderHom 1) = 2) = false
      generalize θ.toOrderHom 0 = x
      fin_cases x <;> simp }
  simpa only [i, HomotopyCategory.homMk_id, Category.id_comp] using
    HomotopyCategory.homMk_comp_homMk T

example : contractionEdgeAt vertex contraction ≠ Edge.id vertex := by
  intro h
  have he := congrArg (fun e : Edge vertex vertex ↦ e.edge (𝟙 _)) h
  rw [componentLabel] at he
  exact Bool.noConfusion he

example : rightAnodyneExtensions (SSet.const vertex : (Δ[0] : SSet.{0}) ⟶ edgeLabels) :=
  rightAnodyneExtensions_of_homotopyIdentityContraction vertex contraction componentClass

end LeanFormalizations.Quasicategories
