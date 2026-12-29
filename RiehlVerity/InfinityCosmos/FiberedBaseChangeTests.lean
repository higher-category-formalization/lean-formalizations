module

import RiehlVerity.InfinityCosmos.FiberedBaseChange
import RiehlVerity.InfinityCosmos.FiberedTerminal

/-!
# Base change consumers

Use the actual slice arrows and transport both adjunction cells. Apply both
directions in succession to the adjunction supplied by a fibered terminal element.
-/

open CategoryTheory SimplicialCategory Bicategory

universe v u

namespace LeanFormalizations.FiberedBaseChangeTests

open InfinityCosmos HomotopyTwoCategory Slice

variable {C : Type u} [Category.{v} C] [SimplicialCategory C]
  {K : InfinityCosmos C} {A B D : C} (k : A ⟶ B) (l : A ⟶ D) (hl : K.isofibrations l)

private theorem pullback_cells {p q : K.Slice B} {f : p ⟶ q} {g : q ⟶ p}
    (a : ofHom f ⊣ ofHom g) :
    let F := mapEnriched (reindex K k)
    ∃ d : ofHom ((underlyingFunctor (reindex K k)).map f) ⊣
        ofHom ((underlyingFunctor (reindex K k)).map g),
      d.unit = eqToHom (F.map_id (of p)).symm ≫ F.map₂ a.unit ≫
        eqToHom (F.map_comp (ofHom f) (ofHom g)) ∧
      d.counit = eqToHom (F.map_comp (ofHom g) (ofHom f)).symm ≫ F.map₂ a.counit ≫
        eqToHom (F.map_id (of q)) :=
  ⟨reindexAdjunction K k a, StrictPseudofunctor.mapAdjunction_unit' _ a,
    StrictPseudofunctor.mapAdjunction_counit' _ a⟩

private theorem projection_cells {p q : K.Slice A} {f : p ⟶ q} {g : q ⟶ p}
    (a : ofHom f ⊣ ofHom g) :
    let F := mapEnriched (project K l hl)
    ∃ d : ofHom ((underlyingFunctor (project K l hl)).map f) ⊣
        ofHom ((underlyingFunctor (project K l hl)).map g),
      d.unit = eqToHom (F.map_id (of p)).symm ≫ F.map₂ a.unit ≫
        eqToHom (F.map_comp (ofHom f) (ofHom g)) ∧
      d.counit = eqToHom (F.map_comp (ofHom g) (ofHom f)).symm ≫ F.map₂ a.counit ≫
        eqToHom (F.map_id (of q)) :=
  ⟨projectAdjunction K l hl a, StrictPseudofunctor.mapAdjunction_unit' _ a,
    StrictPseudofunctor.mapAdjunction_counit' _ a⟩

private theorem span_arrows {p q : K.Slice B} (f : p ⟶ q) :
    ((underlyingFunctor (project K l hl)).map ((underlyingFunctor (reindex K k)).map f)).left ≫
      reindexFst K k q = reindexFst K k p ≫ f.left :=
  (congrArg (· ≫ reindexFst K k q)
    (project_left K l hl ((underlyingFunctor (reindex K k)).map f))).trans
      (reindex_left K k f)

private theorem terminal_span (p : K.Slice B) (h : p.HasFiberedTerminal) :
    let F := underlyingFunctor (reindex K k) ⋙ underlyingFunctor (project K l hl)
    ∃ r : Slice.identity K B ⟶ p, Nonempty (ofHom (F.map p.toIdentity) ⊣ ofHom (F.map r)) ∧
      (F.map r).left ≫ reindexFst K k p = reindexFst K k (Slice.identity K B) ≫ r.left := by
  obtain ⟨r, ⟨a⟩⟩ := h
  exact ⟨r, ⟨projectAdjunction K l hl (reindexAdjunction K k a)⟩, span_arrows k l hl r⟩

end LeanFormalizations.FiberedBaseChangeTests
