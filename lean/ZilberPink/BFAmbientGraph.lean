import ZilberPink.BFGraph

/-!
# Locally closed graphs in external powers

Replacing the parameter by its ambient projective space
preserves the Segre coordinates at every stage. Thus the
simultaneous graph is a locally closed embedding even
when the source is not defined over the algebraic numbers.
-/

namespace ZilberPink.Coordinates.ModelObj

open Set Topology ProjectiveModel

variable {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] {n m k : ℕ}

private def Shares (M : ProjectiveModel X n) (N : ProjectiveModel Y m) (f : X → Y) : Prop :=
  ∃ e : m = n, M.SameCoordinates (e ▸ N) f

private theorem Shares.segre_right {M : ProjectiveModel X n} {N : ProjectiveModel Y m} {f : X → Y}
    (h : Shares M N f) (P : ProjectiveModel Z k) :
    Shares (M.segre P) (N.segre P) (fun t => Product.mk (f t.fst) t.snd) := by
  obtain ⟨rfl, h⟩ := h
  exact ⟨rfl, h.segre_right P⟩

private theorem Shares.embedding {M : ProjectiveModel X n} {N : ProjectiveModel Y m} {f : X → Y}
    (h : Shares M N f) : IsEmbedding f ∧ IsLocallyClosed (range f) := by
  obtain ⟨rfl, h⟩ := h
  exact ⟨h.isEmbedding, h.isLocallyClosed_range⟩

variable (S B : ModelObj)

private theorem ambient_extension (i : ℕ) :
    ∃ g : (S.power B i).X → (S.ambient.power B i).X, Shares (S.power B i).M (S.ambient.power B i).M g ∧
      ∀ f : Fin i → S.X → B.X, S.powerMap S.ambient B S.intoAmbient f = g ∘ S.powerMap S B id f := by
  induction i with
  | zero => exact ⟨S.intoAmbient, ⟨rfl, S.intoAmbient_coordinates⟩, fun _ => rfl⟩
  | succ i ih =>
    obtain ⟨g, he, hg⟩ := ih
    refine ⟨fun t => Product.mk (g t.fst) t.snd, he.segre_right B.M, fun f => funext fun x => ?_⟩
    exact Product.ext (congrFun (hg (Fin.tail f)) x) rfl

variable {i : ℕ} {f : Fin i → S.X → B.X}

theorem embedding_ambient_powerMap (hf : ∀ j, S.M.RegularInCharts B.M (f j)) :
    IsEmbedding (S.powerMap S.ambient B S.intoAmbient f) ∧
      IsLocallyClosed (range (S.powerMap S.ambient B S.intoAmbient f)) := by
  obtain ⟨g, he, hg⟩ := ambient_extension S B i
  obtain ⟨hu, hl⟩ := he.embedding
  have hc := S.isClosedEmbedding_powerMap_id B hf
  rw [hg f, range_comp]
  exact ⟨hu.comp hc.isEmbedding, hc.isClosed_range.isLocallyClosed.image hu.isInducing hl⟩

end ZilberPink.Coordinates.ModelObj
