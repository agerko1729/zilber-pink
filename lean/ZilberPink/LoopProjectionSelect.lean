import ZilberPink.LoopProjectionGraph

/-!
# Recovering the point of the model encoded by an affine lift
-/

namespace ZilberPink.Coordinates.LoopProjection

open Function Set Filter
open scoped Topology
noncomputable section

open ProjectiveModel MvPolynomial
variable {X : Type} [TopologicalSpace X]
    {n d k : ℕ} {M : ProjectiveModel X n} (G : M.CoverProjection d)

variable {S : Set (Vec k)} {f : Fin d → Fin k} (hs : ∀ t ∈ S, t ∘ f ∈ base G)

include hs in
theorem exists_pick (u : graph G S f) : ∃ x : source G,
    (G.proj x).val = left u.1 ∘ f ∧ M.chart G.j (M.value x.val) = right u.1 := by
  obtain ⟨t,ht,he⟩ := (G.graph ⟨_,hs (left u.1) u.2.1⟩ (right u.1)).mpr u.2.2
  exact ⟨t,congrArg Subtype.val ht,he⟩

def pick (u : graph G S f) : source G := (exists_pick G hs u).choose

theorem pick_eq (u : graph G S f) :
    (G.proj (pick G hs u)).val = left u.1 ∘ f ∧ M.chart G.j (M.value (pick G hs u).val) = right u.1 :=
  (exists_pick G hs u).choose_spec

theorem all_picks {u : source G} (hu : (G.proj u).val ∈ (fun t => t ∘ f) '' S) :
    ∃ z, pick G hs z = u := by
  obtain ⟨t,ht,he⟩ := hu
  let v := M.chart G.j (M.value u.val)
  let z := Fin.append t v
  have hl : left z = t := funext fun i => Fin.append_left ..
  have hr : right z = v := funext fun i => Fin.append_right ..
  have hz : z ∈ graph G S f := by
    simp only [graph,mem_setOf_eq,hl,hr,he]
    exact ⟨ht,(G.graph _ _).mp ⟨u,rfl,rfl⟩⟩
  let b := pick G hs ⟨z,hz⟩
  have hc : M.chart G.j (M.value b.val) = M.chart G.j (M.value u.val) := (pick_eq G hs ⟨z,hz⟩).2.trans hr
  have hh := eq_of_chart_eq (G.coord_ne _ b.2) (G.coord_ne _ u.2) hc
  exact ⟨⟨z,hz⟩,Subtype.ext (congrArg M.point hh)⟩

end
end ZilberPink.Coordinates.LoopProjection
