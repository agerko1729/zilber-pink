import ZilberPink.RiemannArithmeticLoops
import ZilberPink.RiemannArithmeticIndex

namespace ZilberPink.RiemannCover

open PathCover Function Set Filter
open scoped Topology
noncomputable section

variable {P Q R : Finset ℂ} {n m : ℕ}

namespace Model

open Trace
variable (M : Model P n) (x : M.Ω)

abbrev planeLoops : FundamentalGroup M.Ω x →* Loops (M.π x) := FundamentalGroup.map ⟨M.π,M.S.cover.continuous⟩ x

private theorem mem_range_loops (a : Loops (M.π x)) :
    a ∈ (M.planeLoops x).range ↔ M.permutes _ a ⟨x,rfl⟩ = ⟨x,rfl⟩ := by
  unfold planeLoops
  rw [range_stabilizer]
  rfl

theorem mem_range_completed (a : Completed (M.π x)) :
    a ∈ (completedMap (M.planeLoops x)).range ↔ M.turn _ a ⟨x,rfl⟩ = ⟨x,rfl⟩ := by
  let u : M.layer (M.π x) := ⟨x,rfl⟩
  let f := M.planeLoops x
  have hc := M.continuous_turn (M.π x) u
  have ht := completedMap_continuous f
  constructor
  · rintro ⟨b,rfl⟩
    refine completed_ext (hc.comp ht) (continuous_const (y := u)) ?_ b
    intro g
    change M.turn _ (completedMap f (eta _ g)) u = u
    rw [completedMap_eta,turn_eta]
    exact (M.mem_range_loops x _).mp ⟨g,rfl⟩
  intro ha
  change a ∈ range (completedMap f)
  rw [← (isCompact_range ht).isClosed.closure_eq]
  refine mem_closure_iff_nhds.mpr fun W hW => ?_
  have he := hc.continuousAt.eventually ((isOpen_discrete {u}).eventually_mem ha)
  obtain ⟨_,⟨hw,hg⟩,⟨g,rfl⟩⟩ := mem_closure_iff_nhds.mp (dense_eta _ a) _ (inter_mem hW he)
  change M.turn _ (eta _ g) u = u at hg
  rw [turn_eta] at hg
  obtain ⟨w,rfl⟩ := (M.mem_range_loops x _).mpr hg
  exact ⟨_,hw,eta _ w,completedMap_eta _ _⟩

end Model


end
end ZilberPink.RiemannCover
