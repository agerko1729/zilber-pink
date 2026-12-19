import ZilberPink.RiemannTowerKernel

/-!
# Pointed towers of finite coverings and completed monodromy
-/

namespace ZilberPink.RiemannCover

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover Energy
open Trace

namespace Model

variable {P : Finset ℂ} {n : ℕ} (M : Model P n) (x : M.Ω)

/-- Both levels are presented over the punctured line. -/
structure Tower where
  d : ℕ
  N : Model P d
  [path : PathConnectedSpace N.Ω]
  u : N.layer (M.π x)
  A : Arrow N M
  atMark : A.layer u = M.mark x
  cover : IsCoveringMap A.map

attribute [instance] Tower.path

namespace Tower

variable {M x} (T : Tower M x) {H : Type} [Group H] (ρ : M.fundamental x →* H)

def Realizes : Prop := ∀ a, T.N.turn _ (M.projection x a) T.u = T.u ↔ ρ a = 1

theorem of_ordinary [TopologicalSpace H] [DiscreteTopology H] (hc : Continuous ρ)
    (h : ∀ a, T.N.permutes _ (M.planeLoops x a) T.u = T.u ↔ ρ (eta _ a) = 1) :
    T.Realizes ρ := by
  intro t
  have hu := ((T.N.continuous_turn _ T.u).comp (completedMap_continuous (M.planeLoops x))).continuousAt.eventually
    ((isOpen_discrete {T.N.turn _ (M.projection x t) T.u}).eventually_mem rfl)
  have hv := hc.continuousAt.eventually ((isOpen_discrete {ρ t}).eventually_mem rfl)
  obtain ⟨_,⟨hd,hr⟩,⟨w,rfl⟩⟩ := mem_closure_iff_nhds.mp (dense_eta _ t) _ (hu.and hv)
  change T.N.turn _ (completedMap _ (eta _ w)) T.u = T.N.turn _ (M.projection x t) T.u at hd
  rw [completedMap_eta,T.N.turn_eta] at hd
  change ρ (eta _ w) = ρ t at hr
  rw [← hd,← hr,h]

theorem fixed_iff (h : T.Realizes ρ) (a : Completed (M.π x)) :
    T.N.turn _ a T.u = T.u ↔ a ∈ ρ.ker.map (M.projection x) := by
  constructor
  · intro ha
    obtain ⟨v,rfl⟩ := (M.mem_range_completed x a).mpr (by
      change M.turn _ a (M.mark x) = M.mark x
      rw [← T.atMark,← T.A.natural,ha])
    exact ⟨v,(h v).mp ha,rfl⟩
  rintro ⟨v,hv,rfl⟩
  exact (h v).mpr hv

end Tower

end Model

end
end ZilberPink.RiemannCover
