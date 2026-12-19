import ZilberPink.RiemannTower

/-!
# Monodromy labels on the fiber above the curve mark
-/

namespace ZilberPink.RiemannCover

open Function Set Filter
open scoped Topology
noncomputable section

open PathCover Energy
open Trace

namespace Model

variable {P : Finset ℂ} {n : ℕ} (M : Model P n) (x : M.Ω)

namespace Tower

variable {M x} (T : Tower M x)

def above : Set (T.N.layer (M.π x)) := T.A.layer ⁻¹' {M.mark x}
def start : T.above := ⟨T.u,T.atMark⟩

def reach (a : M.fundamental x) : T.above :=
  ⟨T.N.turn _ (M.projection x a) T.u,by
    change T.A.layer _ = M.mark x
    rw [T.A.natural,T.atMark]
    exact (M.mem_range_completed x _).mp ⟨a,rfl⟩⟩

theorem reach_one : T.reach 1 = T.start := by
  apply Subtype.ext
  change T.N.turn _ (M.projection x 1) T.u = T.u
  rw [map_one,map_one]
  rfl

theorem reach_surjective : Surjective T.reach := by
  intro v
  obtain ⟨w,hw⟩ := T.N.permutes_reaches _ (u := T.u) (v := v.val) (PathConnectedSpace.joined _ _)
  let b := eta _ w
  have hv : T.N.turn _ b T.u = v.val := by rw [show b = eta _ w from rfl,T.N.turn_eta,hw]
  have ha := T.A.natural b T.u
  rw [hv,T.atMark,show T.A.layer v.val = M.mark x from v.property] at ha
  obtain ⟨a,he⟩ := (M.mem_range_completed x b).mpr ha.symm
  refine ⟨a,Subtype.ext ?_⟩
  change T.N.turn _ (completedMap _ a) T.u = v.val
  rwa [he]

variable {H : Type} [Group H] {ρ : M.fundamental x →* H} (h : T.Realizes ρ)

include h in
theorem reach_eq (a b : M.fundamental x) : T.reach a = T.reach b ↔ ρ a = ρ b := by
  have he : ρ (a⁻¹ * b) = 1 ↔ ρ a = ρ b := by rw [map_mul,map_inv,inv_mul_eq_one]
  rw [Subtype.ext_iff,← he,← h (a⁻¹*b)]
  let f := (T.N.turn (M.π x)).comp (M.projection x)
  change f a T.u = f b T.u ↔ f (a⁻¹ * b) T.u = T.u
  rw [map_mul,map_inv]
  exact eq_comm.trans (f a).symm_apply_eq.symm

end Tower

end Model

end
end ZilberPink.RiemannCover
