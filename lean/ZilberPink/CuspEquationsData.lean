import ZilberPink.JointCuspVariation
import ZilberPink.WallPlotCount
import ZilberPink.CuspEquationsBounds

/-! # Logarithmic charts of the transported filtration on a power cover -/

namespace ZilberPink.Coordinates.Variation

open Filter Matrix HodgeMinors JointCusp Set NormedSpace
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n r d k : ℕ} {M : ProjectiveModel X n}
    (V : Variation M r) {f : Vec k × Vec d → X}

structure PowerCusp (f : Vec k × Vec d → X) where
  center : X
  H : Vec k × Vec d → Mat r
  F : Vec k × Vec d → Mat r
  m : Fin k → ℕ
  N : Fin k → Mat r
  positive : ∀ i, 0 < m i
  logs : Logs N
  pencils : Pencils V.weight V.label (V.Q center) H (fun i => exp (N i))
  unwinds : Unwinds V.label H N F
  transport : ∀ x ∈ region k d, ∃ γ : Path (M.point (f (power m (down x.1),x.2))) (M.point center),
    (V.transportedFrame γ).val = H x

theorem exists_powerCusp (hk : 0 < k)
    (hf : ∀ x, x.1 ∈ PuncturedCube.region k → x.2 ∈ Metric.ball 0 1 → M.AnalyticSource f x) :
    Nonempty (V.PowerCusp f) := by
  obtain ⟨b,H,F,m,N,hm,hn,h,hF,hγ⟩ := V.exists_logarithmic_chart hk hf
  exact ⟨⟨b,H,F,m,N,hm,hn,h,hF,hγ⟩⟩

namespace PowerCusp

variable {V} (P : V.PowerCusp f)

def Bounded : Prop := BoundedOffsets V.label (V.Q P.center) P.H P.N

def Common : Prop := ∃ D : WeightEstimate.Chains (generator P.N (index 1)), CommonWeights P.N D

theorem bounded_of_common (hw : V.weight = 0) (hk : 0 < k) (hc : P.Common) : P.Bounded := by
  obtain ⟨D,hD⟩ := hc
  exact (hw ▸ P.pencils).boundedOffsets_of_common P.logs P.unwinds hD hk

theorem counts (hw : V.weight = 0) (K : ℕ) :
    ∀ᶠ x in 𝓝 (0:Vec k × Vec d), ∀ z, down z = x.1 →
      (boundedVectors V.label (V.Q P.center) (P.H (z,x.2)) K).Finite ∧
      (boundedVectors V.label (V.Q P.center) (P.H (z,x.2)) K).ncard = V.classCount K (f (power P.m x.1,x.2)) := by
  filter_upwards [Metric.ball_mem_nhds (0:Vec k × Vec d) zero_lt_one] with x hx z hz
  obtain ⟨hx,hy⟩ := max_lt_iff.mp (mem_ball_zero_iff.mp hx)
  have ht : (z,x.2) ∈ region k d := by
    refine ⟨fun i => WeightEstimate.upper_of_exp ?_,mem_ball_zero_iff.mpr hy⟩
    change ‖down z i‖ < 1
    rw [hz]
    exact (norm_le_pi_norm _ _).trans_lt hx
  obtain ⟨γ,he⟩ := P.transport _ ht
  have ha := V.classCount_transport γ K
  have hp := (P.pencils.marked _ ht).1
  rw [hw] at hp
  refine ⟨finite_boundedVectors hp.mem_polarizedFrames _,?_⟩
  rw [he] at ha
  simpa only [hz] using ha.symm

end PowerCusp
end ZilberPink.Coordinates.Variation
