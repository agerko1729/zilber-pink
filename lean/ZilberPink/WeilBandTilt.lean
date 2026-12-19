import ZilberPink.WeilBandJordan
import ZilberPink.WeilBandDeligne

/-! # The rescaled Deligne comparison tends to the identity -/

namespace ZilberPink.Coordinates.WeilBand

open Filter Matrix Module WeightEstimate SplitLimit HodgeMinors
open scoped Topology

noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {N B L : Mat r} {D : Chains N}
    (hr : ∀ σ : ℂ ≃+* ℂ, σ.mapMatrix N = N) (h : D.LimitFiltration w a L)

def tilt (g : Scale r) (M : Mat r) : Family r := fun n => (g n).l * M * (g n).v

theorem recover_tilt (g : Scale r) (M : Mat r) : recover g (tilt g M) = fun _ => M := by
  funext n
  simp only [recover,tilt,mul_assoc,← mul_assoc (g n).v (g n).l,(g n).vl,one_mul,mul_one]

theorem tilt_comm (M : Mat r) (hm : Commute M N) (n : ℕ) :
    Commute N (tilt (D.change hr) M n) := by
  let e := D.change hr n
  let Y := (height n:ℂ) • N
  have he : e.v*N*e.l = Y := recover_n D hr n
  have h₁ : N*e.l = e.l*Y := by rw [← he,← mul_assoc,← mul_assoc,e.lv,one_mul]
  have h₂ : e.v*N = Y*e.v := by rw [← he,mul_assoc,e.lv,mul_one]
  change N*(e.l*M*e.v) = e.l*M*e.v*N
  rw [← mul_assoc,← mul_assoc,h₁,mul_assoc e.l Y,(hm.smul_right _).symm.eq,← mul_assoc,mul_assoc _ Y,← h₂]
  simp only [mul_assoc]

theorem band_tilt (M : Mat r) (hm : Commute M N) :
    Band (D.change hr) N (tilt (D.change hr) M) := by
  refine band_commuting ?_ (tilt_comm hr M hm)
  rw [recover_tilt]
  exact limit_const _

theorem tilt_entry (M : Mat r) (s t : D.Index) (n : ℕ) : D.B.coord s ((tilt (D.change hr) M n).mulVec (D.B t)) =
    (radius n:ℂ)^(D.grade s-D.grade t) * D.B.coord s (M.mulVec (D.B t)) := by
  rw [tilt,← mulVec_mulVec,← mulVec_mulVec]
  simp only [Chains.change,Chains.dilation]
  rw [D.graded_basis,mulVec_smul,D.graded_coord,map_smul,smul_eq_mul,_root_.inv_zpow,zpow_sub₀ (radius_ne n)]
  ring

theorem lower_entry {M : Mat r} (hm : ∀ k, D.level k ≤ (D.level (k-1)).comap M.mulVecLin)
    (s t : D.Index) (hs : D.grade t ≤ D.grade s) : D.B.coord s (M.mulVec (D.B t)) = 0 := by
  classical
  have ht : D.B t ∈ D.level (D.grade t) := (D.mem_level ..).mpr fun u hu => by
    have hne : t ≠ u := fun h => hu.ne (congrArg D.grade h)
    simp [Basis.coord_apply,hne]
  have hu : M.mulVec (D.B t) ∈ D.level (D.grade t-1) := hm (D.grade t) ht
  exact (D.mem_level _ _).mp hu s (by omega)

theorem tilt_lower {M : Mat r} (hm : ∀ k, D.level k ≤ (D.level (k-1)).comap M.mulVecLin) :
    Tendsto (tilt (D.change hr) M) atTop (𝓝 0) := by
  classical
  refine D.tendsto_matrix fun t => D.tendsto_coord fun s => ?_
  simp only [tilt_entry,zero_mulVec,map_zero]
  by_cases hs : D.grade s < D.grade t
  · simpa only [zero_mul] using (negative_power (sub_neg.mpr hs)).mul_const (D.B.coord s (M.mulVec (D.B t)))
  have hh := lower_entry hm s t (not_lt.mp hs)
  simp only [hh,mul_zero];exact tendsto_const_nhds

theorem comparison_tendsto : Tendsto (tilt (D.change hr) h.comparison) atTop (𝓝 1) := by
  have ht := (tilt_lower hr h.comparison_lower).add_const 1
  simp only [tilt,mul_sub,sub_mul,mul_one,RationalChange.lv,sub_add_cancel,zero_add] at ht
  exact ht

theorem comparison_maps (hn : IsNilpotent N) (hb : Leading D a L B) (p : ℤ) (n : ℕ) :
    stepSpace a (phase N (vertical n)*L) p ≤
      (stepSpace a B p).comap (tilt (D.change hr) h.comparison n * (D.change hr n).l).mulVecLin := by
  have ht := (h.comparison_commute (hr (starRingAut (R := ℂ)))).smul_right (vertical n) |>.exp_right
  change Commute h.comparison (phase N (vertical n)) at ht
  intro v hv
  change v ∈ step a _ p at hv
  rw [step,columnSpace_mul] at hv
  obtain ⟨u,hu,rfl⟩ := hv
  change (tilt (D.change hr) h.comparison n * (D.change hr n).l).mulVec ((phase N (vertical n)).mulVec u) ∈ stepSpace a B p
  rw [mulVec_mulVec,tilt,mul_assoc _ (D.change hr n).v,(D.change hr n).vl,mul_one,
    mul_assoc,ht.eq,← mul_assoc,D.change_flow hr hn]
  exact h.comparison_step hb p _ hu

end
end ZilberPink.Coordinates.WeilBand
