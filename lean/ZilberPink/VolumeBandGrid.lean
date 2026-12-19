import ZilberPink.VolumeSandwich
import ZilberPink.VolumeApproximate
import ZilberPink.MidpointChoice

/-!
# Arbitrarily small midpoint defects inside a band of half the width
-/

namespace ZilberPink.Transport

open Function Set Filter
open scoped Topology
noncomputable section

namespace Volume

variable {X : Type*} [Lattice X] (V : Volume X)

open Trace.Rectangle
variable {Y : Type*} [PseudoMetricSpace Y] {f : X → Y}
  (hf : ∀ x y, dist (f x) (f y)^2 = V.E x y)

include hf in
theorem band_approx (a b : X) {R : ℝ} (hR : 0 ≤ R) (hB : b ∈ V.band a (2*R))
    {ε : ℝ} (hε : 0 < ε) : ∃ c ∈ V.band a R, penalty (f a) (f b) (f c) < ε := by
  let h (n : ℕ) := R/n
  have ht : Tendsto h atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have he : Tendsto (fun n => 4*(h n*(V.v b-V.v a+2*R)+(h n)^2)) atTop (𝓝 0) := by
    simpa using (((ht.mul_const (V.v b-V.v a+2*R)).add (ht.pow 2)).const_mul 4)
  obtain ⟨n,hn,hv⟩ := ((eventually_gt_atTop 0).and (he.eventually (gt_mem_nhds hε))).exists
  have hh : 0 ≤ h n := by unfold h; positivity
  have hn' : ((2*n:ℕ):ℝ)*h n = 2*R := by
    rw [Nat.cast_mul,Nat.cast_ofNat,mul_assoc,show (n:ℝ)*h n = R from mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')]
  obtain ⟨ha,hb⟩ := (V.mem_band a b).mp hB
  let m := V.grid a b (-R-h n) (h n)
  refine ⟨m (2*n+1),V.grid_band a b hB hh n hn',?_⟩
  have h₁ := V.grid_estimate a b a ha hb hh (2*n) hn'
  have h₂ := V.grid_estimate a b b ha hb hh (2*n) hn'
  have hp := penalty_nonneg (f a) (f b) (f (m (2*n)))
  rw [V.E_self,V.E_symm b a] at h₁
  rw [V.E_self] at h₂
  simp only [penalty,hf,m] at hp ⊢
  rw [V.E_symm a,V.E_symm b] at hp ⊢
  linarith only [h₁,h₂,hp,hv]

end Volume

end
end ZilberPink.Transport
