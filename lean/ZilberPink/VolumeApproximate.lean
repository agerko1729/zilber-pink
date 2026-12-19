import ZilberPink.VolumeGridEnds
import ZilberPink.VolumeMetric
import ZilberPink.MidpointComplete

/-!
# The simultaneous two-test estimate for the distance from shifted volumes
-/

namespace ZilberPink.Transport

open Function Set Filter
open scoped Topology
noncomputable section

namespace Volume

variable {X : Type*} [Lattice X] (V : Volume X)

open Trace.Rectangle

theorem doubleTest {Y : Type*} [PseudoMetricSpace Y] {f : X → Y}
    (hf : ∀ a b, dist (f a) (f b)^2 = V.E a b) (a b z w : X) : DoubleTest (f a) (f b) (f z) (f w) := by
  obtain ⟨u,hu⟩ := V.cover a b
  obtain ⟨v,hv⟩ := V.cover b a
  let R := |u|+|v|
  have hR : 0 ≤ R := add_nonneg (abs_nonneg _) (abs_nonneg _)
  have h₁ : a ≤ V.sh (2*R) b := hu.trans (V.order b (by
    unfold R; linarith only [le_abs_self u,abs_nonneg u,abs_nonneg v]))
  have h₂ : b ≤ V.sh (2*R) a := hv.trans (V.order a (by
    unfold R; linarith only [le_abs_self v,abs_nonneg u,abs_nonneg v]))
  intro ε hε
  let h (n : ℕ) := 2*R/n
  have ht : Tendsto h atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have he (c : X) : ∀ᶠ n in atTop, 2*(2*h n*(V.v c-V.v a+R)+(h n)^2) < ε := by
    have hs : Tendsto (fun n => 2*(2*h n*(V.v c-V.v a+R)+(h n)^2)) atTop (𝓝 0) := by
      simpa using ((((ht.const_mul 2).mul_const (V.v c-V.v a+R)).add (ht.pow 2)).const_mul 2)
    exact hs.eventually (gt_mem_nhds hε)
  obtain ⟨n,hn,hz,hw⟩ := ((eventually_gt_atTop 0).and ((he z).and (he w))).exists
  have hn' : (n:ℝ)*h n = 2*R := mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn.ne')
  let m := V.grid a b (-R-h n) (h n)
  have bound (c : X) (hc : 2*(2*h n*(V.v c-V.v a+R)+(h n)^2) < ε) :
      2*(dist (f (m n)) (f c)^2 + dist (f (m (n+1))) (f c)^2) ≤ penalty (f a) (f b) (f c)+ε := by
    simp only [penalty,hf,m]
    linarith only [hc,V.grid_estimate a b c h₁ h₂ (by unfold h; positivity) n hn']
  exact ⟨f (m n),f (m (n+1)),bound z hz,bound w hw⟩

end Volume

end
end ZilberPink.Transport
