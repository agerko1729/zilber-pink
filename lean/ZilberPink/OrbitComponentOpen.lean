import ZilberPink.ReachableRegion
import ZilberPink.AuxiliaryJetShift
import ZilberPink.AffineConnected
import ZilberPink.RegularGerm

/-!
# The connected regular open of a completed polynomial system
-/

namespace ZilberPink.Precision.Locus.Chart

open Filter Coordinates Set ComplexGerms MvPolynomial Separation
open scoped Topology
noncomputable section

variable {n : ℕ} {p : PolyField n} {s : Finset (Fin n)} {x : Vec n}
    (A : Chart s p x) (f : JetRing n)

def regularOpen : Set (Vec n) := {v ∈ PrimeChart.locus A.prime | eval v ((jac p).det * f) ≠ 0}

theorem preconnected_regularOpen : IsPreconnected (A.regularOpen f) :=
  PrimeChart.isPreconnected_locus_ne A.prime _

theorem regularAt_open (hx : ∀ i ∈ s, eval x (p i) = 0) {v : Vec n} (hv : v ∈ A.regularOpen f) :
    RegularAt (A.regularOpen f) v (dimension s) := by
  have hd : (atPoint p v).det ≠ 0 := by
    have h := hv.2
    rw [map_mul,mul_ne_zero_iff,RingHom.map_det] at h
    exact h.1
  obtain ⟨B⟩ := exists_chart s hd
  have he := A.prime_eq_at_regular B hx hv.1
  have hh (i) (hi : i ∈ s) : eval v (p i) = 0 := hv.1 _ (A.row_mem hx hi)
  refine ⟨B.c,B.q,B.analytic,B.back,B.center,?_,?_⟩
  · have ht : Tendsto B.c (𝓝 0) (𝓝 v) := by simpa only [B.center] using B.analytic.continuousAt.tendsto
    filter_upwards [B.eventually_locus hh,B.eventually_back,
      ht.eventually ((continuous_eval _).continuousAt.eventually_ne hv.2)] with t hl ht hn
    exact ⟨⟨he ▸ hl,hn⟩,ht⟩
  filter_upwards [B.recovers] with y hy h
  exact hy (fun i hi => sub_eq_zero.mpr ((h.1 _ (A.row_mem hx hi)).trans (hh i hi).symm))

end
end ZilberPink.Precision.Locus.Chart
