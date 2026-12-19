import ZilberPink.AuxiliaryJetRecenter
import ZilberPink.AuxiliaryJetEquations
import ZilberPink.TensorDetector

/-!
# Propagating the normalized group equations along a prime

A single chart in the group supplies every Taylor test
on a neighborhood by recentering. Its prime is contained
in the prime of the representative. Thus each numerator
vanishes at the representative, without any uniform
bound on the complexity of the group.
-/

namespace ZilberPink.Coordinates.Jets.Probe

open Filter Precision Locus MvPolynomial Separation Variation.ArithmeticPatch
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {n r : ℕ}
local notation "ν" => n+r*r
variable {s : Finset (Fin (n+r*r))} {p : ℕ → PolyField (n+r*r)} {R : Rows n r}
local notation "β" => Probe s p R

open JetFamily
variable {l : Filter ℕ} {u : ℕ → ℕ} {G : Set (Mat r)} (hG : RationalGroup G)
variable (c b : Probe (n := n) (r := r) s p R) (hi : b.index = c.index) (hle : b.chart.prime ≤ c.chart.prime)
    (hm : ∀ᶠ t in 𝓝 0, twist b.φ t ∈ G)

include hG hi hle hm in
theorem ratio_zero_of_group {f : β → ℂ} (h : Ratio l u Probe.index Probe.center f)
    (hf : ∀ d, (∀ᶠ t in 𝓝 0, twist d.φ t ∈ G) → f d = 0) : f c = 0 := by
  obtain ⟨a,e,_,_,h⟩ := h
  have ha : a c.index ∈ b.chart.prime.asIdeal := by
    change ∀ᶠ t in 𝓝 0, eval (b.chart.c t) (a c.index) = 0
    filter_upwards [b.eventually_recenter hG hm] with t ht
    obtain ⟨d,hd,hc,hm⟩ := ht
    have hh := hf d hm
    rw [(h d).2,div_eq_zero_iff,or_iff_left (h d).1,hd,hi,hc] at hh
    exact hh
  rw [(h c).2,c.chart.center_mem _ (hle ha),zero_div]

include hG hi hle hm in
theorem twist_mem_of_probe (hu : Tendsto u l atTop) (hp : ∀ i, LowHeight l u (fun a => p a i)) :
    ∀ᶠ t in 𝓝 0, twist c.φ t ∈ G := by
  obtain ⟨F,hF⟩ := hG.finite_equations
  have hf (q) (hq : q ∈ F) : ∀ᶠ t in 𝓝 0, equation q (twist c.φ t) = 0 := by
    apply eventually_equation
    intro j k _ v
    apply ratio_zero_of_group hG c b hi hle hm (ratio_equationJet hu hp q k v)
    intro d hd
    exact equationJet_zero (hd.mono fun _ h => ((hF _).mp h).2 _ hq) k v
  have ht : Continuous (fun T : Mat r => T.det) := continuous_id.matrix_det
  have hn : (twist c.φ 0).det ≠ 0 := by rw [c.valid.start,Matrix.det_one]; exact one_ne_zero
  filter_upwards [(ht.continuousAt.comp c.valid.analytic.continuousAt).eventually_ne hn,
    (eventually_all_finset F).mpr hf] with t hd he
  exact (hF _).mpr ⟨hd,he⟩

end
end ZilberPink.Coordinates.Jets.Probe
