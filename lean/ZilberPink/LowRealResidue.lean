import ZilberPink.LowRealTuple
import ZilberPink.AASRepresentative

/-!
# Real representatives of the residue relations of varying low-height equations
-/

namespace ZilberPink.Precision.LowReal

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates MvPolynomial
variable {d n : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ}
    {b : ℕ → Vec d} {x y : ℕ → ℂ}

open Separation
variable {v : ℕ → Vec n}

theorem exists_residue_prime (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    (hv : ∀ i, Moderate L u g (fun a => v a i))
    (hr : ∀ i, Negligible L u g (fun a => ((v a i).im:ℂ))) :
    ∃ (w : ℕ → Vec n) (N : Locus.MaximalSystem L u w), (∀ a, star (w a) = w a) ∧
      (∀ i, Negligible L u g (fun a => v a i - w a i)) ∧ Gap L u g w ∧
      ∀ q : ℕ → JetRing n, LowHeight L u q →
        (Negligible L u g (fun a => eval (v a) (q a)) ↔ ∀ᶠ a in (L : Filter ℕ), q a ∈ (N.prime a).asIdeal) := by
  obtain ⟨w,hw,he,hg⟩ := almost_real_gap hu hv hr
  obtain ⟨N⟩ := Locus.exists_maximalSystem hu.2 w
  refine ⟨w,N,hw,he,hg,fun q hq => ?_⟩
  have hd := (hq.eval hu hv he).2
  rw [N.low_iff hu.2 hq]
  constructor
  · intro h
    apply hg q hq
    simpa only [sub_sub_cancel] using h.sub hu hd
  intro h
  exact hd.congr (h.mono fun a ha => by simp only [ha,sub_zero])

end
end ZilberPink.Precision.LowReal
