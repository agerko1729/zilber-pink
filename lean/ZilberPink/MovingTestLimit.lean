import ZilberPink.MovingTestStability
import ZilberPink.MovingTestClasses
import ZilberPink.MovingTestPencil
import ZilberPink.ACVLeading

/-!
# Common logarithms and integral witnesses

The weight rank conditions on the transverse limiting
filtrations follow from the individual horizontal pencils.
-/

namespace ZilberPink.Coordinates.WeightEstimate

open Matrix NormedSpace SplitLimit WeightDescent HodgeMinors Filter Set
open scoped Topology Matrix.Norms.Elementwise

variable {r : ℕ} {w p : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {N L : Mat r} (D : Chains N) {α : Type} {l : Filter α} {t z : α → ℂ}
    {F T : α → Mat r}

theorem Shift.limitFiltration {H A : ℂ → Mat r} (h : Shift w a Q H (exp N))
    (hn : IsNilpotent N) (hr : ∀ σ : ℂ ≃+* ℂ, σ.mapMatrix N = N)
    (hf : AnalyticAt ℂ A 0) (hd : (A 0).det ≠ 0)
    (he : ∀ᶠ t in 𝓝[≠] (0:ℂ), ∀ z, Complex.exp (turn*z) = t →
      ∀ j, step a (phase N z * A t) j = step a (H z) j) : D.LimitFiltration w a (A 0) := by
  let P : LogPencil w a Q := ⟨N,hn,A,hf,hd,H,h,he⟩
  obtain ⟨B,hB,hF⟩ := D.exists_limitFlag hr h hn hf hd
    ((axis_zero.eventually he).mono fun n hh => hh (vertical n) rfl)
  have hh := hr (starRingAut (R := ℂ))
  refine ⟨hd,P.lowers, D.gradedForm hr Q,B,?_,hF.leading⟩
  exact ⟨hB,⟨hh,D.skew_N hr h hn⟩,⟨D.graded_fixed hh (fun k => map_intCast _ k),D.skew_Y hr⟩,
    D.Y_comm,fun j => hF.lowers j (P.lowers j),hF.preserves⟩

theorem Chains.LimitFiltration.finite_classes (h : D.LimitFiltration w a L)
    (hN : ∀ σ : ℂ ≃+* ℂ, σ.mapMatrix N = N) (hw : w = 2*p) (K M : ℝ)
    (hF : Tendsto F l (𝓝 L)) (hT : Tendsto T l (𝓝 L))
    (hlim : ∀ᶠ x in l, D.LimitFiltration w a (T x))
    (hgap : ∀ᶠ x in l, ‖F x - T x‖ ≤ M * ‖t x‖)
    (hg : LogPolynomial.Growth l t z) (hy : Tendsto (fun x => (z x).im) l atTop) :
    ∃ S : Finset (Vec r), ∀ᶠ x in l, ∀ v, Integral v → v ∈ step a (phase N (z x) * F x) p →
      D.normSq (z x).im v ≤ K → v ∈ S ∧ N.mulVec v = 0 ∧ v ∈ step a L p := by
  obtain ⟨Q,B,hB,hl⟩ := h.split
  refine D.finite_moving_classes hB hl hN h.det h.lower hw K M hF hT ?_ hgap hg hy
  intro k hk
  filter_upwards [hT.eventually (h.rank_eq D hk.le p),hlim] with x hx hlim
  exact (hx hlim).le

end ZilberPink.Coordinates.WeightEstimate
