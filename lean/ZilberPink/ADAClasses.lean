import ZilberPink.ADATest
import ZilberPink.ADAInverse
import ZilberPink.ADAEstimates
import ZilberPink.ACVLeading
import ZilberPink.ACZModel

/-!
# Integral middle Hodge classes near a puncture

The finite list is uniform on every strip of bounded real part.
Every such class near the puncture is killed by the logarithm and
belongs to the middle step of the limiting filtration.
-/

namespace ZilberPink.Coordinates

open Matrix NormedSpace WeightEstimate WeightDescent HodgeMinors Filter Set
open scoped Topology Matrix.Norms.Elementwise

noncomputable section

namespace WeightEstimate

variable {r : ℕ} {w p : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {H F : ℂ → Mat r} {N : Mat r}

theorem Shift.finite_classes (h : Shift w a Q H (exp N)) (hn : IsNilpotent N)
    (hr : ∀ σ : ℂ ≃+* ℂ, σ.mapMatrix N = N) (hw : w = 2*p) (hf : AnalyticAt ℂ F 0) (hd : (F 0).det ≠ 0)
    (he : ∀ᶠ t in 𝓝[≠] (0:ℂ), ∀ z, Complex.exp (turn*z) = t →
      ∀ j, step a (phase N z * F t) j = step a (H z) j)
    (hl : ∀ j, MapsTo N.mulVec (step a (F 0) j) (step a (F 0) (j-1))) (K R : ℝ)
    {α : Type} {l : Filter α} {t z : α → ℂ} (ht : Tendsto t l (𝓝[≠] 0))
    (hz : ∀ᶠ x in l, Complex.exp (turn*z x) = t x) (hb : ∀ᶠ x in l, |(z x).re| ≤ R) :
    ∃ S : Finset (Vec r), ∀ᶠ x in l, ∀ v, Integral v → v ∈ step a (phase N (z x) * F (t x)) p →
      (pairing Q v v).re ≤ K → v ∈ S ∧ N.mulVec v = 0 ∧ v ∈ step a (F 0) p := by
  obtain ⟨D⟩ := exists_chains hr hn
  obtain ⟨B,hB,hF⟩ := D.exists_limitFlag hr h hn hf hd
    ((axis_zero.eventually he).mono fun n hh => hh (vertical n) rfl)
  have hh := hr (starRingAut (R := ℂ))
  have hs : SplitLimit.Relations w a (D.gradedForm hr Q) B N D.Y :=
    ⟨hB,⟨hh,D.skew_N hr h hn⟩,⟨D.graded_fixed hh (fun k => map_intCast _ k),D.skew_Y hr⟩,
      D.Y_comm,fun j => hF.lowers j (hl j),hF.preserves⟩
  obtain ⟨A,c,hW,hN,hJ,hP,hP'⟩ := hs.exists_model D hF.leading hr hl hw
  obtain ⟨b,C,m,hc⟩ := h.class_estimates hn hr hw D K R c
  have ht' := ht.mono_right nhdsWithin_le_nhds
  obtain ⟨hg,hy⟩ := LogPolynomial.Growth.of_upper_halfplane (show 0 < 2 * Real.pi by positivity) ht'
    (by simpa only [Complex.ofReal_mul,Complex.ofReal_ofNat,turn] using hz) hb
  have hk : ∀ j ≤ A.d, (test a p (F 0)).toLinearMap.ker ≤ (A.P j).ker :=
    fun j _ u hu => hP j u ((test_zero a p hd u).mp hu)
  obtain ⟨S,hS⟩ := A.reversed.finite_in_sector A.d m C (analytic_test a p hf hd).differentiableAt hk hg hy
  refine ⟨S,?_⟩
  have hd' : ∀ᶠ t in 𝓝 0, (F t).det ≠ 0 := hf.continuousAt.eventually
    (continuous_id.matrix_det.continuousAt.eventually_ne hd)
  filter_upwards [ht.eventually he,hz,hb,hy.eventually (eventually_gt_atTop b),hS,ht'.eventually hd'] with x he hz hb hy hS hd u hu hs hq
  obtain ⟨hw,hb,hb'⟩ := hc (z x) hy hb u hu ((he _ hz p) ▸ hs) hq
  rw [← hW] at hw
  have hj : ‖A.J 0 u‖ ≤ C := by rw [hJ]; exact hb
  have htest := untwist_test a p hd hs
  rw [← A.inverse_flow hN u hw] at htest
  obtain ⟨hm,hn,hp⟩ := hS u hw hu hj hb' htest
  change -(A.N u) = 0 at hn
  rw [hN,neg_eq_zero] at hn
  exact ⟨hm,hn,hP' _ hp⟩

end WeightEstimate

namespace Variation.LogDisk

variable {X : Type} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n} {V : Variation M d}
    {s : ℂ} {r : ℝ} {f : ℂ → X} {x : X} {T : RationalChange d}
    {F : V.LogDisk s r f x T} {H : ℂ → Mat d} {p : ℤ}

theorem Lift.finite_classes (h : F.Lift H) (hw : V.weight = 2*p) (K : ℝ) :
    ∃ S : Finset (Vec d), ∀ᶠ t in 𝓝[≠] (0:ℂ), ∀ v, Integral v →
      v ∈ step V.label (F.frame t (logCoord t)) p → (pairing (V.Q x) v v).re ≤ K →
      v ∈ S ∧ F.N.mulVec v = 0 ∧ v ∈ step V.label (F.A 0) p := by
  exact h.shift.finite_classes F.nilp F.rational hw F.analytic F.det h.branches h.lowers K 1
    (l := 𝓝[≠] (0:ℂ)) (t := id) (z := logCoord) tendsto_id
    (eventually_mem_nhdsWithin.mono fun _ ht => exp_turn_logCoord ht) (Eventually.of_forall logCoord_re)

end Variation.LogDisk
end
end ZilberPink.Coordinates
