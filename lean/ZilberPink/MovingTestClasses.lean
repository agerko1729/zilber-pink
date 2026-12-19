import ZilberPink.MovingTestKernels
import ZilberPink.MovingTestProjection
import ZilberPink.MovingTestSector
import ZilberPink.ADAInverse
import ZilberPink.ADAEstimates

/-!
# Middle classes near a family of limiting filtrations

The lattice estimates use Jordan chain coordinates for the
common logarithm. The transverse parameters may tend to
their limit at any rate.
-/

namespace ZilberPink.Coordinates.WeightEstimate

open Matrix SplitLimit WeightDescent HodgeMinors Filter Set
open scoped Topology Matrix.Norms.Elementwise

noncomputable section

variable {r : ℕ} {w p : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {N B L : Mat r} (D : Chains N) {α : Type} {l : Filter α} {t z : α → ℂ}
    {F T : α → Mat r}

theorem Chains.finite_moving_classes (hs : Relations w a Q B N D.Y)
    (hl : Leading D a L B) (hN : ∀ σ : ℂ ≃+* ℂ, σ.mapMatrix N = N)
    (hd : L.det ≠ 0) (hlow : ∀ j, MapsTo N.mulVec (step a L j) (step a L (j-1)))
    (hw : w = 2*p) (K M : ℝ)
    (hF : Tendsto F l (𝓝 L)) (hT : Tendsto T l (𝓝 L))
    (hrank : ∀ k : ℤ, k < 0 → ∀ᶠ x in l, Filtered.rank (D.level k) (stepSpace a (T x) p) ≤
      Filtered.rank (D.level k) (stepSpace a L p))
    (hgap : ∀ᶠ x in l, ‖F x - T x‖ ≤ M * ‖t x‖)
    (hg : LogPolynomial.Growth l t z) (hy : Tendsto (fun x => (z x).im) l atTop) :
    ∃ S : Finset (Vec r), ∀ᶠ x in l, ∀ v, Integral v → v ∈ step a (phase N (z x) * F x) p →
      D.normSq (z x).im v ≤ K → v ∈ S ∧ N.mulVec v = 0 ∧ v ∈ step a L p := by
  obtain ⟨A,c,hW,heN,hJ,hker,hP,hP'⟩ := hs.exists_model_with_kernels D hl hN hlow hw
  obtain ⟨b,C,m,_,hc⟩ := D.estimates hN K c
  let G := projectStep a p
  have ha : AnalyticAt ℂ G L := analytic_projectStep a p hd
  have hd' : ∀ᶠ M in 𝓝 L, M.det ≠ 0 := continuous_id.matrix_det.continuousAt.eventually_ne hd
  have ht : ∀ j ≤ A.d, ∀ v, A.P j (G L v) = 0 := fun j _ v => hP j _ (FixedPart.projection_mem a L p v)
  have hh (j : ℕ) : ∀ᶠ x in l, A.reversed.projectedRank (G (T x)) j ≤ A.reversed.projectedRank (G L) j := by
    filter_upwards [hT.eventually hd',hrank (-(j:ℤ)-1) (by omega)] with x hx hr
    apply Int.ofNat_le.mp
    change (Module.finrank ℂ ((A.J j).comp (G (T x)).toLinearMap).range : ℤ) ≤
      (Module.finrank ℂ ((A.J j).comp (G L).toLinearMap).range : ℤ)
    unfold G
    rwa [rank_projectStep _ _ hx,rank_projectStep _ _ hd,hker]
  have hr : ∀ᶠ x in l, ∀ j ≤ A.d, A.reversed.projectedRank (G (T x)) j ≤ A.reversed.projectedRank (G L) j := by
    filter_upwards [(eventually_all_finset (Finset.range (A.d+1))).mpr (fun j _ => hh j)] with x hx j hj
    exact hx j (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))
  obtain ⟨R,U,hU,hR⟩ := ha.hasStrictFDerivAt.exists_lipschitzOnWith
  have hdiff : ∀ᶠ x in l, ‖G (F x) - G (T x)‖ ≤ (R*M) * ‖t x‖ := by
    filter_upwards [hF.eventually hU,hT.eventually hU,hgap] with x hx hx' hh
    rw [mul_assoc]
    exact (hR.norm_sub_le hx hx').trans (mul_le_mul_of_nonneg_left hh R.coe_nonneg)
  obtain ⟨S,hS⟩ := A.reversed.finite_moving_sector A.d m C _ (ha.continuousAt.tendsto.comp hT) ht hr hdiff hg hy
  refine ⟨S,?_⟩
  filter_upwards [hy.eventually (eventually_gt_atTop b),hS,hF.eventually hd'] with x hy hS hd u hu hs hq
  obtain ⟨hw,hb,hb'⟩ := hc (z x) hy u hu hq
  rw [← hW] at hw
  have hj : ‖A.J 0 u‖ ≤ C := by rw [hJ];exact hb
  have htest := (test_zero a p hd _).mp (untwist_test a p hd hs)
  rw [← A.inverse_flow heN u hw] at htest
  obtain ⟨hm,hn,hp⟩ := hS u hw hu hj hb' (SplitAnalytic.projector_fixes a (F x) hd p htest)
  change -(A.N u) = 0 at hn
  rw [heN,neg_eq_zero] at hn
  exact ⟨hm,hn,hP' _ hp⟩

end
end ZilberPink.Coordinates.WeightEstimate
