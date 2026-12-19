import ZilberPink.AAESamples

/-!
# Normalizing velocities of a fixed analytic graph

The sample sequence is assumed to converge inside the graph patch.
The base and graph coordinates and the ambient graph differential
are then moderate automatically. No lower bound on a minor of the
original velocities is needed.
-/

namespace ZilberPink.Precision.Locus.MaximalSystem

open Filter Coordinates
open scoped Topology
noncomputable section

variable {n m k b : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ}
    {z : ℕ → Vec m} (N : MaximalSystem L u z)
    {P : Matrix (Fin n) (Fin m) ℂ} {A : ℕ → Matrix (Fin b) (Fin m) ℂ}
    {v : ℕ → Matrix (Fin m) (Fin k) ℂ}

private theorem moderate_limit (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    {f : ℕ → ℂ} {x : ℂ} (h : Tendsto f (L : Filter ℕ) (𝓝 x)) : Moderate L u g f := by
  apply (moderate_const hu (↑(‖x‖+1) : ℂ)).of_norm_le
  filter_upwards [h.norm.eventually (gt_mem_nhds (lt_add_one ‖x‖))] with a ha
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (by positivity)]
  exact ha.le

theorem exists_analytic_samples {p : Vec n} {x : ℕ → Vec n} {F : Vec n → Vec m}
    (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop) (ht : Tendsto x (L : Filter ℕ) (𝓝 p))
    (hF : AnalyticAt ℂ F p) (hp : ∀ᶠ y in 𝓝 p, P.mulVec (F y) = y)
    (hc : ∀ i, Negligible L u g (fun a => F (x a) i - z a i)) (hz : Gap L u g z)
    (hi : ∀ᶠ a in (L : Filter ℕ), LinearIndependent ℂ (v a).col)
    (hv : ∀ᶠ a in (L : Filter ℕ), ∀ j, (v a).col j ∈ (fderiv ℂ F (x a)).toLinearMap.range)
    (hA : ∀ᶠ a in (L : Filter ℕ), A a * v a = 0)
    (hr : N.SmallOnProjectedBall g (F ∘ x) (fun _ => P) v) :
    ∃ (W : ℕ → Matrix (Fin m) (Fin k) ℂ) (Q : Matrix (Fin k) (Fin n) ℂ),
      Samples L u g (F ∘ x) W ∧ ∀ᶠ a in (L : Filter ℕ), A a * W a = 0 ∧ Q * (P * W a) = 1 ∧
        (W a).mulVecLin.range = (v a).mulVecLin.range := by
  let H := fun a => LinearMap.toMatrix' (fderiv ℂ F (x a)).toLinearMap
  let π := P.mulVecLin.toContinuousLinearMap
  have hx (i) := moderate_limit hu (tendsto_pi_nhds.mp (hF.continuousAt.tendsto.comp ht) i)
  have hm (i j) : Moderate L u g (fun a => H a i j) := by
    have h : ContinuousAt (fun t => fderiv ℂ F t (Pi.single j 1)) p :=
      hF.fderiv.continuousAt.clm_apply continuousAt_const
    exact moderate_limit hu (tendsto_pi_nhds.mp (h.tendsto.comp ht) i)
  have he : ∀ᶠ a in (L : Filter ℕ), v a = H a * (P * v a) := by
    filter_upwards [hv,ht.eventually hp.eventually_nhds,ht.eventually hF.eventually_analyticAt] with a hv hp ha
    have ht : π ∘ F =ᶠ[𝓝 (x a)] id := hp
    have hd := ht.fderiv_eq (𝕜 := ℂ)
    rw [fderiv_comp _ π.differentiableAt ha.differentiableAt,π.fderiv,fderiv_id] at hd
    ext i j
    obtain ⟨u,hu⟩ := hv j
    change fderiv ℂ F (x a) u = (v a).col j at hu
    have hs : P.mulVec ((v a).col j) = u := by
      rw [← hu]
      exact DFunLike.congr_fun hd u
    change (v a).col j i = (H a).mulVec (P.mulVec ((v a).col j)) i
    rw [hs,show H a = LinearMap.toMatrix' _ from rfl,LinearMap.toMatrix'_mulVec]
    exact (congrFun hu i).symm
  have hi' : ∀ᶠ a in (L : Filter ℕ), LinearIndependent ℂ (P * v a).col := by
    filter_upwards [hi,he] with a hi he
    apply LinearIndependent.of_comp (H a).mulVecLin
    change LinearIndependent ℂ (H a * (P * v a)).col
    rwa [← he]
  exact N.exists_normalized_samples hu hx hc hz hi' hm he hA hr

end
end ZilberPink.Precision.Locus.MaximalSystem
