import ZilberPink.ACQPlane
import ZilberPink.ACQBounds

/-!
# Graded norm estimates for the actual marking around a puncture
-/

namespace ZilberPink.Coordinates.Variation

open Filter Matrix NormedSpace HodgeMinors WeightEstimate Energy.Hermitian Energy.Hermitian.EndCover
open scoped Topology Matrix.Norms.Elementwise

noncomputable section

variable {X : Type} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n} (V : Variation M d)
    {p : ℂ} {r R : ℝ} {f : ℂ → X} {x : X} {T : RationalChange d}

namespace LogDisk

variable {V} (D : V.LogDisk p r f x T)

structure Lift (H : ℂ → Mat d) : Prop where
  shift : Shift V.weight V.label (V.Q x) H (exp D.N)
  branches : ∀ᶠ t in 𝓝[≠] (0:ℂ), ∀ z, Complex.exp (turn*z) = t →
    ∀ i, step V.label (D.frame t z) i = step V.label (H z) i
  marked : ∀ᶠ t in 𝓝[≠] (0:ℂ), let y := f (powerDisk p r D.m t)
    ∃ γ : Path (M.point y) (M.point x), (V.transportChange γ).l * V.H y y = H (logCoord t)

variable {D} {H : ℂ → Mat d}

theorem Lift.norm_comparison (h : D.Lift H) (B : Chains D.N) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ t in 𝓝[≠] (0:ℂ), let y := f (powerDisk p r D.m t)
      ∃ γ : Path (M.point y) (M.point x),
        let A := (V.transportChange γ).l * V.H y y
        (∀ i, step V.label (D.frame t (logCoord t)) i = step V.label A i) ∧
        ∀ u, B.normSq (logCoord t).im u ≤ C * DiskMetric.sq V.weight V.label (V.Q x) A u ∧
          DiskMetric.sq V.weight V.label (V.Q x) A u ≤ C * B.normSq (logCoord t).im u := by
  obtain ⟨b,C,hC,hb⟩ := h.shift.norm_comparison D.nilp (D.rational (starRingAut (R := ℂ))) B 1
  refine ⟨C,hC,?_⟩
  filter_upwards [h.marked,h.branches,logCoord_im.eventually (eventually_gt_atTop b),self_mem_nhdsWithin]
    with t ht hm hz hn
  obtain ⟨γ,hγ⟩ := ht
  refine ⟨γ,?_⟩
  rw [hγ]
  exact ⟨hm _ (exp_turn_logCoord hn),hb _ hz (logCoord_re t)⟩

end LogDisk

theorem holomorphicDisk_gradedLift (hf : ∀ t ∈ finiteEnd p R, M.HolomorphicCurveAt f t)
    (hr : 0 < r) (hr' : r < R) (γ : Path (M.point (f (around p r 0))) (M.point x)) :
    ∃ D : V.LogDisk p r f x (V.transportChange
      ((γ.symm.trans (ProjectiveModel.holomorphicTurn hf hr hr')).trans γ)),
        Nonempty (Chains D.N) ∧ ∃ H, D.Lift H := by
  obtain ⟨m,N,k,A,hm,hN,hrat,hA,h⟩ := V.exists_halfplane_twist hf hr hr' γ
  let H := V.flatFrame (f ∘ param p r k) A
  obtain ⟨F,hF,h₀,hf'⟩ := h.extension
  obtain ⟨C,b,hC,hb⟩ := h.diagonal
  have ht : ∀ᶠ t in 𝓝[≠] (0:ℂ), let y := f (powerDisk p r m t)
      ∃ δ : Path (M.point y) (M.point x), (V.transportChange δ).l * V.H y y = diskFrame H k m t := by
    filter_upwards [eventually_disk] with t ht'
    let z := logParameter k m (Complex.log t)
    let y := f (powerDisk p r m t)
    have hz : z ∈ upper := logParameter_mem h.pos m (by rw [Complex.exp_log ht'.1]; exact ht'.2.le)
    have he : (f ∘ param p r k) z = y := by
      simp only [Function.comp_apply,z,param_logParameter p r h.pos.ne',Complex.exp_log ht'.1,y]
    have hs := (hA z hz).1
    rw [he] at hs
    obtain ⟨δ,hδ⟩ := hs
    refine ⟨δ,?_⟩
    change _ = (A z).l * V.H ((f ∘ param p r k) z) ((f ∘ param p r k) z)
    rw [hδ,he]
  have he (z : ℂ) : phase (-N) z = phase N (-z) := by simp [phase]
  let D : V.LogDisk p r f x (V.transportChange
      ((γ.symm.trans (ProjectiveModel.holomorphicTurn hf hr hr')).trans γ)) :=
    ⟨m,hm,-N,h.nilp.neg,fun σ => by rw [map_neg,hrat],by simpa only [neg_neg] using hN,
      F,hF,h₀,C,b,hC,by
        filter_upwards [hf',hb,ht] with t hft hb ht
        obtain ⟨δ,hδ⟩ := ht
        refine ⟨hft.1,δ,⟨V.transportChange_integral δ,V.transportChange_isometry δ,fun i => ?_⟩,?_⟩
        · rw [he,hft.2 i,← hδ]
          exact (columnSpace_mul ..).symm
        rw [hδ]
        exact hb⟩
  refine ⟨D,exists_chains D.rational D.nilp,normalized H k m,h.normalized_shift (hrat (starRingAut (R := ℂ))),?_,?_⟩
  · filter_upwards [hf',eventually_disk] with t hft ht z hz i
    change step _ (phase (-N) z * F t) i = _
    have hs : ∀ (T B : Mat d), step V.label (T*B) i = T.mulVec '' step V.label B i :=
      fun T B => columnSpace_mul ..
    have ha : step V.label (F t) i = step V.label (phase N z * normalized H k m z) i := by
      rw [h.every_branch ht.1 ht.2.le hz,hs,← hft.2 i,← hs,← mul_assoc,← phase_add,add_neg_cancel,
        phase,zero_smul,exp_zero,one_mul]
    rw [he,hs,ha,← hs,← mul_assoc,phase_neg_mul,one_mul]
  filter_upwards [ht] with t ht
  rwa [normalized_logCoord]

end
end ZilberPink.Coordinates.Variation
