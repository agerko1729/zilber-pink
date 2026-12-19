import ZilberPink.PointMotionBound
import ZilberPink.PointMotionFrames
import ZilberPink.PointMotionMark
import ZilberPink.PointMotionMetric

/-!
# Transporting a polynomial filtration frame to a nearby disk value

The central marking may vary along the sequence. All splittings
are measured in one reference lattice.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Precision Separation Tensor MvPolynomial Module
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r)


namespace SectorJetData

variable {V} {I : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {Z : ℕ → Subvariety X}
    (E : V.SectorJetData I u g Z) (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop)


variable {x : X} {m : ℕ} {w : ℕ → X} {t : ℕ → ℝ}

include hu in
theorem exists_marked_near_disk (hs : M.Smooth) (hm : E.MarkedMetric x m) (ht : NegligibleNorm I u g t)
    (hd : ∀ᶠ a in (I : Filter ℕ), 0 < t a ∧ ∃ f : ℂ → X,
      f 0 = E.y a ∧ f (t a:ℂ) = w a ∧ ∀ z ∈ Metric.ball 0 1, M.HolomorphicCurveAt f z) :
    ∃ R : ℕ → Mat r, (∀ i j, Negligible I u g (fun a => frameValue E.S (E.x a) i j - R a i j)) ∧
      ∀ᶠ a in (I : Filter ℕ), ∃ γ : Path (M.point (w a)) (M.point x),
        (∀ i, (weilForm V.weight V.label (V.Q x) (V.transportedFrame γ).val i i).re ≤ (u a:ℝ)^(m+1)) ∧
          (R a).det ≠ 0 ∧ ∀ i, step V.label (R a) i = step V.label (V.transportedFrame γ).val i := by
  classical
  obtain ⟨s,C,hs₀,hs₁,hC,h⟩ := DiskMetric.exists_grade_distance V.weight V.label (V.Q x)
  let A := fun a => frameValue E.S (E.x a)
  let U := fun a => (u a:ℝ)^(m+1)
  let P (a : ℕ) (F : Mat r) := Polarized V.weight V.label (V.Q x) F ∧
    ∀ i, (weilForm V.weight V.label (V.Q x) F i i).re ≤ U a
  let Q (a : ℕ) (B : Mat r × Mat r) := P a B.1 ∧ P a B.2 ∧
    ((A a).det ≠ 0 ∧ ∀ p, step V.label (A a) p = step V.label B.1 p) ∧
    (∃ γ : Path (M.point (w a)) (M.point x), (V.transportedFrame γ).val = B.2) ∧
    ‖grade V.weight V.label B.2 - grade V.weight V.label B.1‖ ≤ C * (u a:ℝ)^(m*2) * t a
  have he : ∀ᶠ a in (I : Filter ℕ), ∃ B, Q a B := by
    filter_upwards [hm,hd,(ht.tendsto_zero hu).eventually (gt_mem_nhds hs₀),
      hu.2.eventually (eventually_ge_atTop 2)] with a hm hd ht hu'
    obtain ⟨γ,hγ,ha,hf⟩ := hm
    obtain ⟨hp,f,h₀,h₁,hh⟩ := hd
    have hta : (t a:ℂ) ∈ Metric.ball 0 1 := by simpa [abs_of_pos hp] using ht.trans hs₁
    obtain ⟨δ,H,h₀,h₁,hH⟩ := V.exists_marked_motion hs hh γ hta h₀ h₁
    have hdiag : ∀ i, (weilForm V.weight V.label (V.Q x) (H 0) i i).re ≤ (u a:ℝ)^m := by rwa [h₀]
    obtain ⟨hG,hgrade⟩ := h H hH _ (by positivity) hdiag _ ⟨hp.le,ht.le⟩
    rw [h₀,h₁,← pow_mul] at hgrade
    rw [h₁] at hG
    have hge : 2*(u a:ℝ)^m ≤ U a := by
      unfold U
      rw [pow_succ,mul_comm]
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hu') (by positivity)
    have hh : (u a:ℝ)^m ≤ U a := (le_mul_of_one_le_left (by positivity) one_le_two).trans hge
    exact ⟨((V.transportedFrame γ).val,(V.transportedFrame δ).val),
      ⟨V.polarized_transportedFrame γ,fun i => (hγ i).trans hh⟩,
      ⟨V.polarized_transportedFrame δ,fun i => (hG i).trans hge⟩,⟨ha,hf⟩,⟨δ,rfl⟩,hgrade⟩
  let B := fun a => if he : ∃ B, Q a B then he.choose else (1,1)
  have hB : ∀ᶠ a in (I : Filter ℕ), Q a (B a) := he.mono fun a he => by
    simpa only [B,dif_pos he] using he.choose_spec
  let F := fun a => (B a).1
  let G := fun a => (B a).2
  have hgrade : NegligibleNorm I u g (fun a => grade V.weight V.label (G a) - grade V.weight V.label (F a)) := by
    have hc := (moderate_const hu (C:ℂ)).mul hu (moderate_scale_power hu (m*2))
    apply NegligibleNorm.of_mul hu (y := fun a => (C:ℂ) * (↑((u a:ℝ)^(m*2)):ℂ)) hc.norm ht
    filter_upwards [hB,hd] with a hB hd
    rw [← Complex.ofReal_mul,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg (by positivity),abs_of_pos hd.1]
    exact hB.2.2.2.2
  obtain ⟨R,hR,hr⟩ := DiskMetric.exists_close_frame hu (F := F) (G := G) (A := A)
    (moderate_scale_power hu (m+1)) (hB.mono fun _ h => h.1) (hB.mono fun _ h => h.2.1)
    hgrade (E.moderate_frame hu) (hB.mono fun _ h => h.2.2.1)
  refine ⟨R,hR,?_⟩
  filter_upwards [hB,hr] with a hB hr
  obtain ⟨γ,hγ⟩ := hB.2.2.2.1
  refine ⟨γ,?_⟩
  rw [hγ]
  exact ⟨hB.2.1.2,hr⟩

end SectorJetData
end
end ZilberPink.Coordinates.Variation
