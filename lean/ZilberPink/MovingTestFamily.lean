import ZilberPink.MovingTestLimit
import ZilberPink.MovingTestTransverse

/-! # Families of horizontal pencils along one divisor -/

namespace ZilberPink.Coordinates.WeightEstimate

open Matrix NormedSpace WeightDescent HodgeMinors Filter PuncturedLine Set
open scoped Topology Matrix.Norms.Elementwise

variable {r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]

structure Pencils (w : ℤ) (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ)
    (H : E → ℂ → Mat r) (N : Mat r) : Prop where
  nilp : IsNilpotent N
  rational : ∀ σ : ℂ ≃+* ℂ, σ.mapMatrix N = N
  shift : ∀ᶠ y in 𝓝 (0:E), Shift w a Q (H y) (exp N)
  transverse : ∃ U ∈ 𝓝 (0:E), ∀ z : ℂ, 0 < z.im → ∀ (y : E) (c : ℂ), c • y ∈ U →
    HorizontalAt w a Q (fun t => H (t • y) z) c

structure Unwinds (a : Fin r → ℤ) (H : E → ℂ → Mat r) (N : Mat r) (F : ℂ × E → Mat r) : Prop where
  analytic : AnalyticAt ℂ F 0
  det : (F 0).det ≠ 0
  branches : ∀ᶠ x in 𝓝 (0:ℂ × E), ∀ z, Complex.exp (turn*z) = x.1 →
    ∀ i, step a (phase N z * F x) i = step a (H x.2 z) i

variable {w p : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {N : Mat r}
    {H : E → ℂ → Mat r} {F : ℂ × E → Mat r}

theorem Pencils.limitFiltration (h : Pencils w a Q H N) (hF : Unwinds a H N F) (D : Chains N) :
    ∀ᶠ y in 𝓝 (0:E), D.LimitFiltration w a (F (0,y)) := by
  have h₀ : Tendsto (fun y : E => ((0:ℂ),y)) (𝓝 0) (𝓝 0) := continuousAt_const.prodMk continuousAt_id
  have hd : ∀ᶠ x in 𝓝 0, (F x).det ≠ 0 :=
    hF.analytic.continuousAt.eventually (continuous_id.matrix_det.continuousAt.eventually_ne hF.det)
  filter_upwards [h.shift,h₀.eventually hF.analytic.eventually_analyticAt,h₀.eventually hd,
    h₀.eventually hF.branches.eventually_nhds] with y hy ha hd hb
  let g := fun t : ℂ => (t,y)
  have hg : AnalyticAt ℂ g 0 := analyticAt_id.prod analyticAt_const
  exact hy.limitFiltration (A := F ∘ g) D h.nilp h.rational (ha.comp_of_eq hg rfl) hd
    ((hg.continuousAt.eventually hb).filter_mono nhdsWithin_le_nhds)

theorem Pencils.finite_classes (h : Pencils w a Q H N) (hF : Unwinds a H N F) (hw : w = 2*p) (K R : ℝ)
    {α : Type} {l : Filter α} {t z : α → ℂ} {y : α → E} (ht : Tendsto t l (𝓝 0)) (hy : Tendsto y l (𝓝 0))
    (hz : ∀ᶠ x in l, Complex.exp (turn*z x) = t x) (hb : ∀ᶠ x in l, |(z x).re| ≤ R) :
    ∃ S : Finset (Vec r), ∀ᶠ x in l, ∀ v, Integral v → v ∈ step a (H (y x) (z x)) p →
      (pairing Q v v).re ≤ K → v ∈ S ∧ N.mulVec v = 0 ∧ v ∈ step a (F 0) p := by
  obtain ⟨D⟩ := exists_chains h.rational h.nilp
  have he := h.limitFiltration hF D
  have hh : D.LimitFiltration w a (F 0) := he.self_of_nhds
  obtain ⟨hg,hz'⟩ := LogPolynomial.Growth.of_upper_halfplane (show 0 < 2*Real.pi by positivity) ht
    (by simpa only [Complex.ofReal_mul,Complex.ofReal_ofNat,turn] using hz) hb
  have hx : Tendsto (fun x => (t x,y x)) l (𝓝 0) := ht.prodMk_nhds hy
  have hx' : Tendsto (fun x => ((0:ℂ),y x)) l (𝓝 0) := tendsto_const_nhds.prodMk_nhds hy
  obtain ⟨M,U,hU,hM⟩ := hF.analytic.hasStrictFDerivAt.exists_lipschitzOnWith
  have hgap : ∀ᶠ x in l, ‖F (t x,y x) - F (0,y x)‖ ≤ (M:ℝ) * ‖t x‖ := by
    filter_upwards [hx.eventually hU,hx'.eventually hU] with x hx hx'
    simpa using hM.norm_sub_le hx hx'
  obtain ⟨b,C,hC,hc⟩ := h.shift.self_of_nhds.norm_comparison h.nilp (h.rational (starRingAut (R := ℂ))) D R
  have h₀ := hF.analytic.continuousAt.tendsto
  obtain ⟨S,hS⟩ := hh.finite_classes D h.rational hw (C*(2*K)) M (h₀.comp hx) (h₀.comp hx') (hy.eventually he) hgap hg hz'
  obtain ⟨W,hW,hT⟩ := h.transverse
  refine ⟨S,?_⟩
  filter_upwards [hS,hx.eventually hF.branches,hz,hb,hz'.eventually (eventually_gt_atTop (max b 0)),
    hy.eventually h.shift,hy.eventually (DiskMetric.transverse_bound hW hT)] with x hs hF hz hb hi hshift hr v hv hp hq
  obtain ⟨hi,hi'⟩ := max_lt_iff.mp hi
  have hm := sq_middle (hshift.horizontal _ hi').1 hw hv.real hp
  have hcmp := hr (z x) hi' v hv.real
  rw [hm] at hcmp
  refine hs v hv ((hF _ hz p).symm ▸ hp) ((hc _ hi hb v).1.trans ?_)
  exact mul_le_mul_of_nonneg_left (hcmp.trans (mul_le_mul_of_nonneg_left hq (by norm_num))) hC.le

end ZilberPink.Coordinates.WeightEstimate
