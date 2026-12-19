import ZilberPink.MovingSamplesMark
import ZilberPink.MovingSamplesShrink
import ZilberPink.MovingSamplesCenters

/-!
# A single transported marking for an entire inner sheet
-/

namespace ZilberPink.Coordinates.Variation

open Filter Precision Separation Tensor MvPolynomial Module
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r)
    {I : Ultrafilter ℕ} {u : ℕ → ℕ} {g κ : ℝ} {Z : ℕ → Subvariety X} {b : ℕ → X} {j : Fin n}

open ProjectiveModel ProjectiveModel.SampleWindow

open Metric Set WeightEstimate

structure WindowMarking (V : Variation M r) (x : X) (W : M.SampleWindow I u κ j Z b) where
  H : ℕ → Vec W.dim → Mat r
  m : ℕ
  spec : ∀ᶠ a in (I : Filter ℕ), (∀ t ∈ W.region a, MarkedSource V.weight V.label (V.Q x) (H a) t ∧
    ∃ γ : Path (M.point (W.f a t)) (M.point x), (V.transportedFrame γ).val = H a t) ∧
      ∀ i, (weilForm V.weight V.label (V.Q x) (H a (W.center a)) i i).re ≤ (u a:ℝ)^m

theorem exists_windowMarking (hs : M.Smooth) (hM : M.StableOverAlgebraics) (x : X)
    (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop) (hb : M.BaseSamples I u g j Z b)
    (hm : ∀ i, Moderate I u g (fun a => M.chart j (b a) i)) (W : M.SampleWindow I u κ j Z b) :
    Nonempty (V.WindowMarking x W) := by
  classical
  obtain ⟨m,h⟩ := V.exists_base_diagonal hs hM x hu hb hm
  let P := fun a (H : Vec W.dim → Mat r) =>
    (∀ t ∈ W.region a, MarkedSource V.weight V.label (V.Q x) H t ∧
      ∃ γ : Path (M.point (W.f a t)) (M.point x), (V.transportedFrame γ).val = H t) ∧
      ∀ i, (weilForm V.weight V.label (V.Q x) (H (W.center a)) i i).re ≤ (u a:ℝ)^m
  have ht : ∀ᶠ a in (I : Filter ℕ), ∃ H, P a H := by
    filter_upwards [W.spec,h] with a hw h
    obtain ⟨γ,hγ⟩ := h
    have ha : ∀ t ∈ W.region a, M.AnalyticSource (W.f a) t := by
      intro t ht d q hq h₀
      have he : Tendsto q (𝓝 0) (𝓝 t) := h₀ ▸ hq.continuousAt.tendsto
      refine ⟨j,(he.eventually (isOpen_ball.eventually_mem ht)).mono fun z hz => (hw.2.1 _ hz).1,?_⟩
      exact (hw.2.1 _ ht).2.1.comp_of_eq hq h₀
    obtain ⟨H,hH,h⟩ := V.exists_marked_ball (c := W.center a) hs (show 0 < fineRadius u κ a from Real.exp_pos _) ha γ hw.1
    exact ⟨H,h,fun i => by rw [hH]; exact hγ i⟩
  let H := fun a => if h : ∃ H, P a H then h.choose else fun _ => 1
  exact ⟨⟨H,m,ht.mono fun a h => by change P a (H a); simpa only [H,dif_pos h] using h.choose_spec⟩⟩

private theorem exists_line {d : ℕ} {c w : Vec d} {s R : ℝ} (hs : 0 < s) (hd : dist w c < s*R) :
    ∃ p : ℂ → Vec d, p 0 = c ∧ p s = w ∧ AnalyticOnNhd ℂ p univ ∧ MapsTo p (ball 0 1) (ball c R) := by
  let v := w - c
  let p := fun z : ℂ => c + (z / (s:ℂ)) • v
  have hs' : (s:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
  refine ⟨p,by simp [p],by simp [p,v,hs'],fun z _ => ?_,fun z hz => ?_⟩
  · exact analyticAt_const.fun_add ((analyticAt_id.div analyticAt_const hs').smul analyticAt_const)
  rw [mem_ball,dist_eq_norm,show p z - c = (z / (s:ℂ)) • v from add_sub_cancel_left ..,
    norm_smul,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hs,div_mul_eq_mul_div,div_lt_iff₀ hs,mul_comm R]
  rw [mem_ball,dist_zero_right] at hz
  rw [dist_eq_norm] at hd
  exact (mul_le_of_le_one_left (norm_nonneg _) hz.le).trans_lt hd

variable {V} {x : X} {W : M.SampleWindow I u κ j Z b} (T : V.WindowMarking x W)

omit [IrreducibleSpace X] in
theorem WindowMarking.inner (hu : Tendsto u (I : Filter ℕ) atTop) (hk : 0 < κ) (hg : κ < g) :
    ∀ᶠ a in (I : Filter ℕ), ∀ t ∈ (W.shrink hu hk hg).region a, t ∈ W.region a ∧
      ∀ i, (weilForm V.weight V.label (V.Q x) (T.H a t) i i).re ≤ (u a:ℝ)^(T.m+1) := by
  obtain ⟨s,hs,h₁,h⟩ := DiskMetric.exists_diagonal_disk V.weight V.label
  filter_upwards [T.spec,hu.eventually (eventually_ge_atTop 2),
    fineRadius_le hu (hk.trans hg) 1 s⁻¹,Sampling.sampleRadius_lt_fineRadius hu hk hg] with a hT hu' hf hh t ht
  rw [neg_one_mul] at hf
  have hl := hf.trans_lt hh
  have hn : fineRadius u g a < s * fineRadius u κ a := by
    rw [inv_mul_lt_iff₀ hs] at hl
    exact hl
  have ht' : dist t (W.center a) < s * fineRadius u κ a := (mem_ball.mp ht).trans hn
  obtain ⟨p,h₀,hp,ha,hp'⟩ := exists_line hs ht'
  have hmem : (s:ℂ) ∈ ball 0 1 := by simpa [abs_of_pos hs] using (show s < 1 by linarith only [h₁])
  refine ⟨hp ▸ hp' hmem,fun i => ?_⟩
  have hm := h (V.Q x) (T.H a ∘ p) (fun z hz => (hT.1 _ (hp' hz)).1.curve (ha z (mem_univ _)))
    (s:ℂ) (by simp [abs_of_pos hs]) i
  rw [Function.comp_apply,Function.comp_apply,hp,h₀] at hm
  rw [pow_succ,mul_comm]
  exact hm.trans ((mul_le_mul_of_nonneg_left (hT.2 i) (by norm_num)).trans
    (mul_le_mul_of_nonneg_right (le_trans (by norm_num : (5:ℝ)/4 ≤ 2) (by exact_mod_cast hu')) (by positivity)))

end
end ZilberPink.Coordinates.Variation
