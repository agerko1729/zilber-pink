import ZilberPink.YXCore

/-!
# Paths of bounded reciprocal-distance integral

Use arclength as a parameter on each segment. The
projected path is nonexpanding, and the integral
of reciprocal distance is additive at the joins.
-/

namespace ZilberPink.Energy.Cut

open Set MeasureTheory Metric

variable {Ω Θ : Type*} [TopologicalSpace Ω] [TopologicalSpace Θ]

def ShortWalk (z : Ω → ℂ) (P : Finset ℂ) (R ε : ℝ) (p q : Ω) (C : ℝ) : Prop :=
  ∃ (l : ℝ) (γ : ℝ → Ω), 0 ≤ l ∧ γ 0 = p ∧ γ l = q ∧ ContinuousOn γ (Icc 0 l) ∧
    (∀ t ∈ Icc 0 l, ‖z (γ t)‖ ≤ 2*R ∧ ∀ x ∈ P, ε ≤ dist (z (γ t)) x) ∧
    (∀ s t, 0 ≤ s → s ≤ t → t ≤ l → dist (z (γ t)) (z (γ s)) ≤ t-s) ∧
    (∫ t in 0..l, (infDist (z (γ t)) P)⁻¹) ≤ C

namespace ShortWalk

variable {z : Ω → ℂ} {w : Θ → ℂ} {P : Finset ℂ} {R ε C D : ℝ} {p q u : Ω}

theorem map (h : ShortWalk z P R ε p q C) {f : Ω → Θ} (hc : Continuous f) (he : ∀ a, w (f a) = z a) :
    ShortWalk w P R ε (f p) (f q) C := by
  obtain ⟨l,γ,hl,h₀,h₁,hγ,hb,hd,hI⟩ := h
  refine ⟨l,f ∘ γ,hl,congrArg f h₀,congrArg f h₁,hc.comp_continuousOn hγ,?_⟩
  simp only [Function.comp_apply,he]
  exact ⟨hb,hd,hI⟩

theorem mono (h : ShortWalk z P R ε p q C) (hc : C ≤ D) : ShortWalk z P R ε p q D := by
  obtain ⟨l,γ,hl,h₀,h₁,hγ,hb,hd,hI⟩ := h
  exact ⟨l,γ,hl,h₀,h₁,hγ,hb,hd,hI.trans hc⟩

theorem refl (hp : ‖z p‖ ≤ 2*R ∧ ∀ x ∈ P, ε ≤ dist (z p) x) : ShortWalk z P R ε p p 0 := by
  refine ⟨0,fun _ => p,le_rfl,rfl,rfl,continuousOn_const,fun _ _ => hp,?_,by simp⟩
  intro s t _ h _
  simpa using sub_nonneg.mpr h

theorem trans (h : ShortWalk z P R ε p q C) (h' : ShortWalk z P R ε q u D)
    (hz : Continuous z) (hn : P.Nonempty) (he : 0 < ε) : ShortWalk z P R ε p u (C+D) := by
  obtain ⟨a,f,ha,hf₀,hf₁,hf,hfb,hfd,hfi⟩ := h
  obtain ⟨b,g,hb,hg₀,hg₁,hg,hgb,hgd,hgi⟩ := h'
  let γ := fun t => if t ≤ a then f t else g (t-a)
  have hL (t) (ht : t ≤ a) : γ t = f t := if_pos ht
  have hR (t) (ht : a ≤ t) : γ t = g (t-a) := by
    rcases eq_or_lt_of_le ht with rfl | ht
    · rw [hL _ le_rfl,sub_self,hf₁,hg₀]
    · exact if_neg ht.not_ge
  have hm : MapsTo (fun t => t-a) (Icc a (a+b)) (Icc 0 b) := by
    intro t ht
    exact ⟨sub_nonneg.mpr ht.1,by linarith [ht.2]⟩
  have hab : a ≤ a+b := le_add_of_nonneg_right hb
  have hc : ContinuousOn γ (Icc 0 (a+b)) := by
    have hl : ContinuousOn γ (Icc 0 a) := hf.congr fun t ht => hL t ht.2
    have hr : ContinuousOn γ (Icc a (a+b)) :=
      (hg.comp (continuous_id.sub continuous_const).continuousOn hm).congr fun t ht => hR t ht.1
    rw [← Icc_union_Icc_eq_Icc ha hab]
    exact hl.union_of_isClosed hr isClosed_Icc isClosed_Icc
  have hv (t) (ht : t ∈ Icc 0 (a+b)) : ‖z (γ t)‖ ≤ 2*R ∧ ∀ x ∈ P, ε ≤ dist (z (γ t)) x := by
    rcases le_total t a with h | h
    · rw [hL t h]; exact hfb _ ⟨ht.1,h⟩
    · rw [hR t h]; exact hgb _ (hm ⟨h,ht.2⟩)
  have hd₁ (s t) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t ≤ a) : dist (z (γ t)) (z (γ s)) ≤ t-s := by
    rw [hL t ht,hL s (hst.trans ht)]
    exact hfd _ _ hs hst ht
  have hd₂ (s t) (hs : a ≤ s) (hst : s ≤ t) (ht : t ≤ a+b) : dist (z (γ t)) (z (γ s)) ≤ t-s := by
    rw [hR t (hs.trans hst),hR s hs]
    exact (hgd (s-a) (t-a) (by linarith) (by linarith) (by linarith)).trans_eq (by ring)
  refine ⟨a+b,γ,ha.trans hab,(hL 0 ha).trans hf₀,by rw [hR _ hab,add_sub_cancel_left,hg₁],hc,hv,?_,?_⟩
  · intro s t hs hst ht
    rcases le_total t a with h | h
    · exact hd₁ s t hs hst h
    rcases le_total a s with h' | h'
    · exact hd₂ s t h' hst ht
    linarith [dist_triangle (z (γ t)) (z (γ a)) (z (γ s)),hd₁ s a hs h' le_rfl,hd₂ a t le_rfl h ht]
  let k := fun t => (infDist (z (γ t)) P)⁻¹
  have hk : ContinuousOn k (Icc 0 (a+b)) :=
    ((continuous_infDist_pt (P : Set ℂ)).comp_continuousOn (hz.comp_continuousOn hc)).inv₀
      fun t ht => (he.trans_le (infDist_lower hn (hv t ht).2)).ne'
  have hl := (hk.mono (Icc_subset_Icc le_rfl hab)).intervalIntegrable_of_Icc (μ := volume) ha
  have hr := (hk.mono (Icc_subset_Icc ha le_rfl)).intervalIntegrable_of_Icc (μ := volume) hab
  change (∫ t in 0..a+b, k t) ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals hl hr]
  apply add_le_add
  · refine le_trans (le_of_eq ?_) hfi
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le ha]
    intro t ht
    simp only [k,hL _ ht.2]
  · calc
      _ = ∫ t in a..a+b, (infDist (z (g (t-a))) P)⁻¹ := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le hab]
        intro t ht
        simp only [k,hR _ ht.1]
      _ = ∫ t in 0..b, (infDist (z (g t)) P)⁻¹ := by
        rw [intervalIntegral.integral_comp_sub_right (fun t => (infDist (z (g t)) P)⁻¹) a,sub_self,add_sub_cancel_left]
      _ ≤ D := hgi

end ShortWalk
end ZilberPink.Energy.Cut
