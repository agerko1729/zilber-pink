import ZilberPink.EnergyPathWalk
import ZilberPink.YXGenerators
import ZilberPink.YXInterval

/-!
# Costs for oriented access segments

Both orientations of a segment have the same estimate.
A generator traverses the three access segments in
each of two sheets.
-/

namespace ZilberPink.Energy.Cut

open Set Hermitian Metric

variable {F Ω : Type*} [TopologicalSpace Ω] {X : FlatCover F Ω}
  {P : Finset ℂ} {R ε : ℝ} {p q : Ω}

theorem Line.symm (h : Line X P R ε p q) : Line X P R ε q p := by
  obtain ⟨γ,a,b,ha,hb,h₀,h₁,hc,hs,hd⟩ := h
  exact ⟨γ,b,a,hb,ha,h₁,h₀,hc,hs,hd⟩

theorem Access.symm (h : Access X P R ε p q) : Access X P R ε q p := by
  obtain ⟨u,v,h₁,h₂,h₃⟩ := h
  exact ⟨v,u,h₃.symm,h₂.symm,h₁.symm⟩

private theorem parameter {a b : ℝ} (ha : |a| ≤ R) (hb : |b| ≤ R) :
    ∃ (l : ℝ) (u : ℝ → ℝ), 0 ≤ l ∧ l ≤ 2*R ∧ Continuous u ∧ u 0 = a ∧ u l = b ∧
      MapsTo u (Icc 0 l) (Icc (-R) R) ∧ ∀ s t, |u s-u t| = |s-t| := by
  obtain ⟨ha,ha'⟩ := abs_le.mp ha
  obtain ⟨hb,hb'⟩ := abs_le.mp hb
  rcases le_total a b with h | h
  · refine ⟨b-a,fun t => a+t,by linarith,by linarith,continuous_const.add continuous_id,by simp,by simp,?_,?_⟩
    · intro t ht
      exact ⟨by linarith [ht.1],by linarith [ht.2]⟩
    · intro s t
      change |(a+s)-(a+t)| = _
      congr 1
      ring
  · refine ⟨a-b,fun t => a-t,by linarith,by linarith,continuous_const.sub continuous_id,by simp,by simp,?_,?_⟩
    · intro t ht
      exact ⟨by linarith [ht.2],by linarith [ht.1]⟩
    · intro s t
      change |(a-s)-(a-t)| = _
      rw [show (a-s)-(a-t) = -(s-t) by ring,abs_neg]

theorem Line.shortWalk (h : Line X P R ε p q) (hn : P.Nonempty) (he : 0 < ε) :
    ShortWalk X.z P R ε p q (segmentCount P.card R ε / 300) := by
  obtain ⟨γ,a,b,ha,hb,h₀,h₁,hc,hs,hd⟩ := h
  obtain ⟨l,u,hl,hl',hu,hu₀,hu₁,hm,hu'⟩ := parameter ha hb
  let f := γ ∘ u
  have hf := hc.comp hu.continuousOn hm
  have hz : ContinuousOn (fun t => X.z (f t)) (Icc 0 l) :=
    (continuous_subtype_val.comp X.cover.continuous).comp_continuousOn hf
  have hd' (s) (h₁ : s ∈ Icc 0 l) (t) (h₂ : t ∈ Icc 0 l) :
      dist (X.z (f s)) (X.z (f t)) = |s-t| := (hd _ (hm h₁) _ (hm h₂)).trans (hu' s t)
  refine ⟨l,f,hl,by simp [f,hu₀,h₀],by simp [f,hu₁,h₁],hf,fun _ ht => hs _ (hm ht),?_,?_⟩
  · intro s t hs hst ht
    rw [hd' t ⟨hs.trans hst,ht⟩ s ⟨hs,hst.trans ht⟩,abs_of_nonneg (sub_nonneg.mpr hst)]
  have hi := inv_infDist_integral_le hl hz (fun s hs t ht => (hd' s hs t ht).ge) hn he
    (fun t ht => infDist_lower hn (hs _ (hm ht)).2)
  rw [sub_zero] at hi
  have hh : Real.log ((ε+l)/ε) ≤ Real.log ((ε+2*R)/ε) := by
    apply Real.log_le_log (by positivity)
    gcongr
  unfold segmentCount
  linarith only [hi,mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) P.card)]

theorem Access.shortWalk (h : Access X P R ε p q) (hn : P.Nonempty) (he : 0 < ε) :
    ShortWalk X.z P R ε p q (segmentCount P.card R ε / 100) := by
  have hc : Continuous X.z := continuous_subtype_val.comp X.cover.continuous
  obtain ⟨u,v,h₁,h₂,h₃⟩ := h
  have ht := ((h₁.shortWalk hn he).trans (h₂.shortWalk hn he) hc hn he).trans (h₃.shortWalk hn he) hc hn he
  exact ht.mono (by linarith)

end ZilberPink.Energy.Cut
