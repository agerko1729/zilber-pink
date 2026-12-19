import ZilberPink.ADFInverse

/-!
# Height ratios and rationality of the comparison factor

The smaller height divided by the larger has a finite
limit along an ultrafilter. A nonzero rational matrix
determines the comparison factor over the rationals.
-/

namespace ZilberPink.Coordinates.SplitLimit.GradedEnd

open Filter Matrix Set
open scoped Topology

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {α : Type}
    {E F : GradedEnd w a} {l : Ultrafilter α} {t s : α → ℂ} {e : α → RationalChange r}

private theorem Match.ratio_limit_of_le (h : E.Match F (l:Filter α) t s e)
    (he : ∀ᶠ i in (l:Filter α), y (t i) ≤ y (s i)) :
    ∃ c : ℝ, 0 ≤ c ∧ Tendsto (fun i => y (t i) / y (s i)) (l:Filter α) (𝓝 c) := by
  let f := fun i => y (t i) / y (s i)
  have hk : ∀ᶠ i in (l:Filter α), f i ∈ Icc 0 1 := by
    filter_upwards [he,(y_large h.left).eventually (eventually_gt_atTop 0)] with i hi ht
    have hs := ht.trans_le hi
    exact ⟨div_nonneg ht.le hs.le,(div_le_one hs).mpr hi⟩
  obtain ⟨c,hc,ht⟩ := isCompact_Icc.ultrafilter_le_nhds (l.map f) (le_principal_iff.mpr hk)
  exact ⟨c,hc.1,ht⟩

theorem Match.ratio_cases (h : E.Match F (l:Filter α) t s e) :
    Tendsto (fun i => y (t i) / y (s i)) (l:Filter α) (𝓝 0) ∨
    Tendsto (fun i => y (s i) / y (t i)) (l:Filter α) (𝓝 0) ∨
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun i => y (t i) / y (s i)) (l:Filter α) (𝓝 c) := by
  have he : ∀ᶠ i in (l:Filter α), y (t i) ≤ y (s i) ∨ y (s i) ≤ y (t i) :=
    .of_forall fun _ => le_total _ _
  rcases Ultrafilter.eventually_or.mp he with h₁|h₂
  · obtain ⟨c,hc,hr⟩ := h.ratio_limit_of_le h₁
    rcases hc.eq_or_lt with rfl|hc
    · exact .inl hr
    exact .inr (.inr ⟨c,hc,hr⟩)
  obtain ⟨c,hc,hr⟩ := h.symm.ratio_limit_of_le h₂
  rcases hc.eq_or_lt with rfl|hc
  · exact .inr (.inl hr)
  exact .inr (.inr ⟨c⁻¹,inv_pos.mpr hc,ratio_inv hc hr⟩)

theorem rational_multiplier {g : RationalChange r} {c : ℝ} (hc : 0 < c) (hn : F.N ≠ 0)
    (he : g.l * E.N = (c:ℂ) • (F.N * g.l)) : ∃ q : ℚ, 0 < q ∧ (q:ℂ) = c := by
  have hm : F.N * g.l ≠ 0 := by
    intro h
    apply hn
    rw [← mul_one F.N,← g.lv,← mul_assoc,h,zero_mul]
  have hσ (σ : ℂ ≃+* ℂ) : σ (c:ℂ) = c := by
    have hg : σ.mapMatrix g.l = g.l := by
      ext i j
      obtain ⟨q,hq⟩ := g.l_rat i j
      change σ (g.l i j) = g.l i j
      rw [← hq,map_ratCast]
    have hs (A : Mat r) : σ.mapMatrix ((c:ℂ) • A) = σ (c:ℂ) • σ.mapMatrix A := by
      ext i j
      exact map_mul σ _ _
    have h := congrArg σ.mapMatrix he
    rw [map_mul,hs,map_mul,hg,E.rat,F.rat,he] at h
    exact (smul_left_injective ℂ hm) h.symm
  obtain ⟨q,hq⟩ := rational_of_fixed hσ
  have hh : (q:ℝ) = c := Complex.ofReal_injective (by simpa only [Complex.ofReal_ratCast] using hq)
  exact ⟨q,Rat.cast_pos.mp (hh.symm ▸ hc),hq⟩

end ZilberPink.Coordinates.SplitLimit.GradedEnd
