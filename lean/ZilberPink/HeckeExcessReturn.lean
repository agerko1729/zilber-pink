import ZilberPink.CMClassAction
import ZilberPink.LegendreDelta
import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Recurrence of each modular value at every real boundary point
-/

namespace ZilberPink.Legendre.CM

open Set Filter
open scoped Topology
noncomputable section
variable {f : ℂ → ℂ} (h : Modular f) {w : ℂ} (hw : 0 < w.im)

include h hw in
private theorem recurrent_rat (q : ℚ) : (q:ℂ) ∈ closure {z | 0 < z.im ∧ f z = f w} := by
  let g := fun n : ℕ => -1/(w + n)
  have ht : Tendsto g atTop (𝓝 0) := by
    have hi := tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℂ)
    have hh : Tendsto (fun n : ℕ => -(1/(n:ℂ)) / (w*(1/n) + 1)) atTop (𝓝 0) := by
      simpa using hi.neg.div ((hi.const_mul w).add_const 1) (by simp)
    refine hh.congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have hn' : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    dsimp [g]
    rw [show w*(1/(n:ℂ)) + 1 = (w+n)/n by field_simp]
    field_simp
  have hz (n : ℕ) : 0 < (w + n).im := by simpa using hw
  have ha (n : ℕ) : f (w + n) = f w := by
    induction n with
    | zero => simp
    | succ n ih => simpa only [Nat.cast_succ,←add_assoc] using (h.shift _ (hz n)).trans ih
  obtain ⟨A,h₁,h₂⟩ := q.isCoprime_num_den.exists_SL2_col 1
  have hd : 0 < (A:MatZ).det := by rw [A.property]; norm_num
  have hr : row A 0 1 ≠ 0 := by simp [row,h₂,q.den_nz]
  have hc : ContinuousAt (frac A) 0 :=
    ((continuousAt_const.mul continuousAt_id).add continuousAt_const).div
      ((continuousAt_const.mul continuousAt_id).add continuousAt_const) hr
  have he : frac A 0 = (q:ℂ) := by simp [frac,row,h₁,h₂,Rat.cast_def]
  rw [←he]
  apply mem_closure_of_tendsto (hc.tendsto.comp ht)
  apply Eventually.of_forall
  intro n
  have hn := Delta.neg_inv_pos (hz n)
  exact ⟨frac_pos hd hn,(h.frac A hn).trans ((h.inv _ (hz n)).trans (ha n))⟩

include h hw in
theorem Modular.recurrence {x : ℂ} (hx : x.im = 0) :
    ∃ᶠ z in 𝓝[≠] x, 0 < z.im ∧ f z = f w := by
  let S := closure {z | 0 < z.im ∧ f z = f w}
  have hcl : IsClosed (Complex.ofReal ⁻¹' S) := isClosed_closure.preimage Complex.continuous_ofReal
  have hr : range ((↑) : ℚ → ℝ) ⊆ Complex.ofReal ⁻¹' S := by
    rintro _ ⟨q,rfl⟩
    change ((q:ℝ):ℂ) ∈ S
    simpa only [Complex.ofReal_ratCast] using recurrent_rat h hw q
  have he : (x.re:ℂ) = x := Complex.ext rfl hx.symm
  have hh : x ∈ S := he ▸ closure_minimal hr hcl (Rat.denseRange_cast x.re)
  apply frequently_nhdsWithin_iff.mpr
  exact (mem_closure_iff_frequently.mp hh).mono fun y hy =>
    ⟨hy,fun he => by have h := hy.1; rw [show y = x from he,hx] at h; exact lt_irrefl _ h⟩

end
end ZilberPink.Legendre.CM
