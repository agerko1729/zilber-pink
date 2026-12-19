import ZilberPink.FineDigits

/-!
# Dyadic accuracy after a finite-precision displacement
-/

namespace ZilberPink.Precision

open Filter
open scoped Topology

variable {l : Filter ℕ} {u : ℕ → ℕ} {g : ℝ} {c : ℕ}

theorem NegligibleNorm.eventually_half_exp {E : Type} [NormedAddCommGroup E] {v : ℕ → E}
    (h : NegligibleNorm l u g v) (hu : Tendsto u l atTop) (hc : (c:ℝ) ≤ g) :
    ∀ᶠ a in l, ‖v a‖ < Real.exp (-((u a ^ c : ℕ):ℝ))/2 := by
  have hu' : 0 ≤ g ∧ Tendsto u l atTop := ⟨(Nat.cast_nonneg c).trans hc,hu⟩
  obtain ⟨r,hr,h⟩ := (moderate_const hu' 2).mul_negligible hu' h
  filter_upwards [h,hu.eventually (eventually_gt_atTop 1)] with a h ha
  have hb : 2*‖v a‖ ≤ Real.exp (-((u a:ℝ)^r)) := by simpa using h
  have ht : Real.exp (-((u a:ℝ)^r)) < Real.exp (-((u a ^ c : ℕ):ℝ)) := by
    rw [Real.exp_lt_exp,neg_lt_neg_iff,Nat.cast_pow,← Real.rpow_natCast]
    exact Real.rpow_lt_rpow_of_exponent_lt (by exact_mod_cast ha) (hc.trans_lt hr)
  linarith

theorem exists_rounding_bits (hu : Tendsto u l atTop) (hc : (c:ℝ) ≤ g) :
    ∃ (m : ℕ → ℕ) (N : ℕ), (∀ B : ℝ, 0 ≤ B → NegligibleNorm l u g (fun a => B*(2/(2:ℝ)^(m a)))) ∧
      ∀ᶠ a in l, 2/(2:ℝ)^(m a) < Real.exp (-((u a ^ c : ℕ):ℝ))/2 ∧
        (u a:ℝ)+1 ≤ (2:ℝ)^(m a) ∧ u a^c + u a^c*(3*m a+2) + 1 ≤ u a^N := by
  obtain ⟨s,hs⟩ := exists_nat_gt g
  have hg : 0 ≤ g := (Nat.cast_nonneg c).trans hc
  have hs' : 0 < s := by exact_mod_cast hg.trans_lt hs
  let k := fineScale u s
  let m := fun a => fineBits (k a)
  have hk := tendsto_fineScale hu (hg.trans_lt hs)
  have he (a) : k a = (u a:ℝ)^s := Real.rpow_natCast _ _
  have h (B : ℝ) (hB : 0 ≤ B) : NegligibleNorm l u g (fun a => B*(2/(2:ℝ)^(m a))) := by
    apply (negligible_fineRadius ⟨hg,hu⟩ hs B).of_le
    filter_upwards [hk.eventually fineBits_accuracy] with a ha
    change ‖B * (2/(2:ℝ)^(m a))‖ ≤ ‖B * Real.exp (-k a * Real.log (k a))‖
    rw [Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg (by positivity),abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left ha.1.le hB
  refine ⟨m,c+s*2+1,h,?_⟩
  filter_upwards [(h 1 zero_le_one).eventually_half_exp hu hc,hu.eventually (eventually_ge_atTop 3),
    hk.eventually fineBits_accuracy,hk.eventually (fineBits_cost (ε := 1) zero_lt_one)] with a h ha hb hm
  have h' : (u a:ℝ) ≤ k a := by
    rw [he]
    exact_mod_cast (show u a ≤ u a ^ s by simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 0 < u a) hs')
  refine ⟨by simpa using h,(show (u a:ℝ)+1 ≤ Real.exp (k a)+1 by linarith [Real.add_one_le_exp (k a)]).trans hb.2,?_⟩
  have hd : 3*m a + 2 ≤ u a ^ (s*2) := by
    change 3*(m a:ℝ)+2 ≤ (k a)^((1:ℝ)+1) at hm
    rw [one_add_one_eq_two,Real.rpow_two,he,← pow_mul] at hm
    exact_mod_cast hm
  rw [pow_succ,pow_add]
  calc
    _ ≤ u a^c + u a^c*u a^(s*2) + 1 := by gcongr
    _ ≤ (u a^c*u a^(s*2))*3 := by
      have hp : 0 < u a^c := pow_pos (by omega) _
      have hh : u a^c ≤ u a^c*u a^(s*2) := Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)
      omega
    _ ≤ _ := Nat.mul_le_mul_left _ ha

end ZilberPink.Precision
