import ZilberPink.ReachableTests

/-!
# Strict inequalities survive negligible perturbations of a low algebraic sample
-/

namespace ZilberPink.Precision.Locus

open Filter Coordinates MvPolynomial PrimeChart Separation RealSampling
open scoped Topology
noncomputable section

variable {n : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {x y : ℕ → Vec n} {P : ℕ → Finset (JetRing (n+n))}

theorem small_pair (h : Small L u x) (hu : Tendsto u (L : Filter ℕ) atTop) :
    Small L u (fun a => pair (x a)) := by
  apply small_of_constants hu
  intro i
  induction i using Fin.addCases with
  | left i => simpa only [pair,Fin.append_left] using h.coeff (I:=Fin (n+n)) i
  | right i =>
    have he := MaximalSystem.low_conj (h.coeff (I:=Fin (n+n)) i)
    simpa only [pair,Fin.append_right,map_C,Pi.star_apply,starRingEnd_apply] using he

private theorem negligible_pair (hu : Tendsto u (L : Filter ℕ) atTop)
    (h : NegligibleNorm L u 0 (fun a => x a - y a)) :
    ∀ i, Negligible L u 0 (fun a => pair (x a) i - pair (y a) i) := by
  have he := (negligibleNorm_vec ⟨le_rfl,hu⟩).mp h
  intro i
  induction i using Fin.addCases with
  | left i => simpa only [pair,Fin.append_left,Pi.sub_apply] using he i
  | right i =>
    apply (he i).of_norm_le
    exact .of_forall fun a => by simp only [pair,Fin.append_right,Pi.sub_apply,Pi.star_apply,← star_sub,norm_star,le_refl]

private theorem persists (hu : Tendsto u (L : Filter ℕ) atTop) {z w : ℕ → ℂ}
    (h : LowHeight L u (fun a => (C (z a) : JetRing 1)))
    (hd : Negligible L u 0 (fun a => z a - w a)) :
    ∀ᶠ a in (L : Filter ℕ), 0 < (z a).re → 0 < (w a).re := by
  by_contra he
  have hb : ∀ᶠ a in (L : Filter ℕ), 0 < (z a).re ∧ (w a).re ≤ 0 := by
    filter_upwards [Ultrafilter.eventually_not.mpr he] with a h
    push Not at h
    exact h
  let v := fun a => ((2*(z a).re : ℝ):ℂ)
  have hh : LowHeight L u (fun a => (C (v a) : JetRing 1)) := by
    refine lowHeight_congr (h.add (MaximalSystem.low_conj h) hu) (.of_forall fun a => ?_)
    dsimp only
    rw [map_C,← map_add]
    congr 1
    apply Complex.ext <;> simp [v,two_mul]
  have hv : Small L u (fun a (_ : Fin 1) => v a) := small_of_constants hu (fun _ => hh)
  obtain ⟨N⟩ := exists_maximalSystem hu (fun a (_ : Fin 1) => v a)
  have hm := (hv.separated hu N).gap _ (lowHeight_X hu (0:Fin 1))
  simp only [eval_X] at hm
  have hn : Negligible L u 0 v := by
    apply ((moderate_const ⟨le_rfl,hu⟩ 2).mul_negligible ⟨le_rfl,hu⟩ hd).of_norm_le
    filter_upwards [hb] with a ha
    have he := Complex.re_le_norm (z a - w a)
    rw [Complex.sub_re] at he
    rw [norm_mul,show ‖(2:ℂ)‖ = 2 by norm_num,show ‖v a‖ = 2*(z a).re by
      dsimp only [v]
      rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (mul_pos zero_lt_two ha.1)]]
    linarith [ha.2]
  obtain ⟨a,ha,hv⟩ := (hb.and (hm hn)).exists
  exact (mul_pos zero_lt_two ha.1).ne' (Complex.ofReal_eq_zero.mp hv)

theorem positive_of_negligible (hu : Tendsto u (L : Filter ℕ) atTop) (h : Small L u x)
    (hP : LowHeightList L u P) (hx : ∀ᶠ a in (L : Filter ℕ), x a ∈ positive (P a))
    (hd : NegligibleNorm L u 0 (fun a => x a - y a)) : ∀ᶠ a in (L : Filter ℕ), y a ∈ positive (P a) := by
  have hh := small_pair h hu
  obtain ⟨N⟩ := exists_maximalSystem hu (fun a => pair (x a))
  have he := (hh.separated hu N).moderate
  have hv : ∀ᶠ a in (L : Filter ℕ), ∀ p ∈ P a, 0 < (eval (pair (x a)) p).re → 0 < (eval (pair (y a)) p).re := by
    apply hP.eventually_all
    intro p hp _
    have hm : PolynomialMap L u (fun a w (_ : Fin 1) => eval w (p a)) := fun _ => ⟨p,hp,fun _ _ => rfl⟩
    exact persists hu ((hm.small hu hh).coeff 0) (hp.eval ⟨le_rfl,hu⟩ he (negligible_pair hu hd)).2
  exact (hx.and hv).mono fun _ h p hp => h.2 p hp (h.1 p hp)

end
end ZilberPink.Precision.Locus
