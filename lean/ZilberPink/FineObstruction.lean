import ZilberPink.FineRelations

/-!
# Uniform separation of tests up to a positive power of the scale

This excludes small sections of bounded degree on
the entire fine polydisk. The bound on the degree is
essential to this argument.
-/

namespace ZilberPink.Precision

open Filter Metric Coordinates MvPolynomial
open scoped Topology

variable {L : Ultrafilter ℕ} {u : ℕ → ℕ}

theorem power_budget_of_subpower {P : ℕ → ℕ → Prop} (hu : Tendsto u (L : Filter ℕ) atTop)
    (h : ∀ b, Subpower L b u → ∀ᶠ a in (L : Filter ℕ), P a (b a)) :
    ∃ m : ℕ, 0 < m ∧ ∀ᶠ a in (L : Filter ℕ), ∀ i : ℕ, i^m ≤ u a → P a i := by
  classical
  by_contra! hf
  let b a := if h : ∃ i, ¬ P a i then Nat.find h else 0
  have hb (m : ℕ) (hm : 0 < m) : ∀ᶠ a in (L : Filter ℕ), b a ^ m ≤ u a ∧ ¬ P a (b a) := by
    have he := hf m hm
    filter_upwards [he] with a he
    obtain ⟨i,hi,hp⟩ := he
    have ht : ∃ i, ¬ P a i := ⟨i,hp⟩
    simp only [b,dif_pos ht]
    exact ⟨(Nat.pow_le_pow_left (Nat.find_min' ht hp) m).trans hi,Nat.find_spec ht⟩
  have hs : Subpower L b u := by
    intro m
    rcases m.eq_zero_or_pos with rfl | hm
    · simpa only [pow_zero] using hu.eventually (eventually_ge_atTop 1)
    exact (hb m hm).mono fun _ h => h.1
  obtain ⟨_,h,h'⟩ := ((hb 1 zero_lt_one).and (h b hs)).exists
  exact h.2 h'

variable {d : ℕ} {g κ r : ℝ} {x : ℕ → Vec d}
    (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop) (hm : ∀ i, Moderate L u g (fun a => x a i))

include hu hm in
theorem IndependentResidue.power_separation (hi : IndependentResidue L u g x) (hκ : g < κ) (hr : g < r) :
    ∃ m : ℕ, 0 < m ∧ ∀ᶠ a in (L : Filter ℕ), ∀ i : ℕ, i^m ≤ u a →
      ∀ p ∈ tests (Fin d) i, p ≠ 0 → ∀ t ∈ ball (x a) (fineRadius u κ a), ∀ e,
        Real.exp (-(u a:ℝ)^r) * ‖p.coeff e‖ < ‖eval t p‖ := by
  classical
  apply power_budget_of_subpower hu.2
  intro b hb
  by_contra h
  have he := Ultrafilter.eventually_not.mpr h
  push Not at he
  let Bad := fun a (p : MvPolynomial (Fin d) ℂ) (t : Vec d) =>
    p ∈ tests (Fin d) (b a) ∧ p ≠ 0 ∧ t ∈ ball (x a) (fineRadius u κ a) ∧
      ∃ e, ‖eval t p‖ ≤ Real.exp (-(u a:ℝ)^r) * ‖p.coeff e‖
  have ha (a) : ∃ p t, (∃ p t, Bad a p t) → Bad a p t := by
    by_cases h : ∃ p t, Bad a p t
    · obtain ⟨p,t,ht⟩ := h
      exact ⟨p,t,fun _ => ht⟩
    exact ⟨0,0,fun h' => (h h').elim⟩
  choose p t hp using ha
  have he' : ∀ᶠ a in (L : Filter ℕ), Bad a (p a) (t a) := by
    filter_upwards [he] with a h
    obtain ⟨q,hq,hn,v,hv,e,he⟩ := h
    exact hp a ⟨q,v,hq,hn,hv,e,he⟩
  have hl : LowHeight L u p := ⟨b,b,b,hb,hb,hb,he'.mono fun _ h => h.1⟩
  have ht : NegligibleNorm L u g (fun a => x a - t a) := by
    apply (negligible_fineRadius hu hκ 1).of_le
    filter_upwards [he'] with a h
    rw [one_mul,Real.norm_eq_abs,← dist_eq_norm,dist_comm]
    exact (mem_ball.mp h.2.2.1).le.trans (le_abs_self _)
  obtain ⟨c,hc,hc'⟩ := hl.coefficients hu
  have hd : Negligible L u g (fun a => (Real.exp (-(u a:ℝ)^r):ℂ)) :=
    ⟨r,hr,.of_forall fun _ => by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]⟩
  have hz : Negligible L u g (fun a => eval (t a) (p a)) := by
    apply (hd.mul_moderate hu hc).of_norm_le
    filter_upwards [he',hc'] with a h hc
    obtain ⟨e,he⟩ := h.2.2.2
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact he.trans (mul_le_mul_of_nonneg_left (hc e).1 (Real.exp_pos _).le)
  have hh := ((hl.eval hu hm ((negligibleNorm_vec hu).mp ht)).2.add hu hz)
  simp only [sub_add_cancel] at hh
  obtain ⟨_,he,hz⟩ := (he'.and (hi p hl hh)).exists
  exact he.2.1 hz

end ZilberPink.Precision
