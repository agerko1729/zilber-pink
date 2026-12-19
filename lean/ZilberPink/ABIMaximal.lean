import ZilberPink.ABIMinors

/-!
# Maximal rank of a low rational matrix on the whole affine locus

A test vanishing at the representative must vanish on
its prime. Auxiliary centers are required to belong to
that prime and to be in the domain of the rational tests.
-/

namespace ZilberPink.Precision.JetFamily

open Filter Coordinates MvPolynomial Separation

variable {β I J : Type} {n : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {x : ℕ → Vec n}
    (N : Locus.MaximalSystem L u x) (hu : Tendsto u (L : Filter ℕ) atTop)
    {a : β → ℕ} {v : β → Vec n}

include hu in
theorem ratio_zero_on_prime {f : β → ℂ} (hf : Ratio L u a v f) :
    ∀ᶠ k in (L : Filter ℕ), ∀ b c, a b = k → a c = k → v b = x k → v c ∈ PrimeChart.locus (N.prime k) →
      f b = 0 → f c = 0 := by
  obtain ⟨p,q,hp,_,h⟩ := hf
  have he : ∀ᶠ k in (L : Filter ℕ), eval (x k) (p k) = 0 → p k ∈ (N.prime k).asIdeal := by
    by_cases hx : ∀ᶠ k in (L : Filter ℕ), eval (x k) (p k) = 0
    · exact ((N.low_iff hu hp).mpr hx).mono fun _ h _ => h
    exact (Ultrafilter.eventually_not.mpr hx).mono fun _ h hh => (h hh).elim
  filter_upwards [he] with k he b c hb hc hv hw h₀
  rw [(h b).2,div_eq_zero_iff,or_iff_left (h b).1,hb,hv] at h₀
  rw [(h c).2,hc,hw _ (he h₀),zero_div]

variable [Fintype I] [Fintype J]

include hu in
theorem rank_on_prime {A : β → Matrix I J ℂ} (hA : ∀ i j, Ratio L u a v (fun b => A b i j)) :
    ∀ᶠ k in (L : Filter ℕ), ∀ b c, a b = k → a c = k → v b = x k → v c ∈ PrimeChart.locus (N.prime k) →
      (A c).rank ≤ (A b).rank := by
  have h (d : Fin (Fintype.card I + 1)) (s : Fin d.val → I) (t : Fin d.val → J) :=
    ratio_zero_on_prime N hu (Ratio.det (A := fun b => (A b).submatrix s t) hu (fun i j => hA (s i) (t j)))
  filter_upwards [eventually_all.mpr fun d => eventually_all.mpr fun s => eventually_all.mpr (h d s)]
    with k h b c hb hc hv hw
  obtain ⟨s,t,hn⟩ := MinorCorrection.exists_fullRank_minor (A c)
  have h' := mt (h ⟨(A c).rank,Nat.lt_succ_of_le (A c).rank_le_card_height⟩ s t b c hb hc hv hw) hn
  have he : ((A b).submatrix s t).rank = (A c).rank := by
    simpa using (Matrix.linearIndependent_rows_of_det_ne_zero h').rank_matrix
  exact he.ge.trans ((A b).rank_submatrix_le s t)

end ZilberPink.Precision.JetFamily
