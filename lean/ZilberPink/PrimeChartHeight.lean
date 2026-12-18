import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import ZilberPink.PrimeChartDefs

/-!
# Height under elimination of one coordinate

Extension of coefficient ideals gives a strictly monotone map of
prime spectra. Extension after contraction lies below the original
prime. A relation with nonvanishing leading coefficient makes this
inclusion strict and accounts for one additional unit of height.
-/

namespace ZilberPink.PrimeChart

open MvPolynomial

variable {n : ℕ}

/-- Extension of a prime allowing a free leading coordinate. -/
noncomputable def extend (Q : Spec n) : Spec (n + 1) :=
  PrimeSpectrum.comap (finSuccEquiv ℂ n).toRingHom
    ⟨Q.asIdeal.map Polynomial.C, Ideal.isPrime_map_C_of_isPrime⟩

theorem mem_extend_iff (Q : Spec n) (f : Polynomial (MvPolynomial (Fin n) ℂ)) :
    (finSuccEquiv ℂ n).symm f ∈ (extend Q).asIdeal ↔ ∀ i, f.coeff i ∈ Q.asIdeal := by
  change finSuccEquiv ℂ n ((finSuccEquiv ℂ n).symm f) ∈ Q.asIdeal.map Polynomial.C ↔ _
  rw [AlgEquiv.apply_symm_apply, Ideal.mem_map_C_iff]

theorem tail_extend (Q : Spec n) : tail (extend Q) = Q := by
  apply PrimeSpectrum.ext
  ext f
  change (finSuccEquiv ℂ n).symm (Polynomial.C f) ∈ (extend Q).asIdeal ↔ f ∈ Q.asIdeal
  rw [mem_extend_iff]
  constructor
  · intro h
    simpa using h 0
  · intro h i
    by_cases hi : i = 0
    · simpa [hi] using h
    · simp [Polynomial.coeff_C, hi]

theorem extend_strictMono : StrictMono (extend (n := n)) := by
  intro Q R h
  refine lt_of_le_of_ne ?_ (fun he => h.ne ?_)
  · exact Ideal.comap_mono (Ideal.map_mono h.le)
  · simpa only [tail_extend] using congrArg tail he

theorem extend_tail_le (P : Spec (n + 1)) : extend (tail P) ≤ P := by
  have hl : (tail P).asIdeal.map Polynomial.C ≤ P.asIdeal.comap (finSuccEquiv ℂ n).symm.toRingHom :=
    Ideal.map_le_iff_le_comap.mpr le_rfl
  intro a ha
  have he : (finSuccEquiv ℂ n).symm (finSuccEquiv ℂ n a) ∈ P.asIdeal := hl ha
  simpa only [AlgEquiv.symm_apply_apply] using he

theorem height_tail_le (P : Spec (n + 1)) : Order.height (tail P) ≤ Order.height P :=
  (Order.height_le_height_apply_of_strictMono _ extend_strictMono (tail P)).trans
    (Order.height_mono (extend_tail_le P))

theorem height_tail_add_one_le (P : Spec (n + 1))
    (hf : ∃ f : Polynomial (MvPolynomial (Fin n) ℂ),
      (finSuccEquiv ℂ n).symm f ∈ P.asIdeal ∧ f.leadingCoeff ∉ (tail P).asIdeal) :
    Order.height (tail P) + 1 ≤ Order.height P := by
  obtain ⟨f, hf, hl⟩ := hf
  have hlt : extend (tail P) < P := by
    refine lt_of_le_of_ne (extend_tail_le P) fun he => ?_
    have hm : (finSuccEquiv ℂ n).symm f ∈ (extend (tail P)).asIdeal := he.symm ▸ hf
    exact hl ((mem_extend_iff (tail P) f).mp hm f.natDegree)
  exact (add_le_add_left (Order.height_le_height_apply_of_strictMono _ extend_strictMono
    (tail P)) 1).trans (Order.height_add_one_le hlt)

/-- Every chain through a prime is bounded by the number of variables. -/
theorem height_add_coheight_le (P : Spec n) :
    Order.height P + Order.coheight P ≤ (n : ℕ∞) := by
  have hd : Order.krullDim (Spec n) = (↑(n : ℕ∞) : WithBot ℕ∞) := by
    change ringKrullDim (MvPolynomial (Fin n) ℂ) = n
    rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field,
      Nat.card_fin, zero_add]
  rw [Order.krullDim_eq_iSup_height_add_coheight_of_nonempty] at hd
  exact (le_iSup (fun Q : Spec n => Order.height Q + Order.coheight Q) P).trans_eq
    (WithBot.coe_eq_coe.mp hd)

end ZilberPink.PrimeChart
