import ZilberPink.QJIdeal
import ZilberPink.PrimeChartHeight

/-!
# Bounding the number of strict increases in height

Below the ideal of the initial point no minimal prime can
survive if a derivative is eventually nonzero there. The
height of each prime still under consideration increases by
at least one at each stage.
-/

namespace ZilberPink.Separation

open MvPolynomial PrimeChart

theorem nonzero_of_jet_steps {n : ℕ} {A : PolyField n} {p : JetRing n} {x : Fin n → ℂ}
    (hx : ∃ j, eval x (lieIter A p j) ≠ 0) (T : ℕ → ℕ)
    (hT : ∀ i, ∃ N, T i + N ≤ T (i+1) ∧ ∀ q ∈ (jetIdeal A p (T i)).radical, q^N ∈ jetIdeal A p (T i)) :
    ∃ j ≤ T (n+1), eval x (lieIter A p j) ≠ 0 := by
  let m : Spec n := PrimeSpectrum.comap (eval x) ⟨⊥,inferInstance⟩
  have hmem (q : JetRing n) : q ∈ m.asIdeal ↔ eval x q = 0 := Iff.rfl
  obtain ⟨v,hv⟩ := hx
  have hh (i : ℕ) : ∀ P : Spec n, P ≤ m → jetIdeal A p (T i) ≤ P.asIdeal → (i : ℕ∞) ≤ Order.height P := by
    induction i with
    | zero => simp
    | succ i ih =>
      intro P hP hJ
      obtain ⟨N,hN,hpow⟩ := hT i
      have he := (jetIdeal_mono A p hN).trans hJ
      have hj := (jetIdeal_mono A p (Nat.le_add_right (T i) N)).trans he
      obtain ⟨Q,hQ,hle⟩ := Ideal.exists_minimalPrimes_le hj
      let P' : Spec n := ⟨Q,hQ.isPrime⟩
      have hlt : P' < P := by
        refine lt_of_le_of_ne hle (fun heq => ?_)
        have hle' : jetIdeal A p (T i+N) ≤ Q := by
          change jetIdeal A p (T i+N) ≤ P'.asIdeal
          rwa [heq]
        exact hv ((hmem _).mp (hP (hle (stable_jet_prime A p hQ hpow hle' v))))
      rw [Nat.cast_add,Nat.cast_one]
      exact (add_le_add_left (ih P' (hlt.le.trans hP) hQ.le) 1).trans (Order.height_add_one_le hlt)
  by_contra! he
  have hl := hh (n+1) m le_rfl ((jetIdeal_le A p).mpr fun j hj => (hmem _).mpr (he j hj))
  have hr : Order.height m ≤ (n : ℕ∞) :=
    (le_self_add).trans (height_add_coheight_le m)
  have : n+1 ≤ n := by exact_mod_cast hl.trans hr
  omega

end ZilberPink.Separation
