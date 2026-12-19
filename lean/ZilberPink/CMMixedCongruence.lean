import ZilberPink.CMMixedProduct

/-!
# An integral correction to the prime-degree modular product
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

namespace Delta

open CM

def correction (p : ℕ) (a z : ℂ) : ℂ :=
  (a ^ (triangularIndices p).card - mixedProduct p a z) / p

variable {p : ℕ} {a : ℂ}

theorem modular_correction (hp : 0 < p) : Modular (correction p a) := by
  have h := modular_mixedProduct hp a
  exact ⟨fun z hz => (analyticAt_const.sub (h.analytic z hz)).div_const,
    fun z hz => by rw [correction,correction,h.inv z hz],
    fun z hz => by rw [correction,correction,h.shift z hz]⟩

theorem correction_laurent (hp : p.Prime) (ho : Odd p) (ha : a ∈ O) : Laurent p (correction p a) := by
  have hk : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hc : Laurent p (fun _ => a) := Laurent.const ha
  have H (t : Finset (ℕ × ℕ × ℕ)) (ht : t ⊆ triangularIndices p) :
      Laurent p (fun z => (a ^ t.card - ∏ i ∈ t, (a - mixedSheet p i z)) / p) := by
    induction t using Finset.induction_on with
    | empty => simpa using (Laurent.const (N := p) O.zero_mem)
    | insert i t hi ih =>
      have h := mixedSheet_laurent hp ho (ht (Finset.mem_insert_self ..))
      have he : Laurent p (mixedSheet p i) := by
        refine (h.mul (Laurent.const (O.natCast_mem p))).congr' (.of_forall fun z => ?_)
        exact div_mul_cancel₀ _ hk
      have hv := (hc.sub he hp.pos).mul (ih (Finset.Subset.trans (Finset.subset_insert _ _) ht))
      refine (hv.add (h.mul (hc.pow t.card)) hp.pos).congr' (.of_forall fun z => ?_)
      simp only [Finset.card_insert_of_notMem hi,Finset.prod_insert hi,pow_succ]
      ring
  exact H _ (fun _ h => h)

/-- A specialization of Kronecker's congruence. The normalized
mixed difference raised to the sheet count is divisible by $p$ in
the ring of algebraic integers. -/
theorem mixed_divisible (hp : p.Prime) (ho : Odd p) {z : ℂ} (hz : 0 < z.im)
    (h₁ : J z ∈ O) (h₂ : J ((p : ℂ)*z) ∈ O) :
    mixed p (J z) (J ((p : ℂ)*z)) ^ (triangularIndices p).card / p ∈ O := by
  let a := mixed p (J z) (J ((p : ℂ)*z))
  have ha : a ∈ O := O.mul_mem (O.sub_mem (O.pow_mem h₁ p) h₂) (O.sub_mem h₁ (O.pow_mem h₂ p))
  have he : mixedProduct p a z = 0 := by
    have ht : (p,0,1) ∈ triangularIndices p := (mem_triangularIndices hp.pos _).mpr (by simp)
    apply Finset.prod_eq_zero ht
    simp [a,mixedSheet,triangle]
  have h := (correction_laurent hp ho ha).integral (modular_correction hp.pos) (generator hp.pos) hz h₁
  rwa [correction,he,sub_zero] at h

end Delta
end
end ZilberPink.Legendre
