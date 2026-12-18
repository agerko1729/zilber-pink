import ZilberPink.PrimeChartGraph
import ZilberPink.PrimeChartHeight
import ZilberPink.PrimeChartStep

/-!
# Generic analytic charts by elimination

One polynomial outside the prime suffices to exclude all bad
specializations. At each step either the chart gains a free
coordinate or the prime gains at least one unit of height.
-/

namespace ZilberPink.PrimeChart

open Coordinates MvPolynomial

variable {n : ℕ}

private noncomputable def embed (q : MvPolynomial (Fin n) ℂ) : MvPolynomial (Fin (n + 1)) ℂ :=
  (finSuccEquiv ℂ n).symm (Polynomial.C q)

private theorem eval_embed (x : Vec (n + 1)) (q : MvPolynomial (Fin n) ℂ) :
    eval x (embed q) = eval (Fin.tail x) q := by
  conv_lhs => rw [← Fin.cons_self_tail x, embed, eval_cons, Polynomial.eval₂_C]

/-- The parameter count plus the prime height is at least the
number of ambient coordinates. -/
theorem exists_chart_open (P : Spec n) :
    ∃ (d : ℕ) (q : MvPolynomial (Fin n) ℂ), (n : ℕ∞) ≤ Order.height P + d ∧ q ∉ P.asIdeal ∧
      ∀ x ∈ locus P, eval x q ≠ 0 → Nonempty (LocalChart (locus P) x d) := by
  induction n with
  | zero =>
    exact ⟨0, 1, bot_le, P.isPrime.one_notMem, fun _ hx _ => ⟨LocalChart.empty hx⟩⟩
  | succ n ih =>
    obtain ⟨d, q, hb, hq, hc⟩ := ih (tail P)
    have hqe : embed q ∉ P.asIdeal := hq
    rcases step P with h | ⟨f, hf, hl, hd, he⟩
    · refine ⟨d + 1, embed q, ?_, hqe, ?_⟩
      · rw [Nat.cast_add, Nat.cast_one, Nat.cast_add, Nat.cast_one, ← add_assoc]
        exact add_le_add_left (hb.trans (add_le_add_left (height_tail_le P) _)) 1
      · intro x hx hno
        rw [eval_embed] at hno
        obtain ⟨c⟩ := hc _ (mem_tail hx) hno
        rw [← Fin.cons_self_tail x]
        exact ⟨c.withFree fun w y => ⟨fun hy => mem_tail (P := P) (y := Fin.cons w y) hy, h w y⟩⟩
    · let r := (finSuccEquiv ℂ n).symm f.derivative
      refine ⟨d, embed q * embed f.leadingCoeff * r, ?_, ?_, ?_⟩
      · rw [Nat.cast_add, Nat.cast_one]
        calc
          (n : ℕ∞) + 1 ≤ Order.height (tail P) + d + 1 := add_le_add_left hb 1
          _ = Order.height (tail P) + 1 + d := add_right_comm _ _ _
          _ ≤ _ := add_le_add_left (height_tail_add_one_le P ⟨f, hf, hl⟩) _
      · intro hm
        have hh := (P.isPrime.mem_or_mem hm).resolve_right hd
        exact hqe ((P.isPrime.mem_or_mem hh).resolve_right hl)
      · intro x hx hno
        simp only [map_mul, eval_embed, mul_ne_zero_iff] at hno
        obtain ⟨c⟩ := hc _ (mem_tail hx) hno.1.1
        rw [← Fin.cons_self_tail x]
        refine chart_of_root P f hf he c (by rwa [Fin.cons_self_tail]) hno.1.2 ?_
        rw [← eval_cons, Fin.cons_self_tail]
        exact hno.2

/-- The prime coheight bounds the length of chains above the
prime. The analytic chart attains at least this dimension. -/
theorem exists_chart_coheight (P : Spec n) :
    ∃ (d : ℕ) (q : MvPolynomial (Fin n) ℂ), Order.coheight P ≤ (d : ℕ∞) ∧ q ∉ P.asIdeal ∧
      ∀ x ∈ locus P, eval x q ≠ 0 → Nonempty (LocalChart (locus P) x d) := by
  obtain ⟨d, q, hb, hq, hc⟩ := exists_chart_open P
  have h := height_add_coheight_le P
  have hh : Order.height P ≠ ⊤ := ne_top_of_le_ne_top (ENat.coe_ne_top n)
    (le_self_add.trans h)
  exact ⟨d, q, (ENat.add_le_add_iff_left hh).mp (h.trans hb), hq, hc⟩

end ZilberPink.PrimeChart
