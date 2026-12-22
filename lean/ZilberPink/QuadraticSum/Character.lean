import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import Mathlib.Data.Real.Basic
import ZilberPink.QuadraticSum.Hyperbola

/-!
# Quadratic characters with the Euler factor at two removed

For positive m the character is given on odd n by the Jacobi
symbol of −m modulo n. We include nonsquarefree m.
-/

namespace ZilberPink.QuadraticSum

noncomputable section

def symbol (a : ℤ) (n : ℕ) : ℝ := if Odd n then (jacobiSym a n : ℝ) else 0

def chi (m : ℕ) := symbol (-(m:ℤ))

theorem symbol_cases (a : ℤ) (n : ℕ) : symbol a n = 0 ∨ symbol a n = 1 ∨ symbol a n = -1 := by
  rcases jacobiSym.trichotomy a n with h|h|h <;> by_cases hn : Odd n <;> simp [symbol,hn,h]

theorem symbol_mul (a : ℤ) (m n : ℕ) : symbol a (m*n) = symbol a m * symbol a n := by
  by_cases hm : Odd m
  · by_cases hn : Odd n
    · rw [symbol,if_pos (hm.mul hn),symbol,if_pos hm,symbol,if_pos hn,
        jacobiSym.mul_right' _ hm.pos.ne' hn.pos.ne',Int.cast_mul]
    simp [symbol,Nat.odd_mul,hn]
  simp [symbol,Nat.odd_mul,hm]

theorem chi_mul (m a b : ℕ) : chi m (a*b) = chi m a * chi m b := symbol_mul _ _ _

theorem chi_one (m : ℕ) : chi m 1 = 1 := by simp [chi,symbol]

theorem chi_cases (m n : ℕ) : chi m n = 0 ∨ chi m n = 1 ∨ chi m n = -1 := symbol_cases _ _

theorem chi_abs_le (m n : ℕ) : |chi m n| ≤ 1 := by
  rcases chi_cases m n with h|h|h <;> simp [h]

theorem chi_zero (m n : ℕ) : chi m n = 0 ↔ ¬n.Coprime (2*m) := by
  rw [Nat.coprime_mul_iff_right,Nat.coprime_two_right]
  by_cases hn : Odd n
  · simp only [chi,symbol,hn,if_true,Int.cast_eq_zero,jacobiSym.eq_zero_iff,true_and]
    rw [Nat.coprime_comm]
    simp [hn.pos.ne',Nat.Coprime,Int.gcd]
  simp [chi,symbol,hn]

theorem chi_zero_of_dvd {m p : ℕ} (hp : p.Prime) (hd : p ∣ 2*m) : chi m p = 0 :=
  (chi_zero m p).mpr (fun h => hp.coprime_iff_not_dvd.mp h hd)

theorem chi_prime_cases {m p : ℕ} (hp : p.Prime) (hd : ¬p ∣ 2*m) : chi m p = 1 ∨ chi m p = -1 :=
  (chi_cases m p).resolve_left (fun h => (chi_zero m p).mp h (hp.coprime_iff_not_dvd.mpr hd))

theorem chi_prime {m p : ℕ} (hp : p.Prime) (hd : ¬p ∣ 2*m) :
    chi m p = 1 ↔ IsSquare (-(m:ZMod p)) := by
  have : Fact p.Prime := ⟨hp⟩
  have ho : Odd p := Nat.coprime_two_right.mp (Nat.coprime_mul_iff_right.mp (hp.coprime_iff_not_dvd.mpr hd)).1
  have hh : chi m p = -1 ↔ ¬IsSquare (-(m:ZMod p)) := by
    rw [chi,symbol,if_pos ho,←Int.cast_one (R:=ℝ),←Int.cast_neg,Int.cast_inj,
      ZMod.nonsquare_iff_jacobiSym_eq_neg_one,Int.cast_neg,Int.cast_natCast]
  rcases chi_prime_cases hp hd with h|h <;> norm_num [h] at hh ⊢ <;> exact hh

theorem chi_product (m k : ℕ) : chi m * chi k = symbol (↑(m*k)) := by
  funext n
  by_cases hn : Odd n
  · rw [Pi.mul_apply,chi,chi,symbol,symbol,symbol,if_pos hn,if_pos hn,if_pos hn,
      ←Int.cast_mul,←jacobiSym.mul_left,neg_mul_neg,Nat.cast_mul]
  simp [chi,symbol,hn]

theorem chi_eq_of_square {m k n : ℕ} (h : IsSquare (m*k)) (hn : n.Coprime (2*m*k)) :
    chi m n = chi k n := by
  have hm := (Nat.coprime_mul_iff_right.mp hn).1
  have hk := (Nat.coprime_mul_iff_right.mp (show n.Coprime (2*k*m) by rwa [mul_right_comm])).1
  have ho := Nat.coprime_two_right.mp (Nat.coprime_mul_iff_right.mp hm).1
  have hp : 0 ≤ chi m n * chi k n := by
    obtain ⟨d,hd⟩ := h
    rw [←Pi.mul_apply,chi_product,hd,symbol,if_pos ho,Nat.cast_mul,jacobiSym.mul_left,Int.cast_mul]
    exact mul_self_nonneg _
  rcases (chi_cases m n).resolve_left (fun h => (chi_zero m n).mp h hm) with h|h <;>
    rcases (chi_cases k n).resolve_left (fun h => (chi_zero k n).mp h hk) with hh|hh <;>
      rw [h,hh] at hp ⊢ <;> norm_num at hp

end
end ZilberPink.QuadraticSum

/-!
# Detecting a nonsquare by reciprocity

An odd prime with odd multiplicity allows an independent choice
of a nonsquare residue. A remaining factor of two is detected
modulo eight. In removing square factors we take care to keep
the residue coprime to the original modulus.
-/

namespace ZilberPink.QuadraticSum

noncomputable section

theorem symbol_period {a : ℤ} {x y : ℕ} (h : Nat.ModEq (4*a.natAbs) x y) :
    symbol a x = symbol a y := by
  have hh : x % 2 = y % 2 := h.of_dvd (by use 2*a.natAbs;ring)
  have ho : Odd x ↔ Odd y := by rw [Nat.odd_iff,Nat.odd_iff,hh]
  by_cases hn : Odd x
  · rw [symbol,symbol,if_pos hn,if_pos (ho.mp hn),jacobiSym.mod_right _ hn,
      jacobiSym.mod_right _ (ho.mp hn),h]
  simp [symbol,hn,mt ho.mpr hn]

private theorem unit_of_nonzero {a : ℤ} {x : ℕ} (h : symbol a x ≠ 0) :
    x.Coprime (4*a.natAbs) := by
  have ho : Odd x := by by_contra he;exact h (by simp [symbol,he])
  have he : a.gcd x = 1 := by
    by_contra he
    exact h (by simp [symbol,ho,jacobiSym.eq_zero_iff.mpr ⟨ho.pos.ne',he⟩])
  rw [Nat.coprime_mul_iff_right]
  exact ⟨ho.coprime_two_right.mul_right ho.coprime_two_right,(show a.natAbs.Coprime x from he).symm⟩

private theorem detect_prime {p k : ℕ} (hp : p.Prime) (hd : ¬p ∣ k) :
    ∃ x : ℕ, Nat.ModEq (4*k) x 1 ∧ jacobiSym p x = -1 := by
  by_cases hh : p = 2
  · subst p
    have hk : Odd k := Nat.coprime_two_left.mp (hp.coprime_iff_not_dvd.mpr hd)
    rw [Nat.odd_iff] at hk
    refine ⟨4*k+1,Nat.add_modEq_left,?_⟩
    rw [Nat.cast_two,jacobiSym.at_two (Nat.odd_iff.mpr (by omega)),
      ZMod.χ₈_nat_mod_eight,show (4*k+1)%8 = 5 by omega]
    rfl
  have : Fact p.Prime := ⟨hp⟩
  have ho : Odd p := hp.odd_of_ne_two hh
  obtain ⟨a,ha⟩ := FiniteField.exists_nonsquare (F:=ZMod p) (by rwa [ringChar.eq (ZMod p) p])
  have hc : p.Coprime (4*k) := (ho.coprime_two_right.mul_right ho.coprime_two_right).mul_right
    (hp.coprime_iff_not_dvd.mpr hd)
  obtain ⟨x,hx,hy⟩ := Nat.chineseRemainder hc a.val 1
  have he : x % 4 = 1 := hy.of_dvd (dvd_mul_right _ _)
  refine ⟨x,hy,?_⟩
  rw [jacobiSym.quadratic_reciprocity_one_mod_four' ho he,
    ZMod.nonsquare_iff_jacobiSym_eq_neg_one,Int.cast_natCast]
  have ht : (x:ZMod p) = a := by
    rw [←ZMod.natCast_mod x p,hx,ZMod.natCast_mod,ZMod.natCast_zmod_val]
  rwa [ht]

private theorem avoid_prime {p k x : ℕ} (hp : p.Prime) (h : symbol k x ≠ 0) :
    ∃ y, Nat.ModEq (4*k) y x ∧ p.Coprime y := by
  by_cases he : p ∣ x
  swap
  · exact ⟨x,rfl,hp.coprime_iff_not_dvd.mpr he⟩
  refine ⟨x+4*k,Nat.add_modEq_right,hp.coprime_iff_not_dvd.mpr fun hh => ?_⟩
  have hd : p ∣ 4*k := (Nat.dvd_add_iff_right he).mpr hh
  have hc : x.Coprime (4*k) := unit_of_nonzero h
  exact hp.ne_one (Nat.eq_one_of_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd he hd))

private theorem symbol_left_mul (a b : ℤ) (x : ℕ) :
    symbol (a*b) x = symbol a x * symbol b x := by
  by_cases ho : Odd x <;> simp [symbol,ho,jacobiSym.mul_left]

private theorem symbol_square {a x : ℕ} (hc : a.Coprime x) (ho : Odd x) :
    symbol (↑(a*a)) x = 1 := by
  rw [symbol,if_pos ho,Nat.cast_mul,←pow_two,jacobiSym.sq_one' (show (a:ℤ).gcd x = 1 from hc),Int.cast_one]

private theorem witness (m : ℕ) (h : ¬IsSquare m) :
    ∃ x : ℕ, x % 4 = 1 ∧ symbol m x = -1 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have hm : m ≠ 1 := by rintro rfl; exact h ⟨1,rfl⟩
    obtain ⟨p,hp,k,hk⟩ := Nat.exists_prime_and_dvd hm
    by_cases hd : p ∣ k
    · obtain ⟨a,ha⟩ := hd
      have he : m = p*p*a := by rw [hk,ha,mul_assoc]
      have hn : ¬IsSquare a := by
        rintro ⟨b,hb⟩
        exact h ⟨p*b,by rw [he,hb];ring⟩
      have hpos : 0 < a := Nat.pos_of_ne_zero (fun h => hn ⟨0,h⟩)
      have hl : a < m := by
        rw [he]
        exact lt_mul_of_one_lt_left hpos (one_lt_mul_of_lt_of_le hp.one_lt hp.one_le)
      obtain ⟨x,hx,hj⟩ := ih a hl hn
      obtain ⟨y,hy,hc⟩ := avoid_prime hp (show symbol a x ≠ 0 by rw [hj];norm_num)
      have hy' : y % 4 = 1 := (show y % 4 = x % 4 from hy.of_dvd (dvd_mul_right _ _)).trans hx
      refine ⟨y,hy',?_⟩
      rw [he,Nat.cast_mul,symbol_left_mul,symbol_square hc (Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_one hy')),
        one_mul,symbol_period (a:=(a:ℤ)) hy,hj]
    obtain ⟨x,hx,hs⟩ := detect_prime hp hd
    have hx' : x % 4 = 1 := hx.of_dvd (dvd_mul_right _ _)
    refine ⟨x,hx',?_⟩
    rw [hk,Nat.cast_mul,symbol_left_mul,symbol_period (a:=(k:ℤ)) hx]
    simp [symbol,Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_one hx'),hs]

theorem positive_witness {m : ℕ} (h : ¬IsSquare m) :
    ∃ x : ℕ, x.Coprime (4*m) ∧ symbol m x = -1 := by
  obtain ⟨x,_,he⟩ := witness m h
  exact ⟨x,unit_of_nonzero (show symbol m x ≠ 0 by rw [he];norm_num),he⟩

theorem negative_witness {m : ℕ} (hm : 0 < m) :
    ∃ x : ℕ, x.Coprime (4*m) ∧ chi m x = -1 := by
  by_cases h : IsSquare m
  · let x := 4*m-1
    have hc : x.Coprime (4*m) := (Nat.coprime_self_sub_left (by omega)).mpr (by simp)
    have hh : x % 4 = 3 := by unfold x;omega
    have ho := Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_three hh)
    obtain ⟨a,ha⟩ := h
    refine ⟨x,hc,?_⟩
    have hk : a.Coprime x := by
      apply Nat.Coprime.of_dvd_left _ hc.symm
      rw [ha]
      exact (dvd_mul_right a a).trans (dvd_mul_left _ _)
    rw [chi,←neg_one_mul,symbol_left_mul,ha,symbol_square hk ho,mul_one,symbol,if_pos ho,
      jacobiSym.at_neg_one ho,ZMod.χ₄_nat_three_mod_four hh,Int.cast_neg,Int.cast_one]
  obtain ⟨x,hx,he⟩ := witness m h
  refine ⟨x,unit_of_nonzero (show symbol m x ≠ 0 by rw [he];norm_num),?_⟩
  have ho := Nat.odd_iff.mpr (Nat.odd_of_mod_four_eq_one hx)
  rw [chi,←neg_one_mul,symbol_left_mul,he,symbol,if_pos ho,
    jacobiSym.at_neg_one ho,ZMod.χ₄_nat_one_mod_four hx,Int.cast_one,one_mul]

end
end ZilberPink.QuadraticSum

/-!
# Complete and incomplete periods

Multiplication by an invertible residue with value −1 permutes
a complete period while reversing its sum.
-/

namespace ZilberPink.QuadraticSum

open Finset
noncomputable section

theorem bounded_period {q : ℕ} (hq : 0 < q) (c : ℕ → ℝ) (h₀ : c 0 = 0)
    (habs : ∀ n, |c n| ≤ 1) (hmul : ∀ m n, c (m*n) = c m * c n)
    (hper : ∀ {x y}, Nat.ModEq q x y → c x = c y) (hneg : ∃ n, n.Coprime q ∧ c n = -1) :
    Bounded c q := by
  obtain ⟨n,hcop,hn⟩ := hneg
  let f : Fin q → Fin q := fun i => ⟨(n*i.val)%q,Nat.mod_lt _ hq⟩
  have hi : Function.Injective f := by
    intro x y h
    have he : Nat.ModEq q (n*x.val) (n*y.val) := congrArg Fin.val h
    have hh := he.cancel_left_of_coprime hcop.symm
    exact Fin.ext (hh.eq_of_lt_of_lt x.isLt y.isLt)
  let e := Equiv.ofBijective f ⟨hi,Finite.surjective_of_injective hi⟩
  have he (i : Fin q) : c (e i).val = -c i.val := by
    rw [hper (show Nat.ModEq q (e i).val (n*i.val) from Nat.mod_mod _ _),hmul,hn,neg_one_mul]
  have hz : ∑ i ∈ range q, c i = 0 := by
    have hh := e.sum_comp (fun i => c i.val)
    simp only [he,sum_neg_distrib,Fin.sum_univ_eq_sum_range] at hh
    linarith only [hh]
  have hN (N : ℕ) : |∑ i ∈ range N, c i| ≤ (q:ℝ) := by
    induction N using Nat.strong_induction_on with
    | h N ih =>
      by_cases hh : N < q
      · calc
          _ ≤ ∑ i ∈ range N, |c i| := abs_sum_le_sum_abs _ _
          _ ≤ ∑ _ ∈ range N, (1:ℝ) := sum_le_sum (fun i _ => habs i)
          _ ≤ (q:ℝ) := by simpa using (Nat.cast_le.mpr hh.le : (N:ℝ) ≤ q)
      obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hh)
      rw [sum_range_add,hz,zero_add]
      have hk (i) : c (q+i) = c i := hper Nat.add_modEq_left
      simp_rw [hk]
      exact ih k (by omega)
  intro N
  have he' : range (N+1) = insert 0 (Icc 1 N) := by
    ext; simp only [mem_range,mem_insert,mem_Icc];omega
  have hh := hN (N+1)
  rwa [he',sum_insert (by simp),h₀,zero_add] at hh

end
end ZilberPink.QuadraticSum

/-!
# Partial sums of the Jacobi characters
-/

namespace ZilberPink.QuadraticSum

noncomputable section

theorem chi_bounded {m : ℕ} (hm : 0 < m) : Bounded (chi m) (4*m) := by
  have hp {x y : ℕ} (h : Nat.ModEq (4*m) x y) : chi m x = chi m y :=
    symbol_period (a:=-(m:ℤ)) (by simpa using h)
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using bounded_period (show 0 < 4*m by positivity) (chi m)
    (by simp [chi,symbol]) (chi_abs_le m) (chi_mul m) hp (negative_witness hm)

theorem chi_product_bounded {m k : ℕ} (hm : 0 < m) (hk : 0 < k) (h : ¬IsSquare (m*k)) :
    Bounded (chi m * chi k) (4*m*k) := by
  have ha (n : ℕ) : |symbol (↑(m*k)) n| ≤ 1 := by
    rcases symbol_cases (↑(m*k)) n with h|h|h <;> rw [h] <;> norm_num
  rw [chi_product,mul_assoc]
  simpa only [Nat.cast_mul,Nat.cast_ofNat] using bounded_period (show 0 < 4*(m*k) by positivity)
    (symbol (↑(m*k))) (by simp [symbol]) ha (symbol_mul _) (symbol_period (a:=↑(m*k))) (positive_witness h)

end
end ZilberPink.QuadraticSum
