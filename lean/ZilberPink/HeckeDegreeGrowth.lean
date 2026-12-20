import ZilberPink.CMSubstitution

/-!
# A lower bound for the degree of an equation of a Hecke sheet

If the second degrees are all less than the first pole order, distinct
monomials have distinct pole orders. The top term cannot cancel.
-/

namespace ZilberPink.Legendre.CM.HeckeDegree

open Filter Set MvPolynomial
open scoped Topology
noncomputable section

theorem pole_degree {α : Type*} {l : Filter α} [l.NeBot] {q f g : α → ℂ} {N : ℕ}
    {P : MvPolynomial (Fin 2) ℂ} (hP : P ≠ 0)
    (h : ∀ᶠ t in l, eval ![f t,g t] P = 0)
    (hq : Tendsto q l (𝓝 0))
    (hf : Tendsto (fun t => q t ^ N * f t) l (𝓝 1))
    (hg : Tendsto (fun t => q t * g t) l (𝓝 1)) : N ≤ P.degreeOf 1 := by
  classical
  by_contra! hd
  let k := fun e : Fin 2 →₀ ℕ => N * e 0 + e 1
  have hi (e) (he : e ∈ P.support) : e 1 < N := (monomial_le_degreeOf 1 he).trans_lt hd
  have hk (e) (he : e ∈ P.support) (v) (hv : v ∈ P.support) (heq : k e = k v) : e = v := by
    have he' : e 1 = v 1 := by
      have hm := congrArg (fun n => n % N) heq
      simpa [k,Nat.add_mod,Nat.mod_eq_of_lt (hi e he),Nat.mod_eq_of_lt (hi v hv)] using hm
    have hn : N ≠ 0 := by omega
    have hh : N * e 0 = N * v 0 := add_right_cancel (show N * e 0 + v 1 = N * v 0 + v 1 by simpa [k,he'] using heq)
    ext i
    fin_cases i
    · exact mul_left_cancel₀ hn hh
    · exact he'
  obtain ⟨v,hv,hmax⟩ := Finset.exists_max_image P.support k (support_nonempty.mpr hP)
  have ht (e) (he : e ∈ P.support) :
      Tendsto (fun t => q t ^ k v * (P.coeff e * (f t ^ e 0 * g t ^ e 1))) l
        (𝓝 (if e = v then P.coeff e else 0)) := by
    have hh := (((hq.pow (k v - k e)).mul (hf.pow (e 0))).mul (hg.pow (e 1))).const_mul (P.coeff e)
    have heq (t : α) : q t ^ k v * (P.coeff e * (f t ^ e 0 * g t ^ e 1)) =
        P.coeff e * (q t ^ (k v - k e) * (q t ^ N * f t) ^ e 0 * (q t * g t) ^ e 1) := by
      conv_lhs => rw [← Nat.sub_add_cancel (hmax e he),pow_add]
      simp only [k,pow_add,pow_mul,mul_pow]
      ring
    simp_rw [heq]
    by_cases hx : e = v
    · simpa [hx] using hh
    have hn : k v - k e ≠ 0 := Nat.sub_ne_zero_of_lt (lt_of_le_of_ne (hmax e he) (mt (hk e he v hv) hx))
    simpa [hx,zero_pow hn] using hh
  have hs : Tendsto (fun t => q t ^ k v * eval ![f t,g t] P) l (𝓝 (P.coeff v)) := by
    simpa [eval_eq',Fin.prod_univ_two,Finset.mul_sum,hv] using tendsto_finsetSum P.support ht
  have hz : Tendsto (fun t => q t ^ k v * eval ![f t,g t] P) l (𝓝 0) :=
    tendsto_const_nhds.congr' (h.mono fun _ he => by simp only [he,mul_zero])
  exact mem_support_iff.mp hv (tendsto_nhds_unique hs hz)

def sheet (N : ℕ) (t : ℂ) : Fin 2 → ℂ := ![Delta.J ((N:ℂ)*t)+768, Delta.J t+768]

theorem d_pos {N : ℕ} (hN : 0 < N) {z : ℂ} (hz : 0 < z.im) : 0 < ((N:ℂ)*z).im := by
  simpa using mul_pos (show (0:ℝ) < N by exact_mod_cast hN) hz

private theorem d_limit {N : ℕ} (hN : 0 < N) :
    Tendsto (fun z : ℂ => (Q 1 z ^ 2) ^ N * (Delta.J ((N:ℂ)*z) + 768)) cusp (𝓝 1) := by
  have he (z : ℂ) : Delta.nome ((N:ℂ)*z) = 1 * Q 1 z ^ N := by
    rw [Delta.nome,Q,one_mul,← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have ht := (Delta.term_comp (N:=1) (by decide) hN (u:=1) one_ne_zero O.one_mem (by simp)
    (fun _ hz => d_pos hN hz) he).limit
  have hu := ((Q_limit (N:=1) (by decide)).pow (2*N)).mul_const (768 : ℂ)
  simpa [cleared,zero_pow (show 2*N ≠ 0 by omega),mul_add,pow_mul] using ht.add hu

theorem degree_of_sheet {N : ℕ} (hN : 0 < N) {P : MvPolynomial (Fin 2) ℂ} (hp : P ≠ 0)
    (h : ∀ t : ℂ, 0 < t.im → eval (sheet N t) P = 0) : N ≤ P.degreeOf 1 := by
  apply pole_degree hp (cusp_pos.mono h) (q:=fun z => Q 1 z ^ 2)
  · simpa using (Q_limit (N:=1) (by decide)).pow 2
  · exact d_limit hN
  simpa using d_limit (by decide : 0 < 1)

end
end ZilberPink.Legendre.CM.HeckeDegree
