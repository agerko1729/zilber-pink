import ZilberPink.CMUnitInvariant
import ZilberPink.CMParameter
import ZilberPink.CMGenerator

/-!
# The leading term after a root of unity and a power substitution
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

namespace Delta

open CM

variable {N k : ℕ} {u : ℂ} {F : ℂ → ℂ}

theorem term_comp (hN : 0 < N) (hk : 0 < k) (hu : u ≠ 0) (ha : u ∈ O) (hb : u⁻¹ ∈ O)
    (hi : ∀ z : ℂ, 0 < z.im → 0 < (F z).im)
    (he : ∀ z, nome (F z) = u * Q N z ^ k) :
    Term (Q N) (2*k) (fun z => J (F z)) (u⁻¹ ^ 2) := by
  let v := fun z => u * Q N z ^ k
  have hv : Tendsto v cusp (𝓝 0) := by simpa [v,zero_pow hk.ne'] using ((Q_limit hN).pow k).const_mul u
  have hn (z) : v z ≠ 0 := mul_ne_zero hu (pow_ne_zero _ (Q_ne N z))
  have hs : Expansion cusp (Q N) v :=
    (Expansion.const ha).mul ((Expansion.parameter (Q_limit hN) (.of_forall (Q_ne N))).pow k)
  have hx := numerator_series hv hn (Q_ne N) hs
  have ht := (numerator_limit hv).const_mul (u⁻¹ ^ 2)
  rw [mul_one] at ht
  refine Term.of_eq ((Expansion.const (O.pow_mem hb 2)).mul hx) ht ?_
  filter_upwards [cusp_pos] with z hz
  have hh := cleared_J (hi z hz)
  rw [he] at hh
  change u⁻¹ ^ 2 * numerator (u * Q N z ^ k) = Q N z ^ (2*k) * J (F z)
  rw [← hh,Nat.mul_comm 2 k,pow_mul]
  field_simp

theorem Q_pow (hN : 0 < N) (z : ℂ) : Q N z ^ N = nome z := by
  rw [Q,← Complex.exp_nat_mul,nome]
  congr 1
  have hn : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  push_cast
  field_simp

theorem generator (hN : 0 < N) : Generator (Q N) (2*N) J := by
  refine ⟨by omega,Q_limit hN,Q_ne N,modular_J,?_,fun h ht ha => Q_orders hN h ht ha⟩
  have h := term_comp (F := id) hN hN (u := 1) one_ne_zero O.one_mem (by simp)
    (fun _ hz => hz) (fun z => by simp only [id_eq,one_mul,Q_pow hN])
  simpa only [id_eq,inv_one,one_pow] using h

end Delta
end
end ZilberPink.Legendre
