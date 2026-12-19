import ZilberPink.CMFrobInvariant
import ZilberPink.CMLaurent
import ZilberPink.CMTriangular

/-!
# Divisibility after clearing a pole on a Hecke sheet
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

namespace Delta

open CM

variable {p N k : ℕ} {u : ℂ} {F G : ℂ → ℂ}

theorem laurent_error (hp : p.Prime) (ho : Odd p) (hN : 0 < N) (hk : 0 < k)
    (hu : u ≠ 0) (ha : u ∈ O) (hb : u⁻¹ ∈ O)
    (hi : ∀ z : ℂ, 0 < z.im → 0 < (F z).im) (hj : ∀ z : ℂ, 0 < z.im → 0 < (G z).im)
    (he : ∀ z, nome (F z) = u * Q N z ^ k) (hg : ∀ z, nome (G z) = nome (F z) ^ p) :
    Laurent N (fun z => (J (F z) ^ p - J (G z)) / p) := by
  let v := fun z => u * Q N z ^ k
  have hv : Tendsto v cusp (𝓝 0) := by simpa [v,zero_pow hk.ne'] using ((Q_limit hN).pow k).const_mul u
  have hn (z) : v z ≠ 0 := mul_ne_zero hu (pow_ne_zero _ (Q_ne N z))
  have hs : Expansion cusp (Q N) v :=
    (Expansion.const ha).mul ((Expansion.parameter (Q_limit hN) (.of_forall (Q_ne N))).pow k)
  have ht := (numerator_frob hp ho (Q_limit hN) (.of_forall (Q_ne N)) hs hv (.of_forall hn)).err
  refine ⟨k*2*p,((Expansion.const (O.pow_mem (O.pow_mem hb 2) p)).mul ht).congr' ?_⟩
  filter_upwards [cusp_pos] with z hz
  have hh := cleared_J (hi z hz)
  have hl := cleared_J (hj z hz)
  rw [he] at hh
  rw [hg,he] at hl
  dsimp only [error,v,cleared]
  rw [← hh,← hl,pow_right_comm _ p 2]
  simp only [pow_mul,mul_pow,inv_pow]
  have hc : (u^2)^p ≠ 0 := pow_ne_zero _ (pow_ne_zero _ hu)
  field_simp

theorem nome_nat_mul (p : ℕ) (z : ℂ) : nome ((p : ℂ)*z) = nome z ^ p := by
  unfold nome
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

theorem shift_nat {z : ℂ} (hz : 0 < z.im) (b : ℕ) : J (z+b) = J z := by
  induction b with
  | zero => simp
  | succ b ih => rw [Nat.cast_succ,← add_assoc,modular_J.shift _ (by simpa using hz),ih]

end Delta
end
end ZilberPink.Legendre
