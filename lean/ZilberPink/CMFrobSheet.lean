import ZilberPink.CMFrobPole

/-!
# The two types of prime-degree triangular transforms
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

namespace Delta

open CM

variable {p : ℕ} (hp : p.Prime) (ho : Odd p)

def mixed (p : ℕ) (x y : ℂ) : ℂ := (x^p-y)*(x-y^p)

private theorem scale_pos (hp : 0 < p) {z : ℂ} (hz : 0 < z.im) : 0 < ((p : ℂ)*z).im := by
  simpa using mul_pos (show (0 : ℝ) < p from Nat.cast_pos.mpr hp) hz

include hp ho

theorem scale_error : Laurent p (fun z => (J z^p-J ((p : ℂ)*z))/p) :=
  laurent_error hp ho hp.pos hp.pos (u := 1) (F := id) (G := fun z => (p : ℂ)*z)
    one_ne_zero O.one_mem (by simp) (fun _ h => h) (fun _ h => scale_pos hp.pos h)
    (fun z => by simp only [id_eq,one_mul,Q_pow hp.pos]) (nome_nat_mul p)

theorem divide_error (b : ℕ) : Laurent p (fun z => (J (triangle 1 b p z)^p-J z)/p) := by
  let u := Q p 1 ^ b
  have hu : u ≠ 0 := pow_ne_zero _ (Q_ne _ _)
  have hr : u^(2*p) = 1 := by rw [show u = Q p 1 ^ b from rfl,pow_right_comm,(Q_root hp.pos).pow_eq_one,one_pow]
  have ha := root_integral (mul_pos (by decide) hp.pos) hr
  have hb : u⁻¹ ∈ O := root_integral (n := 2*p) (mul_pos (by decide) hp.pos) (by rw [inv_pow,hr,inv_one])
  have hh (z : ℂ) : (p : ℂ) * triangle 1 b p z = z+b := by
    simp [triangle,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hp.ne_zero : (p : ℂ) ≠ 0)]
  have hs := laurent_error (F := triangle 1 b p) (G := fun z => z+b) hp ho hp.pos
    (by decide : 0 < 1) hu ha hb (fun _ h => triangle_pos Nat.zero_lt_one b hp.pos h)
    (fun _ h => by simpa using h)
    (fun z => by simpa [u] using nome_triangle Nat.zero_lt_one b hp.pos z)
    (fun z => by rw [← nome_nat_mul,hh])
  exact hs.congr' (cusp_pos.mono fun z hz => by simp only [shift_nat hz b])

end Delta
end
end ZilberPink.Legendre
