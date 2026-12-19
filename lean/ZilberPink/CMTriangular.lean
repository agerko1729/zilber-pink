import ZilberPink.CMSubstitution

/-!
# Integral leading coefficients on triangular sheets
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

namespace Delta

open CM

def triangle (a b d : ℕ) (z : ℂ) : ℂ := ((a : ℂ)*z+b) / d

theorem triangle_pos {a d : ℕ} (ha : 0 < a) (b : ℕ) (hd : 0 < d)
    {z : ℂ} (hz : 0 < z.im) : 0 < (triangle a b d z).im := by
  have hh : (0 : ℝ) < (a : ℝ)*z.im / d := div_pos (mul_pos (Nat.cast_pos.mpr ha) hz) (Nat.cast_pos.mpr hd)
  simpa [triangle] using hh

theorem nome_triangle {a d : ℕ} (ha : 0 < a) (b : ℕ) (hd : 0 < d) (z : ℂ) :
    nome (triangle a b d z) = Q d 1 ^ b * Q (a*d) z ^ (a*a) := by
  rw [Q,Q,← Complex.exp_nat_mul,← Complex.exp_nat_mul,← Complex.exp_add,nome,triangle]
  congr 1
  have ha' : (a : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ha.ne'
  have hd' : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  push_cast
  field_simp
  ring

/-- When $N=ad$ is nonsquare the two orders differ. The larger
pole survives with a unit leading coefficient. -/
theorem term_triangle {N a d : ℕ} (hN : 0 < N) (hn : ∀ i : ℕ, i*i ≠ N)
    (b : ℕ) (he : a*d = N) :
    ∃ n c, Term (Q N) n (fun z => J z - J (triangle a b d z)) c ∧ c ≠ 0 ∧ c⁻¹ ∈ O := by
  have hA : 0 < a := Nat.pos_of_ne_zero (fun h => by simp [h] at he; omega)
  have hD : 0 < d := Nat.pos_of_ne_zero (fun h => by simp [h] at he; omega)
  let u := Q d 1 ^ b
  have hu : u ≠ 0 := pow_ne_zero _ (Q_ne _ _)
  have hr : u^(2*d) = 1 := by rw [show u = Q d 1 ^ b from rfl,pow_right_comm,(Q_root hD).pow_eq_one,one_pow]
  have hc := root_integral (by omega : 0 < 2*d) hr
  have hi : u⁻¹ ∈ O := root_integral (by omega : 0 < 2*d) (by rw [inv_pow,hr,inv_one])
  have ht := term_comp hN (mul_pos hA hA) hu hc hi (F := triangle a b d)
    (fun _ hz => triangle_pos hA b hD hz) (by rw [← he]; exact nome_triangle hA b hD)
  have hs := (generator hN).leading
  rcases lt_or_gt_of_ne (hn a) with h | h
  · have hh := hs.sub (ht.raise (Q_limit hN) (Q_ne _) (Nat.mul_lt_mul_of_pos_left h (by decide : 0 < 2)))
    exact ⟨_,1,by simpa only [sub_zero] using hh,one_ne_zero,by simp⟩
  have hh := (hs.raise (Q_limit hN) (Q_ne _) (Nat.mul_lt_mul_of_pos_left h (by decide : 0 < 2))).sub ht
  refine ⟨_,-(u⁻¹^2),by simpa only [zero_sub] using hh,neg_ne_zero.mpr (pow_ne_zero _ (inv_ne_zero hu)),?_⟩
  simpa [inv_pow] using O.neg_mem (O.pow_mem hc 2)

end Delta
end
end ZilberPink.Legendre
