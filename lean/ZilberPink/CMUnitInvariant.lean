import ZilberPink.CMInvariant
import ZilberPink.CMUnit

/-!
# Integral expansion of the invariant with its pole cleared
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

namespace Delta

open CM

/-- Value of the normalized function multiplied by the square of the nome. -/
def numerator (q : ℂ) : ℂ :=
  (unit q * unit (-q) - 4096 * q^3 * unit (q^4) * (unit q - unit (-q))) * (unit (q^2))⁻¹^2

theorem cleared_J {z : ℂ} (hz : 0 < z.im) : nome z ^ 2 * J z = numerator (nome z) := by
  have hu : unit (nome z ^ 2) ≠ 0 := by
    have he := disc_ne hz
    rw [disc_eq hz] at he
    exact right_ne_zero_of_mul he
  rw [J,h_eq hz,g_eq hz,g_eq (add_one_pos hz),nome_add_one,neg_sq,numerator]
  field_simp [nome_ne z]
  ring

variable {X : Type} {l : Filter X} {q f : X → ℂ}

theorem numerator_limit (ht : Tendsto f l (𝓝 0)) :
    Tendsto (fun z => numerator (f z)) l (𝓝 1) := by
  have h := unit_limit ht
  have hn := unit_limit (by simpa using ht.neg : Tendsto (fun z => -f z) l (𝓝 0))
  have h2 := unit_limit (by simpa using ht.pow 2 : Tendsto (fun z => f z ^ 2) l (𝓝 0))
  have h4 := unit_limit (by simpa using ht.pow 4 : Tendsto (fun z => f z ^ 4) l (𝓝 0))
  have H := ((h.mul hn).sub ((((ht.pow 3).const_mul 4096).mul h4).mul (h.sub hn))).mul
    ((h2.inv₀ one_ne_zero).pow 2)
  simpa [numerator] using H

theorem numerator_series [l.NeBot] (ht : Tendsto f l (𝓝 0)) (hne : ∀ z, f z ≠ 0)
    (hq : ∀ z, q z ≠ 0) (he : Expansion l q f) : Expansion l q (fun z => numerator (f z)) := by
  have h := unit_series ht (.of_forall hne) (.of_forall hq) he
  have hn := unit_series (by simpa using ht.neg) (.of_forall fun z => neg_ne_zero.mpr (hne z))
    (.of_forall hq) he.neg
  have hp (k : ℕ) (hk : k ≠ 0) : Tendsto (fun z => f z ^ k) l (𝓝 0) := by
    simpa [zero_pow hk] using ht.pow k
  have hpow (k : ℕ) (hk : k ≠ 0) := unit_series (hp k hk)
    (.of_forall fun z => pow_ne_zero k (hne z)) (.of_forall hq) (he.pow k)
  have hi := (hpow 2 (by decide)).inv (unit_limit (hp 2 (by decide))) one_ne_zero (by simp)
  have hc : (4096 : ℂ) ∈ O := O.natCast_mem 4096
  exact ((h.mul hn).sub ((((Expansion.const hc).mul (he.pow 3)).mul (hpow 4 (by decide))).mul
    (h.sub hn))).mul (hi.pow 2)

end Delta
end
end ZilberPink.Legendre
