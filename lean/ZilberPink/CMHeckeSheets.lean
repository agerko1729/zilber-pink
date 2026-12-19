import ZilberPink.CMHeckeUnit
import ZilberPink.CMHeckeLaurent
import ZilberPink.CMTriangular

/-!
# Corresponding expansions under a change of root of unity
-/

namespace ZilberPink.Legendre.Delta

open Filter CM
open scoped Topology
noncomputable section

variable {N k : ℕ} {σ : ℂ ≃+* ℂ} {F G : ℂ → ℂ} {u : ℂ}

private theorem clear_sheet (hu : u ≠ 0) (hF : ∀ z : ℂ, 0 < z.im → 0 < (F z).im)
    (he : ∀ z, nome (F z)^2 = (u*Q N z^k)^2) :
    (fun z => u⁻¹^2 * numerator (u*Q N z^k)) =ᶠ[cusp] cleared (Q N) (2*k) (J ∘ F) := by
  filter_upwards [cusp_pos] with z hz
  have hh := cleared_J (hF z hz)
  have hv : numerator (nome (F z)) = numerator (u*Q N z^k) := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (he z) with h | h
    · rw [h]
    rw [h,numerator_neg]
  rw [hv,he] at hh
  rw [← hh,cleared,Function.comp_apply,Nat.mul_comm 2 k,pow_mul]
  field_simp

theorem paired_comp (hN : 0 < N) (hk : 0 < k) (hu : u ≠ 0)
    (hF : ∀ z : ℂ, 0 < z.im → 0 < (F z).im) (hG : ∀ z : ℂ, 0 < z.im → 0 < (G z).im)
    (he : ∀ z, nome (F z)^2 = (u*Q N z^k)^2) (he' : ∀ z, nome (G z)^2 = (σ u*Q N z^k)^2) :
    Paired (Q N) σ (cleared (Q N) (2*k) (J ∘ F)) (cleared (Q N) (2*k) (J ∘ G)) := by
  have hv (v : ℂ) : Tendsto (fun z => v*Q N z^k) cusp (𝓝 0) := by
    simpa [zero_pow hk.ne'] using ((Q_limit hN).pow k).const_mul v
  have hu' := (map_ne_zero σ).mpr hu
  have hn (v : ℂ) (h : v ≠ 0) (z : ℂ) : v*Q N z^k ≠ 0 := mul_ne_zero h (pow_ne_zero _ (Q_ne _ _))
  have hh := (Paired.const (σ := σ) u).mul ((Paired.param (Q_limit hN) (Q_ne N)).pow k)
  have hl := paired_numerator (Q_limit hN) (Q_ne N) hh (hv _) (hv _) (hn _ hu) (hn _ hu')
  have ht := (Paired.const (u⁻¹^2)).mul hl
  rw [map_pow,map_inv₀] at ht
  exact ht.congr' (clear_sheet hu hF he) (clear_sheet hu' hG he')

theorem paired_J (σ : ℂ ≃+* ℂ) (hN : 0 < N) :
    Paired (Q N) σ (cleared (Q N) (2*N) J) (cleared (Q N) (2*N) J) :=
  paired_comp (F := id) (G := id) (u := 1) hN hN one_ne_zero (fun _ h => h) (fun _ h => h)
    (by simp [Q_pow hN]) (by simp [Q_pow hN])

theorem paired_triangle {a b c d : ℕ} (hN : 0 < N) (had : a*d=N)
    (h : σ ((Q d 1^2)^b) = (Q d 1^2)^c) :
    PairedLaurent N σ (J ∘ triangle a b d) (J ∘ triangle a c d) := by
  have ha : 0 < a := Nat.pos_of_ne_zero (left_ne_zero_of_mul (had.symm ▸ hN.ne'))
  have hd : 0 < d := Nat.pos_of_ne_zero (right_ne_zero_of_mul (had.symm ▸ hN.ne'))
  refine ⟨_,paired_comp (u := Q d 1 ^ b) hN (mul_pos ha ha) (pow_ne_zero _ (Q_ne _ _))
    (fun _ hz => triangle_pos ha b hd hz) (fun _ hz => triangle_pos ha c hd hz)
    (fun z => by rw [nome_triangle ha b hd,had]) (fun z => ?_)⟩
  rw [nome_triangle ha c hd,had,mul_pow,mul_pow,← map_pow,pow_right_comm (Q d 1) b 2,
    pow_right_comm (Q d 1) c 2,h]

end
end ZilberPink.Legendre.Delta
