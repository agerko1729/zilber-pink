import ZilberPink.FrameConjugateTaylor
import ZilberPink.FrameTaylorEquation

namespace ZilberPink.FrameConjugate

open Set Function Filter
open scoped Topology
noncomputable section

open FrameTaylor Polynomial
open ArithmeticFrame (inc)
variable {σ : ℂ ≃+* ℂ} {n : ℕ} {f g : ℂ → ℂ}

def evaluation (σ : ℂ ≃+* ℂ) (t z : ℂ) : Biv →+* ℂ :=
  eval₂RingHom (eval₂RingHom (σ.toRingHom.comp inc) t) z

theorem evaluate_at (σ : ℂ ≃+* ℂ) (t z : ℂ) (p : Biv) :
    evaluation σ (σ t) (σ z) p = σ (place t z p) := by
  have he : evaluation σ (σ t) (σ z) = σ.toRingHom.comp (place t z) := by
    ext <;> simp [place,evaluation]
  exact DFunLike.congr_fun he p

private theorem evaluate_polynomial {R : Type} [CommRing R] (A B : ℂ → R →+* ℂ)
    (he : ∀ a, Related σ n (fun t => A t a) (fun t => B t a)) (h : Related σ n f g)
    (p : Polynomial R) :
    Related σ n (fun t => p.eval₂ (A t) (f t)) (fun t => p.eval₂ (B t) (g t)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [eval₂_add] using hp.add hq
  | monomial k c => simpa only [eval₂_monomial] using (he c).mul (h.pow k)

theorem Related.evaluate (h : Related σ n f g) (p : Biv) :
    Related σ n (fun t => place t (f t) p) (fun t => evaluation σ t (g t) p) := by
  exact evaluate_polynomial (fun t => eval₂RingHom inc t) (fun t => eval₂RingHom (σ.toRingHom.comp inc) t)
    (fun u => evaluate_polynomial (fun _ => inc) (fun _ => σ.toRingHom.comp inc)
      (fun a => Related.const (inc a)) Related.id u) h p

/-- The recurrence for an implicit simple root is triangular. No
continuity of the field automorphism is used. -/
theorem recurrence (p q : Biv) (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (hf₀ : f 0 = 0) (hg₀ : g 0 = 0)
    (he : ∀ᶠ t in 𝓝 0, f t = t * place t (f t) p + (f t)^2 * place t (f t) q)
    (he' : ∀ᶠ t in 𝓝 0, g t = t * evaluation σ t (g t) p + (g t)^2 * evaluation σ t (g t) q)
    (n : ℕ) : Related σ n f g := by
  induction n with
  | zero => exact ⟨hf,hg,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    have h₁ := Related.id.mul_next (ih.evaluate p) rfl
    have h₂ := (ih.square hf₀ hg₀).mul_next (ih.evaluate q) (by simp [hf₀])
    refine (h₁.add h₂).congr ?_ ?_
    · filter_upwards [he] with t ht
      simpa only [pow_two] using ht.symm
    · filter_upwards [he'] with t ht
      simpa only [pow_two] using ht.symm

end
end ZilberPink.FrameConjugate
