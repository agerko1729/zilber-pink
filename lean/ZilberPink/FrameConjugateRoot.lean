import ZilberPink.FrameConjugatePolynomial

namespace ZilberPink.FrameConjugate

open Set Function Filter
open scoped Topology
noncomputable section

open FrameTaylor
open ArithmeticFrame (K inc)
variable {σ : ℂ ≃+* ℂ} {f g : ℂ → ℂ}

theorem simple_root (a b : K) (p : Biv) (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0)
    (hf₀ : f 0 = inc b) (hg₀ : g 0 = σ (inc b))
    (he : ∀ᶠ t in 𝓝 0, place (inc a+t) (f t) p = 0)
    (he' : ∀ᶠ t in 𝓝 0, evaluation σ (σ (inc a)+t) (g t) p = 0)
    (hd : place (inc a) (inc b) p.derivative ≠ 0) (n : ℕ) : Related σ n f g := by
  have hp : place (inc a) (inc b) p = 0 := by simpa [hf₀] using he.self_of_nhds
  obtain ⟨P,R,h⟩ := equation p a b hp hd
  have h' (t z : ℂ) (hz : evaluation σ (σ (inc a) + t) (σ (inc b) + z) p = 0) :
      z = t * evaluation σ t z P + z^2 * evaluation σ t z R := by
    obtain ⟨t,rfl⟩ := σ.surjective t
    obtain ⟨z,rfl⟩ := σ.surjective z
    rw [← map_add,← map_add,evaluate_at,map_eq_zero] at hz
    rw [evaluate_at,evaluate_at,← map_pow,← map_mul,← map_mul,← map_add]
    exact congrArg σ (h _ _ hz)
  let u := fun t => f t - inc b
  let v := fun t => g t - σ (inc b)
  have hu : ∀ᶠ t in 𝓝 0, u t = t * place t (u t) P + (u t)^2 * place t (u t) R :=
    he.mono fun t ht => h _ _ (by simpa [u] using ht)
  have hv : ∀ᶠ t in 𝓝 0, v t = t * evaluation σ t (v t) P + (v t)^2 * evaluation σ t (v t) R :=
    he'.mono fun t ht => h' _ _ (by simpa [v] using ht)
  have H : Related σ n u v := recurrence P R (hf.sub analyticAt_const) (hg.sub analyticAt_const)
    (by simp [hf₀]) (by simp [hg₀]) hu hv n
  simpa [u,v] using H.add (Related.const (inc b))

end
end ZilberPink.FrameConjugate
