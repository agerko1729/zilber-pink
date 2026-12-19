import ZilberPink.FrameTaylorPolynomial

namespace ZilberPink.FrameTaylor

open Set Function Filter
open scoped Topology
noncomputable section


open OrbitDescent.Jet

open ArithmeticFrame (K inc)
variable {f : ℂ → ℂ}

private theorem prefixes {S : Subring ℂ} {N : ℕ} (hN : 0 < N) {p q : Biv}
    (hp : ∀ i j, (N:ℂ) * inc ((p.coeff i).coeff j) ∈ S)
    (hq : ∀ i j, (N:ℂ) * inc ((q.coeff i).coeff j) ∈ S) (hf : AnalyticAt ℂ f 0) (hz : f 0 = 0)
    (he : ∀ᶠ t in 𝓝 0, (N:ℂ)*f t = t * place t (N*f t) p + (N*f t)^2 * place t (N*f t) q)
    (k : ℕ) : Prefix S ((N:ℂ)^2) k f := by
  have hn : (N:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hm : (N:ℂ) ∈ S := natCast_mem _ _
  let u : ℂ → ℂ := fun t => ((N:ℂ)^2)⁻¹*t
  let a : ℂ → ℂ := fun t => N * place t (N*f t) p
  let b : ℂ → ℂ := fun t => N * place t (N*f t) q
  have heq : f =ᶠ[𝓝 0] fun t => u t * a t + (f t*f t)*b t := by
    filter_upwards [he] with t ht
    dsimp only [a,b,u]
    field_simp
    rw [mul_comm (f t) (N:ℂ)]
    linear_combination ht
  induction k with
  | zero => exact ⟨hf,fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ k ih =>
    have hv : Prefix S ((N:ℂ)^2) k (fun t => (N:ℂ)*f t) := (Prefix.const hm).mul ih
    have ht := Prefix.id (n := k) (S.pow_mem hm 2)
    have ha : Prefix S ((N:ℂ)^2) k a := ht.eval hv N p hp
    have hb : Prefix S ((N:ℂ)^2) k b := ht.eval hv N q hq
    have hu : Prefix S ((N:ℂ)^2) (k+1) u := Prefix.linear (by simp [hn])
    have hh := (hu.mul_next ha (mul_zero _)).add ((ih.mul_zero ih hz hz).mul_next hb (by simp [hz]))
    exact ⟨hf,fun j hj => by rw [scaled_congr _ heq];exact hh.mem j hj⟩

/-- Exponential denominator control for a simple algebraic implicit germ
over an algebraic center. The coefficient convention includes the factorial. -/
theorem eisenstein_of_simple_root (p : Biv) (a b : K) (hf : AnalyticAt ℂ f 0) (h₀ : f 0 = inc b)
    (he : ∀ᶠ t in 𝓝 0, place (inc a + t) (f t) p = 0)
    (hd : place (inc a) (inc b) p.derivative ≠ 0) : Eisenstein f := by
  have hp : place (inc a) (inc b) p = 0 := by simpa [h₀] using he.self_of_nhds
  obtain ⟨P,R,h⟩ := equation p a b hp hd
  obtain ⟨L,N,hL,hN,hb,hP,hR⟩ := clear_equation b P R
  have hn : (N:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  let u (t : ℂ) := (N:ℂ)⁻¹ * (f t - inc b)
  have hu : AnalyticAt ℂ u 0 := analyticAt_const.mul (hf.sub analyticAt_const)
  have hz : u 0 = 0 := by simp [u,h₀]
  have hv (t : ℂ) : f t = inc b + N*u t := by simp [u,hn]
  have hy : ∀ᶠ t in 𝓝 0, (N:ℂ)*u t = t * place t (N*u t) P + (N*u t)^2 * place t (N*u t) R :=
    he.mono fun t ht => h t _ (by rw [← hv];exact ht)
  refine ⟨hf,L,N^2,hL,pow_pos hN 2,fun k => ?_⟩
  have hm : (N:ℂ) ∈ integers L := natCast_mem _ _
  have hw : Prefix (integers L) ((N:ℂ)^2) (k+1) (fun t => (N:ℂ)^2 * f t) := by
    have hh (t) : (N:ℂ)^2 * f t = N*(N*inc b) + (N:ℂ)^3*u t := by rw [hv];ring
    rw [funext hh]
    exact (Prefix.const ((integers L).mul_mem hm hb)).add
      ((Prefix.const ((integers L).pow_mem hm 3)).mul (prefixes hN hP hR hu hz hy _))
  have hk := hw.mem k (Nat.lt_succ_self k)
  rw [scaled_const_mul,scaled] at hk
  rw [Nat.cast_pow,pow_succ',mul_assoc]
  exact hk

end
end ZilberPink.FrameTaylor
