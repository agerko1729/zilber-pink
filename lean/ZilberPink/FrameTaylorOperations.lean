import ZilberPink.FrameTaylorPartial
import ZilberPink.FrameTaylorField

namespace ZilberPink.FrameTaylor

open Set Function Filter
open scoped Topology
noncomputable section


open OrbitDescent.Jet

variable {L : FieldOfConstants} {N : ℕ} {f g : ℂ → ℂ}

private theorem uniform (hf : Eisenstein f) (hg : Eisenstein g) :
    ∃ (L : FieldOfConstants) (N : ℕ), NumberField L ∧ 0 < N ∧ IntegralAt L N f ∧ IntegralAt L N g := by
  obtain ⟨L,N,hL,hN,hu⟩ := simultaneous (u := fun i : Bool => cond i f g) (fun i => by cases i <;> assumption)
  exact ⟨L,N,hL,hN,hu true,hu false⟩

theorem IntegralAt.prefix (hf : IntegralAt L N f) (ha : AnalyticAt ℂ f 0) (k M : ℕ) :
    Prefix (integers L) ((M:ℂ)*N) k (fun t => (N:ℂ)*f t) := by
  refine ⟨analyticAt_const.mul ha,fun j _ => ?_⟩
  rw [scaled_const_mul,scaled,mul_pow]
  have hh := (integers L).mul_mem ((integers L).pow_mem (natCast_mem (integers L) M) j) (hf j)
  simpa only [pow_succ',mul_assoc,mul_left_comm (N:ℂ)] using hh

namespace Eisenstein

theorem congr (hf : Eisenstein f) (hg : f =ᶠ[𝓝 0] g) : Eisenstein g := by
  obtain ⟨ha,L,N,hL,hN,h⟩ := hf
  refine ⟨ha.congr hg,L,N,hL,hN,fun j => ?_⟩
  unfold coeff
  rw [← hg.iteratedDeriv_eq j]
  exact h j

theorem const {a : ℂ} (ha : IsAlgebraic ℚ a) : Eisenstein (fun _ => a) := by
  obtain ⟨L,N,hL,hN,h⟩ := finite_constants {a} (by simpa using ha)
  refine ⟨analyticAt_const,L,N,hL,hN,fun j => ?_⟩
  rw [pow_succ',mul_assoc,← scaled,scaled_const]
  by_cases he : j = 0
  · simpa [he] using h a (Finset.mem_singleton_self _)
  simp [he]

theorem add (hf : Eisenstein f) (hg : Eisenstein g) : Eisenstein (fun t => f t + g t) := by
  obtain ⟨L,N,hL,hN,hf',hg'⟩ := uniform hf hg
  refine ⟨hf.1.add hg.1,L,N,hL,hN,fun j => ?_⟩
  unfold coeff
  rw [iteratedDeriv_fun_add hf.1.contDiffAt hg.1.contDiffAt,add_div,mul_add]
  exact (integers L).add_mem (hf' j) (hg' j)

theorem mul (hf : Eisenstein f) (hg : Eisenstein g) : Eisenstein (fun t => f t * g t) := by
  obtain ⟨L,N,hL,hN,hf',hg'⟩ := uniform hf hg
  refine ⟨hf.1.mul hg.1,L,N*N,hL,Nat.mul_pos hN hN,fun j => ?_⟩
  have he : (fun t => ((N:ℂ)*f t) * ((N:ℂ)*g t)) = fun t => ((N:ℂ)*N)*(f t*g t) :=
    funext fun t => mul_mul_mul_comm _ _ _ _
  have hu := (hf'.prefix hf.1 (j+1) N).mul (hg'.prefix hg.1 (j+1) N)
  rw [he] at hu
  have hm := hu.mem j (Nat.lt_succ_self j)
  rw [scaled_const_mul,scaled] at hm
  simpa only [Nat.cast_mul,pow_succ',mul_assoc] using hm

theorem sub (hf : Eisenstein f) (hg : Eisenstein g) : Eisenstein (fun t => f t - g t) := by
  have hm : IsAlgebraic ℚ (-1:ℂ) := by simpa using (isAlgebraic_nat (A := ℂ) (R := ℚ) 1).neg
  simpa [sub_eq_add_neg] using hf.add ((const hm).mul hg)

end Eisenstein
end
end ZilberPink.FrameTaylor
