import ZilberPink.FrameTaylorOperations

namespace ZilberPink.FrameTaylor

open Set Function Filter
open scoped Topology
noncomputable section


open OrbitDescent.Jet

variable {f : ℂ → ℂ}

private theorem inverse_prefix {S : Subring ℂ} {D : ℂ}
    (hf : ∀ n, Prefix S D n f) (h0 : f 0 = 1) (k : ℕ) :
    Prefix S D k (fun z => (f z)⁻¹) := by
  have ha := (hf 0).analytic
  have hn : f 0 ≠ 0 := h0.trans_ne one_ne_zero
  let v := fun z => (f z)⁻¹
  have hv : AnalyticAt ℂ v 0 := ha.inv hn
  have he : v =ᶠ[𝓝 0] fun z => 1 + (1-f z)*v z := by
    filter_upwards [ha.continuousAt.eventually_ne hn] with z hz
    unfold v
    field_simp
    ring
  induction k with
  | zero => exact ⟨hv,fun j hj => (Nat.not_lt_zero j hj).elim⟩
  | succ k ih =>
    have hm : Prefix S D (k+1) (fun z => 1 - f z) := by
      simpa [sub_eq_add_neg] using (Prefix.const S.one_mem).add ((Prefix.const (S.neg_mem S.one_mem)).mul (hf (k+1)))
    have hh := (Prefix.const S.one_mem).add (hm.mul_next ih (by simp [h0]))
    exact ⟨hv,fun j hj => by rw [scaled_congr _ he];exact hh.mem j hj⟩

private theorem inverse_one (hf : Eisenstein f) (h0 : f 0 = 1) : Eisenstein (fun z => (f z)⁻¹) := by
  obtain ⟨ha,L,N,hL,hN,h⟩ := hf
  have ht (n) : Prefix (integers L) ((N:ℂ)^2) n f := by
    refine ⟨ha,fun k _ => ?_⟩
    cases k with
    | zero => simp [h0]
    | succ k =>
      rw [scaled,← pow_mul,show 2*(k+1) = k + (k+1+1) by omega,pow_add,mul_assoc]
      exact (integers L).mul_mem ((integers L).pow_mem (natCast_mem _ _) _) (h _)
  have hv := inverse_prefix ht h0
  refine ⟨(hv 0).analytic,L,N^2,hL,pow_pos hN _,fun k => ?_⟩
  rw [Nat.cast_pow,pow_succ',mul_assoc,← scaled]
  exact (integers L).mul_mem ((integers L).pow_mem (natCast_mem _ _) _) ((hv (k+1)).mem k (by omega))

theorem Eisenstein.value (hf : Eisenstein f) : IsAlgebraic ℚ (f 0) := by
  obtain ⟨L,N,hL,hN,h⟩ := hf.2
  haveI := hL
  have hv : f 0 ∈ L := by simpa [coeff] using h.field hN 0
  obtain ⟨p,hn,hp⟩ := Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (⟨f 0,hv⟩ : L)
  refine ⟨p,hn,?_⟩
  change Polynomial.aeval (L.val ⟨f 0,hv⟩) p = 0
  rw [Polynomial.aeval_algHom_apply,hp,map_zero]

theorem Eisenstein.inv (hf : Eisenstein f) (hn : f 0 ≠ 0) : Eisenstein (fun z => (f z)⁻¹) := by
  have hc := Eisenstein.const hf.value.inv
  have hv := inverse_one (hc.mul hf) (inv_mul_cancel₀ hn)
  simpa [_root_.mul_inv_rev,mul_assoc,hn] using hv.mul hc

end
end ZilberPink.FrameTaylor
