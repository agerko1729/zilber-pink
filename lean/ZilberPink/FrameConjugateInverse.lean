import ZilberPink.FrameConjugateTaylor

namespace ZilberPink.FrameConjugate

open Set Function Filter
open scoped Topology
noncomputable section

open FrameTaylor
variable {σ : ℂ ≃+* ℂ} {f g : ℂ → ℂ}

theorem inverse (h : ∀ d, Related σ d f g) (hf : f 0 ≠ 0) (d : ℕ) :
    Related σ d (fun t => (f t)⁻¹) (fun t => (g t)⁻¹) := by
  have he : g 0 = σ (f 0) := by simpa using (h 1).eq 0 (by decide)
  have hg : g 0 ≠ 0 := he.trans_ne ((map_ne_zero σ).mpr hf)
  have ha := (h 0).first
  have hb := (h 0).second
  induction d with
  | zero => exact ⟨ha.inv hf,hb.inv hg,fun j hj => (Nat.not_lt_zero _ hj).elim⟩
  | succ d ih =>
    have hu : Related σ (d+1) (fun _ => (f 0)⁻¹) (fun _ => (g 0)⁻¹) := by
      simpa [he] using (Related.const (σ := σ) (n := d+1) (f 0)⁻¹)
    have hv := (Related.const (σ := σ) 1).sub (hu.mul (h (d+1)))
    refine (hu.add (hv.mul_next ih (by simp [hf]))).congr ?_ ?_
    · filter_upwards [ha.continuousAt.eventually_ne hf] with t ht
      rw [sub_mul,one_mul,mul_assoc,mul_inv_cancel₀ ht,mul_one]
      abel
    filter_upwards [hb.continuousAt.eventually_ne hg] with t ht
    rw [map_one,sub_mul,one_mul,mul_assoc,mul_inv_cancel₀ ht,mul_one]
    abel

end
end ZilberPink.FrameConjugate
