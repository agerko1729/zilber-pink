import ZilberPink.PlaneBundleColumns
import ZilberPink.PlaneBundleDivide

/-!
# Removing a determinant zero by successive column divisions
-/

namespace ZilberPink.Coordinates.PlaneBundle.Atlas.RegularMatrix

open Function Set Filter
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {r : ℕ} {A : Atlas r} {F : ℂ → Mat r} {z : ℂ}

theorem update_mulVec (B : Mat r) (j : Fin r) (v : Vec r) :
    (B.updateCol j (B.mulVec v)).det = v j * B.det := by
  have he : B.mulVec v = fun k => ∑ i, v i • B k i := by
    funext k
    simp only [Matrix.mulVec,dotProduct,smul_eq_mul,mul_comm]
  rw [he,Matrix.det_updateCol_sum,smul_eq_mul]

theorem remove_factor (h : A.RegularMatrix F) (hz : (F z).det = 0) :
    ∃ (G : ℂ → Mat r) (c : ℂ), A.RegularMatrix G ∧ c ≠ 0 ∧
      ∀ t, (t-z) * (G t).det = c * (F t).det := by
  obtain ⟨v,hv,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hv
  obtain ⟨s,hs,ht⟩ := (h.combine v).divide he
  refine ⟨fun t => (F t).updateCol j (s t),v j,h.update hs j,hj,fun t => ?_⟩
  change (t-z) * ((F t).updateCol j (s t)).det = _
  rw [← Matrix.det_updateCol_smul,ht,update_mulVec]

theorem remove_zero {i : A.ι} (hi : z ∈ A.U i) (n : ℕ) (h : A.RegularMatrix F)
    {b : ℂ → ℂ} (hb : AnalyticAt ℂ b z) (hn : b z ≠ 0)
    (he : ∀ᶠ t in 𝓝 z, A.localDet F i t = (t-z)^n * b t) :
    ∃ G : ℂ → Mat r, A.RegularMatrix G ∧ (G z).det ≠ 0 ∧ ∀ t, (F t).det ≠ 0 → (G t).det ≠ 0 := by
  induction n generalizing F b with
  | zero =>
    refine ⟨F,h,(A.localDet_ne_iff F hi).mp ?_,fun _ ht => ht⟩
    rwa [he.self_of_nhds,pow_zero,one_mul]
  | succ n ih =>
    have hz : (F z).det = 0 := not_ne_iff.mp fun ht => (A.localDet_ne_iff F hi).mpr ht (by
      rw [he.self_of_nhds,sub_self,zero_pow (Nat.succ_ne_zero _),zero_mul])
    obtain ⟨G,c,hG,hc,hg⟩ := h.remove_factor hz
    have hm (t : ℂ) : (t-z) * A.localDet G i t = c * A.localDet F i t := by
      simp only [localDet,Matrix.det_mul]
      rw [mul_left_comm (t-z),hg,mul_left_comm]
    let a := fun t => c * b t
    have ha : AnalyticAt ℂ a z := analyticAt_const.mul hb
    have hh : ∀ᶠ t in 𝓝 z, A.localDet G i t = (t-z)^n * a t := by
      apply ((hG.det hi).frequently_eq_iff_eventually_eq (((analyticAt_id.sub analyticAt_const).pow n).mul ha)).mp
      apply Eventually.frequently
      filter_upwards [he.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht ht'
      apply mul_left_cancel₀ (sub_ne_zero.mpr (show t ≠ z from ht'))
      rw [hm,ht,pow_succ]
      change _ = (t-z) * ((t-z)^n * (c * b t))
      ring
    obtain ⟨H,hH,hz',h'⟩ := ih hG ha (mul_ne_zero hc hn) hh
    exact ⟨H,hH,hz',fun t ht => h' t (right_ne_zero_of_mul ((hg t).symm ▸ mul_ne_zero hc ht))⟩

end
end ZilberPink.Coordinates.PlaneBundle.Atlas.RegularMatrix
