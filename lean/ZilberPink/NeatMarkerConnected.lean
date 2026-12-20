import ZilberPink.NeatMarkerProjection
import ZilberPink.NeatMarkerGroup

/-!
# Lift the real identity component through an independent elliptic factor

The polarization multiplier gives a continuous choice of the
elliptic block. It is the identity at every isometry.
-/

namespace ZilberPink.Legendre.NeatMarker

open Coordinates UpperCharts HodgeSum
noncomputable section

variable {r : ℕ} {a : Fin r → ℤ} {B : Mat r} {z : ℂ} {Q : Matrix (Fin r) (Fin r) ℚ}

private def dia (c : ℂ) : Mat 2 := !![c,0;0,1]

private theorem dia_one : dia 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [dia]

theorem FreeAxis.real_right (h : FreeAxis (joint a B z)) (hB : Polarized 1 a Q B) (hz : 0 < z.im)
    {A : Mat r} (hA : A ∈ realIdentityGroup (pointGroup 1 a B))
    (hq : ∀ v u, pairing Q (A.mulVec v) (A.mulVec u) = pairing Q v u) :
    block (1 : Mat 2) A ∈ realIdentityGroup (joint a B z) := by
  let H := rational_joint a hB.basis hz
  cases isEmpty_or_nonempty (Fin r)
  · rw [Subsingleton.elim A 1,block_one]
    exact H.one_mem_realIdentityGroup
  let N := Q.map (algebraMap ℚ ℂ)
  obtain ⟨i,j,hij⟩ : ∃ i j, N i j ≠ 0 := by
    by_contra! hn
    have hQ : Q = 0 := by
      ext i j
      exact Rat.cast_eq_zero.mp (hn i j)
    exact hB.nondegenerate (by rw [hQ,Matrix.det_zero ‹Nonempty (Fin r)›])
  let c := fun T : Mat r => (T.transpose * N * T) i j / N i j
  let f := fun T : Mat r => block (dia (c T)) T
  have hc : Continuous c := by unfold c; fun_prop
  have hf : Continuous f := by
    apply continuous_pi
    intro k
    apply continuous_pi
    intro l
    unfold f
    induction k using Fin.addCases <;> induction l using Fin.addCases <;> simp only [block_ll,block_lr,block_rl,block_rr]
    · rename_i k l
      fin_cases k <;> fin_cases l <;> simp [dia] <;> fun_prop
    all_goals fun_prop
  have h₀ : f 1 = 1 := by simp [f,c,hij,dia_one,block_one]
  have h₁ : f A = block 1 A := by
    have he : A.transpose * N * A = N := (pairing_isometry_iff Q Q A).mp hq
    simp [f,c,he,hij,dia_one]
  have ht := JoinedIn.map hA hf
  rw [h₀,h₁] at ht
  refine ht.mono ?_
  rintro _ ⟨T,⟨hg,hr⟩,rfl⟩
  have hN : N.map (starRingEnd ℂ) = N := by ext k l; simp [N]
  have hr' : (starRingEnd ℂ) (c T) = c T := by
    unfold c
    rw [map_div₀]
    change (T.transpose * N * T).map (starRingEnd ℂ) i j / N.map (starRingEnd ℂ) i j = _
    rw [Matrix.map_mul,Matrix.map_mul,Matrix.transpose_map,hr,hN]
  have hr'' : (dia (c T)).map (starRingEnd ℂ) = dia (c T) := by
    ext k l
    fin_cases k <;> fin_cases l <;> simp [dia,hr']
  refine ⟨?_,by unfold f; rw [block_map,hr,hr'']⟩
  obtain ⟨D,hD,hd,he⟩ := lifts hB hz hg
  change T.transpose * N * T = D.det • N at he
  have hdet : c T = D.det := by
    unfold c
    rw [he,Matrix.smul_apply,smul_eq_mul,mul_div_cancel_right₀ _ hij]
  have hu := isUnit_iff_ne_zero.mpr hd
  have hs : (dia (c T) * D⁻¹).det = 1 := by
    rw [Matrix.det_mul,show (dia (c T)).det = c T by simp [dia,Matrix.det_fin_two],hdet,
      ← Matrix.det_mul,Matrix.mul_nonsing_inv D hu,Matrix.det_one]
  have hh := H.mul_mem _ (h.mem H _ hs) _ hD
  rw [block_mul,mul_assoc,Matrix.nonsing_inv_mul D hu,mul_one,one_mul] at hh
  exact hh

end
end ZilberPink.Legendre.NeatMarker
