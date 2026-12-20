import ZilberPink.ModularDescentNormalize
import ZilberPink.ModularDescentTrace
import ZilberPink.FlatFormSteps

/-!
# Arithmeticity of the flat system of a nonconstant integral half-plane atlas
-/

namespace ZilberPink.Legendre.ModularDescent

open Filter Set Coordinates Fuchsian Matrix PlaneVariation FlatForm
open scoped Topology MatrixGroups Matrix.Norms.Frobenius
noncomputable section

variable {P : Finset ℂ} {U : UpperCharts (AffineLine.model P)} {A : ℂ → Mat 2}
    {C : Realization U.variation A} {x : ℂ}

private theorem kills_slope (h : Adapted C (fun _ => 1)) (hx : x ∉ P) :
    ∀ᶠ t in 𝓝 x, 0 < (U.value (line P x) (line P t)).im ∧
      C.C (line P x) t 1 0 * U.value (line P x) (line P t) + C.C (line P x) t 1 1 = 0 := by
  let y := line P x
  have hh := h.flat_steps y
  have hd := C.equation_near y
  rw [show AffineLine.coord y = x from coord_line hx] at hh hd
  filter_upwards [hh,hd] with t ht hd
  refine ⟨U.pos y _ ht.1,?_⟩
  let v : Vec 2 := ![U.value y (line P t),1]
  have hu := isUnit_iff_ne_zero.mpr hd.1
  have hm : v ∈ step U.variation.label (C.C y t)⁻¹ 1 := by
    have he := ht.2 1
    simp only [flat,mul_one] at he
    rw [he,U.step_variation]
    simp [v]
  have hv := (mem_step_iff _ _ ((C.C y t).isUnit_nonsing_inv_det hu) 1 v).mp hm 1 (by
    change ¬ (1:ℤ) ≤ 0
    norm_num)
  rw [nonsing_inv_nonsing_inv _ hu] at hv
  simpa [mulVec,dotProduct,Fin.sum_univ_two,v] using hv

private def adj (T : CM.MatZ) : Mat 2 :=
  !![(T 1 1 : ℂ),-(T 0 1 : ℂ);-(T 1 0 : ℂ),(T 0 0 : ℂ)]

private theorem adj_det (T : SL(2,ℤ)) : (adj T).det ≠ 0 := by
  have he : (adj T).det = ((T : CM.MatZ).det : ℂ) := by
    rw [det_fin_two,det_fin_two]
    simp [adj,mul_comm]
  rw [he,T.property,Int.cast_one]
  exact one_ne_zero

private theorem upper_column {T : SL(2,ℤ)} {M : Mat 2} {u w z : ℂ} (hu : 0 < u.im)
    (hm : M 1 0 * u + M 1 1 = 0) (he : CM.frac T u = (Patch.pick w).value z) :
    (M * adj T * PlaneGraph.frame w z) 1 0 = 0 := by
  let i := Patch.pick w
  have hn : CM.row T u 1 ≠ 0 := CM.row_ne (T.property.symm ▸ zero_lt_one) hu
  have hh : CM.row T u 0 = i.value z * CM.row T u 1 := (div_eq_iff hn).mp he
  rw [mul_apply,Fin.sum_univ_two]
  change (M * adj T) 1 0 * (i.value z * i.b z) + (M * adj T) 1 1 * i.b z = 0
  have hk : M 1 1 = -(M 1 0 * u) := eq_neg_of_add_eq_zero_right hm
  simp only [mul_apply,Fin.sum_univ_two,hk]
  unfold CM.row at hh
  simp [adj]
  linear_combination -(M 1 0 * i.b z) * hh

theorem adapted_column (h : Adapted C (fun _ => 1)) (hx : x ∉ P) {T : SL(2,ℤ)} {f : ℂ → ℂ}
    (hf : f 0 ∉ twice)
    (hv : ∀ᶠ t in 𝓝 0, CM.frac T (U.value (line P x) (line P (x+t))) = (Patch.pick (f 0)).value (f t)) :
    ∃ W : ℂ → Mat 2, (∀ᶠ t in 𝓝 x, Infinitesimal.LinearAt A W t) ∧ (W x).det ≠ 0 ∧
      ∀ᶠ t in 𝓝 0, (W (x+t) * normalized f t) 1 0 = 0 := by
  let y := line P x
  let B := PlaneGraph.frame (f 0) (f 0)
  let L := adj T * B
  have hB : B.det ≠ 0 := PlaneGraph.det_frame hf
  have hh := C.equation_near y
  rw [show AffineLine.coord y = x from coord_line hx] at hh
  refine ⟨fun t => C.C y t * L,hh.mono fun t ht => (ht.2.mul_const L).congr_deriv (mul_assoc ..),
    ?_,?_⟩
  · change (C.C y x * (adj T * B)).det ≠ 0
    rw [det_mul,det_mul]
    exact mul_ne_zero hh.self_of_nhds.1 (mul_ne_zero (adj_det T) hB)
  filter_upwards [hv,(FilteredLine.LineJet.translate x).eventually (kills_slope h hx)] with t ht hu
  change (C.C y (x+t) * (adj T * B) * (B⁻¹ * PlaneGraph.frame (f 0) (f t))) 1 0 = 0
  rw [← mul_assoc (C.C y _) (adj T) B,mul_assoc _ B,mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr hB)]
  exact upper_column hu.1 hu.2 ht

theorem exists_witness (h : Adapted C (fun _ => 1)) (hp : ∀ t ∈ P, IsAlgebraic ℚ t)
    (hn : ¬ ∃ c, ∀ y, U.jValue y = c) (hx : x ∉ P) (ha : IsAlgebraic ℚ x)
    (hd : deriv (modularFunction U) x ≠ 0) : Nonempty (ProjectiveWitness A x) := by
  obtain ⟨T,f,hf,hs,hr,hv⟩ := exists_normalized U hp hn hx ha hd
  obtain ⟨W,hW,hd',hu⟩ := adapted_column h hx hf hv
  exact ⟨⟨W,hW,hd',normalized f,initial hf,hs,hr,hu⟩⟩

theorem arithmetic_upper (hp : ∀ t ∈ P, IsAlgebraic ℚ t) (hn : ¬ ∃ c, ∀ x, U.jValue x = c) :
    ArithmeticConnection U.variation := by
  obtain ⟨x,hx,hd⟩ := exists_ordinary U hn
  obtain ⟨A,C,_,ha,hC⟩ := U.variation.exists_regular_realization
  obtain ⟨H⟩ := exists_witness (C:=C) hC hp hn x.property hx hd
  exact H.arithmetic hp C ha hx

end
end ZilberPink.Legendre.ModularDescent
