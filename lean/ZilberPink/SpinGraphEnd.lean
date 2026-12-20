import ZilberPink.SpinSquareConic
import ZilberPink.ENVariation
import ZilberPink.UpperCharts

/-!
# The split conic as the highest line in traceless elliptic endomorphisms
-/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Coordinates Set Function
noncomputable section

def axis (τ : ℂ) : Vec 3 := ![τ^2,τ,1]

def pencil {R : Type} [Ring R] (v : Fin 3 → R) : Square 2 R := !![-v 1,v 0;-v 2,v 1]

def incidence (τ : ℂ) (v : Vec 3) := v 0 - 2*τ*v 1 + τ^2*v 2

theorem axis_ne (τ : ℂ) : axis τ ≠ 0 := fun h => one_ne_zero (congrFun h 2 : (1:ℂ) = 0)

theorem Conic.axis {v : Vec 3} (h : Conic v) : v = v 2 • axis (v 1 / v 2) := by
  funext i
  fin_cases i
  · change v 0 = v 2 * (v 1 / v 2)^2
    field_simp [h.2.1]
    exact sub_eq_zero.mp h.1
  · exact (mul_div_cancel₀ _ h.2.1).symm
  simp [SpinSquare.axis]

theorem lies_on_axis {τ : ℂ} {v : Vec 3} (h : incidence τ v = 0) (hv : quad v = 0) :
    v = v 2 • axis τ := by
  unfold quad at hv
  unfold incidence at h
  have hm : v 1 = τ*v 2 := sub_eq_zero.mp (sq_eq_zero_iff.mp (show (v 1-τ*v 2)^2 = 0 by
    linear_combination v 2*h - hv))
  rw [hm] at h
  funext i
  fin_cases i
  · change v 0 = v 2 * τ^2
    linear_combination h
  · exact hm.trans (mul_comm _ _)
  simp [axis]

variable {τ : ℂ} {v : Vec 3}

theorem pencil_zero (h : incidence τ v = 0) {u : Vec 2} (hu : u 0 = τ*u 1) :
    (pencil v).mulVec u 0 = τ * (pencil v).mulVec u 1 := by
  simp [pencil,mulVec,dotProduct,Fin.sum_univ_two,hu]
  unfold incidence at h
  linear_combination u 1*h

theorem pencil_top (h : v = v 2 • axis τ) (u : Vec 2) :
    (pencil v).mulVec u 0 = τ * (pencil v).mulVec u 1 ∧ (u 0 = τ*u 1 → (pencil v).mulVec u = 0) := by
  rw [h]
  constructor
  · simp [pencil,axis,mulVec,dotProduct,Fin.sum_univ_two];ring
  intro hu
  funext i
  fin_cases i <;> simp [pencil,axis,mulVec,dotProduct,Fin.sum_univ_two,hu] <;> ring

open UpperCharts

theorem pencil_step (ht : 0 < τ.im) {p : ℤ} (hp : p ≤ 1)
    (h₀ : 0 ≤ p → incidence τ v = 0) (h₁ : p = 1 → quad v = 0) :
    EndHodge.pack (pencil v) ∈ step (EndHodge.label label) (EndHodge.action (splitting τ)) p := by
  have hb := (polarized ht).basis
  rw [EndHodge.step_iff hb,EndHodge.unpack_pack]
  intro k u hu
  by_cases hk : 1 < k
  · rw [step_high _ hk,mem_singleton_iff] at hu
    rw [hu,mulVec_zero]
    exact zero_in_columnSpace _ _
  by_cases hs : k+p ≤ 0
  · rw [step_full hb hs]
    exact mem_univ _
  by_cases h : p = 0
  · have he : k = 1 := by omega
    rw [he] at hu
    rw [he,h,add_zero]
    exact (step_one ..).mpr (pencil_zero (h₀ (by omega)) ((step_one ..).mp hu))
  have hm := pencil_top (lies_on_axis (h₀ (by omega)) (h₁ (by omega))) u
  by_cases hq : k = 1
  · rw [hq] at hu
    rw [hm.2 ((step_one ..).mp hu)]
    exact zero_in_columnSpace _ _
  rw [show k+p=1 by omega]
  exact (step_one ..).mpr hm.1

theorem slope_of_pencil (ht : 0 < τ.im)
    (h : EndHodge.pack (pencil v) ∈ step (EndHodge.label label) (EndHodge.action (splitting τ)) 1) :
    v 1 = τ*v 2 := by
  have hb := (polarized ht).basis
  rw [EndHodge.step_iff hb,EndHodge.unpack_pack] at h
  have hu := h 0 (show ![1,0] ∈ step label (splitting τ) 0 by rw [step_full hb le_rfl];exact mem_univ _)
  rw [zero_add] at hu
  have he := (step_one τ (star τ) _).mp hu
  simpa [pencil,mulVec,dotProduct,Fin.sum_univ_two] using he

end
end ZilberPink.Fuchsian.SpinSquare
