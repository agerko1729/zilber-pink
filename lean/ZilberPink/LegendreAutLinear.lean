import ZilberPink.LegendreMatch
import ZilberPink.UpperChartsBetti

/-!
# A rational linear map between two elliptic filtrations
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates UpperCharts

private theorem linear_real {z a b : ℂ} (hz : z.im ≠ 0) (ha : a.im = 0) (hb : b.im = 0)
    (h : a*z = b) : a = 0 := by
  have he := congrArg Complex.im h
  rw [Complex.mul_im,ha,hb,zero_mul,add_zero] at he
  exact Complex.ext ((mul_eq_zero.mp he).resolve_right hz) ha

theorem Matches.zero_or_iso {x y : ℂ} {T : Mat 2} (h : Matches T x y) (hx : x.im ≠ 0) (hy : y.im ≠ 0)
    (ht : ∀ i j, ∃ q : ℚ, (q:ℂ) = T i j) : T = 0 ∨ ∃ e : RationalChange 2, e.l = T := by
  choose t he using ht
  have hr (i j) : (T i j).im = 0 := by rw [← he]; simp
  by_cases hd : T.det = 0
  · left
    have hu : T 1 0*x+T 1 1 = 0 := by
      by_contra hn
      have hh (j : Fin 2) : (T 0 j - y*T 1 j)*(T 1 0*x+T 1 1) = 0 := by
        rw [Matrix.det_fin_two] at hd
        unfold Matches at h
        fin_cases j
        · change (T 0 0 - y*T 1 0)*(T 1 0*x+T 1 1) = 0
          linear_combination T 1 0*h + hd
        · change (T 0 1 - y*T 1 1)*(T 1 0*x+T 1 1) = 0
          linear_combination T 1 1*h - x*hd
      have hv (j : Fin 2) : T 1 j = 0 := by
        apply linear_real hy (hr 1 j) (hr 0 j)
        rw [mul_comm]
        exact (sub_eq_zero.mp ((mul_eq_zero.mp (hh j)).resolve_right hn)).symm
      simp [hv] at hn
    have hv (i : Fin 2) : T i 0*x+T i 1 = 0 := by
      fin_cases i
      · exact h.trans (by rw [hu,mul_zero])
      · exact hu
    ext i j
    have hn := linear_real hx (hr i 0) (show (- T i 1).im = 0 by simp [hr]) (eq_neg_of_add_eq_zero_left (hv i))
    fin_cases j
    · exact hn
    · simpa [hn] using hv i
  right
  let A : Matrix (Fin 2) (Fin 2) ℚ := t
  let f := Rat.castHom ℂ
  have hm : f.mapMatrix A = T := by ext i j; exact he i j
  have ha : IsUnit A.det := isUnit_iff_ne_zero.mpr (fun h => hd (by rw [← hm,← RingHom.map_det,h,map_zero]))
  let e : RationalChange 2 := ⟨A.map f,(A⁻¹).map f,by rw [← Matrix.map_mul,Matrix.mul_nonsing_inv _ ha]; simp,
    by rw [← Matrix.map_mul,Matrix.nonsing_inv_mul _ ha]; simp,
    fun i j => ⟨A i j,rfl⟩,fun i j => ⟨(A⁻¹) i j,rfl⟩⟩
  exact ⟨e,hm⟩

end
end ZilberPink.Legendre
