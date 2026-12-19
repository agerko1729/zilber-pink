import ZilberPink.LegendreAbsoluteSquare

/-!
# Absolute Hodge endomorphisms of the elliptic variation
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates UpperCharts

open PlaneGraph
namespace Absolute

variable (σ : ℂ ≃+* ℂ) {x : ℂ} (hx : x ∉ twice) {T : Mat 2} (ht : Rational T)
    (h : Matches T (slope x) (slope x))

include hx ht h in
private theorem of_trace (hn : T.trace ≠ 0) : Rational (twist σ x x T) := by
  obtain ⟨_,e,c,_,he,_⟩ := hom σ hx hx ht h
  obtain ⟨a,ha⟩ := ht.trace
  obtain ⟨b,hb⟩ := (show Rational e.l from e.l_rat).trace
  have hd := congrArg Matrix.trace he
  rw [trace_twist σ hx,Matrix.trace_smul,smul_eq_mul,← ha,map_ratCast] at hd
  have hn' : e.l.trace ≠ 0 := fun he => hn (ha.symm.trans (by rw [hd,he,mul_zero]))
  have hc : ((a/b:ℚ):ℂ) = c := by
    rw [Rat.cast_div,hb,hd,mul_div_cancel_right₀ _ hn']
  intro i j
  obtain ⟨q,hq⟩ := e.l_rat i j
  exact ⟨(a/b)*q,by rw [Rat.cast_mul,hc,hq,he,Matrix.smul_apply,smul_eq_mul]⟩

include hx ht h in
theorem endomorphism : Rational (twist σ x x T) ∧ Matches (twist σ x x T) (slope (σ x)) (slope (σ x)) := by
  refine ⟨?_,(hom σ hx hx ht h).1⟩
  by_cases hn : T.trace = 0
  swap
  · exact of_trace σ hx ht h hn
  have hh : Matches (T+1) (slope x) (slope x) := by
    simp only [Matches,Matrix.add_apply] at *
    simp
    linear_combination h
  have hd : (T+1).trace ≠ 0 := by rw [Matrix.trace_add,hn,zero_add]; simp
  have hr := of_trace σ hx (ht.add Rational.one) hh hd
  rw [twist_add,twist_one σ hx] at hr
  simpa only [add_sub_cancel_right] using hr.sub Rational.one

end Absolute
end
end ZilberPink.Legendre
