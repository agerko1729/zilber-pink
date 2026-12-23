import ZilberPink.LegendreAbsoluteMatch
import ZilberPink.LegendreAutLinear

/-!
# Absolute Hodge endomorphisms of the elliptic variation
-/

/-!
## Rationality of the tensor square of a conjugate elliptic homomorphism
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

open Coordinates UpperCharts

open PlaneGraph
namespace Absolute

def Rational (T : Mat 2) : Prop := ∀ i j, ∃ q : ℚ, (q:ℂ) = T i j

variable {T U : Mat 2} {x y : ℂ}

theorem Rational.trace (h : Rational T) : ∃ q : ℚ, (q:ℂ) = T.trace := by
  choose a ha using h
  exact ⟨a 0 0 + a 1 1,by rw [Rat.cast_add,ha,ha,Matrix.trace_fin_two]⟩

theorem Rational.det (h : Rational T) : ∃ q : ℚ, (q:ℂ) = T.det := by
  choose a ha using h
  exact ⟨a 0 0 * a 1 1 - a 0 1 * a 1 0,by simp only [Rat.cast_sub,Rat.cast_mul,ha,Matrix.det_fin_two]⟩

theorem Rational.one : Rational 1 := by
  intro i j
  exact ⟨if i=j then 1 else 0,by rw [Matrix.one_apply]; split_ifs <;> simp⟩

theorem Rational.add (h : Rational T) (k : Rational U) : Rational (T+U) := by
  intro i j
  obtain ⟨a,ha⟩ := h i j
  obtain ⟨b,hb⟩ := k i j
  exact ⟨a+b,by rw [Rat.cast_add,ha,hb,Matrix.add_apply]⟩

theorem Rational.sub (h : Rational T) (k : Rational U) : Rational (T-U) := by
  intro i j
  obtain ⟨a,ha⟩ := h i j
  obtain ⟨b,hb⟩ := k i j
  exact ⟨a-b,by rw [Rat.cast_sub,ha,hb,Matrix.sub_apply]⟩

theorem positive (h : x ∉ twice) : 0 < (slope x).im := (Patch.pick x).positive_value (mem_pick h)

theorem hom (σ : ℂ ≃+* ℂ) (hx : x ∉ twice) (hy : y ∉ twice) (ht : Rational T)
    (h : Matches T (slope x) (slope y)) :
    Matches (twist σ x y T) (slope (σ x)) (slope (σ y)) ∧
      ∃ (e : RationalChange 2) (c : ℂ) (q : ℚ), twist σ x y T = c • e.l ∧ c^2 = q := by
  obtain rfl | ⟨g,rfl⟩ := h.zero_or_iso (positive hx).ne' (positive hy).ne' ht
  · refine ⟨by simp [twist,deRhamMap,Matches],1,0,0,by simp [twist,deRhamMap],by simp⟩
  obtain ⟨hk,e,c,he⟩ := projective σ hx hy g h
  obtain ⟨a,ha⟩ := ht.det
  obtain ⟨b,hb⟩ := (show Rational e.l from e.l_rat).det
  refine ⟨hk,e,c,a/b,he,?_⟩
  have hd := congrArg Matrix.det he
  rw [det_twist σ hx hy,Matrix.det_smul,Fintype.card_fin,← ha,map_ratCast] at hd
  rw [Rat.cast_div,hb]
  exact (eq_div_iff e.det_left_ne_zero).mpr hd.symm

theorem square (σ : ℂ ≃+* ℂ) (hx : x ∉ twice) (hy : y ∉ twice) (ht : Rational T)
    (h : Matches T (slope x) (slope y)) (i j k l : Fin 2) :
    ∃ q : ℚ, (q:ℂ) = twist σ x y T i j * twist σ x y T k l := by
  obtain ⟨_,e,c,q,he,hq⟩ := hom σ hx hy ht h
  obtain ⟨a,ha⟩ := e.l_rat i j
  obtain ⟨b,hb⟩ := e.l_rat k l
  refine ⟨q*a*b,?_⟩
  rw [Rat.cast_mul,Rat.cast_mul,ha,hb,← hq,he]
  simp only [Matrix.smul_apply,smul_eq_mul]
  ring

end Absolute
end
end ZilberPink.Legendre

/-! ## Application to endomorphisms -/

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
