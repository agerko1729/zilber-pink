import ZilberPink.LegendreAbsoluteMatch
import ZilberPink.LegendreAutLinear

/-!
# Rationality of the tensor square of a conjugate elliptic homomorphism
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
