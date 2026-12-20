import ZilberPink.SpinJetNeutral

/-! Removing the scalar trace from a projective difference gives an ordinary difference. -/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Coordinates Set Function Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

namespace Pin

variable {D : ℂ → Mat 3} {R : RationalChange 3} {t s x y : ℂ}

def scalar (D : ℂ → Mat 3) (t : ℂ) := (D t).trace / 3

def clean (D : ℂ → Mat 3) (t : ℂ) := D t - scalar D t • (1 : Mat 3)

theorem delta_clean (D : ℂ → Mat 3) (R : Mat 3) (t s : ℂ) :
    deltaAction (clean D) R t s = deltaAction D R t s - (scalar D s - scalar D t) • R := by
  simp only [deltaAction,clean,sub_mul,mul_sub,Matrix.smul_mul,Matrix.mul_smul,one_mul,mul_one,sub_smul]
  abel

private theorem trace_delta (D : ℂ → Mat 3) (R : RationalChange 3) (t s : ℂ) :
    (R.v * deltaAction D R.l t s).trace = (D s).trace - (D t).trace := by
  rw [deltaAction,mul_sub,trace_sub,←mul_assoc R.v R.l,R.vl,one_mul,
    trace_mul_comm R.v,mul_assoc,R.lv,mul_one]

theorem clean_eq (h : ∃ c : ℂ, deltaAction D R.l t s - deltaAction D R.l x y = c • R.l) :
    deltaAction (clean D) R.l t s = deltaAction (clean D) R.l x y := by
  obtain ⟨c,h⟩ := h
  have ht := congrArg (fun T : Mat 3 => (R.v * T).trace) h
  dsimp only at ht
  rw [mul_sub,trace_sub,trace_delta,trace_delta,Matrix.mul_smul,R.vl,trace_smul,trace_one,
    Fintype.card_fin,smul_eq_mul] at ht
  have he : c = (scalar D s - scalar D t) - (scalar D y - scalar D x) := by
    unfold scalar
    linear_combination -ht / 3
  rw [he,sub_smul] at h
  rw [delta_clean,delta_clean]
  exact sub_eq_sub_iff_sub_eq_sub.mp h

theorem neutral_of_clean {E : Mat 3} (h : deltaAction (clean D) R.l t s = E*R.l-R.l*E) :
    ∃ c : ℂ, deltaAction (fun t => D t - E) R.l t s = c • R.l := by
  refine ⟨scalar D s - scalar D t,?_⟩
  rw [delta_clean] at h
  have he : deltaAction (fun t => D t - E) R.l t s = deltaAction D R.l t s - (E*R.l-R.l*E) := by
    simp only [deltaAction,sub_mul,mul_sub]
    abel
  rw [he,←h,sub_sub_cancel]

end Pin

end
end ZilberPink.Fuchsian.SpinSquare
