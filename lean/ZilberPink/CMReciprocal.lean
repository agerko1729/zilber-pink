import ZilberPink.CMReciprocalBound
import ZilberPink.LegendreDeltaIntegral

/-!
# Finiteness on translated reciprocal curves in the plane of singular moduli
-/

namespace ZilberPink.Legendre

open Function Set Filter
open scoped Topology
noncomputable section

/-- The translation parameters are exceptional. The right-hand
side is any nonzero complex constant. -/
theorem finite_reciprocal_at {a b c : ℂ} (ha : a ∈ exceptional) (hb : b ∈ exceptional) (hc : c ≠ 0) :
    {z : ℂ × ℂ | z.1 ∈ exceptional ∧ z.2 ∈ exceptional ∧ Reciprocal a b c z.1 z.2}.Finite := by
  let S := {z : ℂ × ℂ | z.1 ∈ exceptional ∧ z.2 ∈ exceptional ∧ Reciprocal a b c z.1 z.2}
  change S.Finite
  rcases S.eq_empty_or_nonempty with he | ⟨_,hx,hy,he⟩
  · rw [he]; exact finite_empty
  have hi : IsIntegral ℤ c := he ▸ ((exceptional_integral_j hx).sub (exceptional_integral_j ha)).mul
    ((exceptional_integral_j hy).sub (exceptional_integral_j hb))
  have ht : IsIntegral ℚ c := hi.tower_top
  have h := reciprocal_controls_conjugates ha hb hc ht.isAlgebraic
  have g := reciprocal_controls_conjugates hb ha hc ht.isAlgebraic
  refine h.finite g (fun _ hz => ⟨hz.1,hz.2.1⟩) fun z hz σ => ?_
  have hh := hz.2.2.map σ
  exact ⟨⟨σ,hh⟩,σ,(mul_comm ..).trans hh⟩

theorem finite_reciprocal {c : ℂ} (hc : c ≠ 0) :
    {z : ℂ × ℂ | z.1 ∈ exceptional ∧ z.2 ∈ exceptional ∧
      (jInvariant z.1-1728)*(jInvariant z.2-1728)=c}.Finite := by
  have h := finite_reciprocal_at half_exceptional half_exceptional hc
  simpa only [Reciprocal,show jInvariant (1/2) = 1728 by norm_num [jInvariant]] using h
end
end ZilberPink.Legendre
