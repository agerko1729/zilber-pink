import ZilberPink.SpinLiftIntegral
import ZilberPink.SpinLiftTrace
import ZilberPink.IntegralConjugate
import ZilberPink.CommensurableConjugate
import ZilberPink.IntegralGeneric
import ZilberPink.SpinSquareConic

/-!
# A single integral spin lattice for all rationally liftable rotations
-/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Coordinates Set Function
noncomputable section

theorem exists_integral_basis (e : RationalChange 3) :
    ∃ f : RationalChange 2, ∀ g : RationalChange 3, g.integral →
      twistChange (e*g*e⁻¹) ∈ squareChange.range →
      ((squareChange f * e) * g * (squareChange f * e)⁻¹).integral := by
  let J := (rational_GL (r:=3)).integralPoints
  have hi : J.relIndex (e.conjugateGroup J) ≠ 0 :=
    (e.commensurable_of_conjugate_integral (H:=J) (K:=J) (fun _ h => h.1) (fun _ h => h.1)
      (fun _ _ h => ⟨h,RationalChange.det_left_ne_zero _⟩)
      (fun _ _ h => ⟨h,RationalChange.det_left_ne_zero _⟩)).2
  have hj : ∀ b ∈ J.comap squareChange, b.integral := fun _ h => integral_of_square h.1
  obtain ⟨f,hf⟩ := RationalChange.exists_integral_conjugate hj (Subgroup.relIndex_comap_ne_zero squareChange hi)
  refine ⟨f,fun g hg hb => ?_⟩
  obtain ⟨b,hb⟩ := hb
  have he : b ∈ (e.conjugateGroup J).comap squareChange := by
    change squareChange b ∈ e.conjugateGroup J
    rw [hb,twist_conj,e.conj_mem_conjugateGroup]
    exact ⟨twist_integral hg,RationalChange.det_left_ne_zero _⟩
  let d := squareChange f * e
  have hd : (d*g*d⁻¹).l.det^2 = 1 := by
    change (d.act g.l).det^2 = 1
    rw [d.det_act,g.det_sq_of_integral hg]
  refine integral_of_twist hd ?_
  have ht : twistChange (d*g*d⁻¹) = squareChange (f*b*f⁻¹) := by
    rw [map_mul squareChange,map_mul squareChange,map_inv squareChange,hb,twist_conj,twist_conj]
    simp only [d,_root_.mul_inv_rev,mul_assoc]
  rw [ht]
  exact square_integral (hf b he)

theorem SplitForm.squareChange {Q : Square 3 ℚ} {e : RationalChange 3} (h : SplitForm (e.pushPairing Q))
    (f : RationalChange 2) : SplitForm ((squareChange f * e).pushPairing Q) := by
  obtain ⟨c,hc,he⟩ := h
  refine ⟨c * f.v.det^2,mul_ne_zero hc (pow_ne_zero _ (f⁻¹).det_left_ne_zero),fun v => ?_⟩
  rw [RationalChange.pairing_pushPairing]
  change pairing Q ((e.v * sym f.v).mulVec v) ((e.v * sym f.v).mulVec v) = _
  rw [←mulVec_mulVec,←e.pairing_pushPairing,he,quad_action,mul_assoc]

theorem SplitForm.standard {Q : Square 3 ℚ} {e g : RationalChange 3} (h : SplitForm (e.pushPairing Q))
    (hg : ∀ v, pairing Q (g.l.mulVec v) (g.l.mulVec v) = pairing Q v v) : Standard (e.act g.l) := by
  obtain ⟨c,hc,he⟩ := h
  intro v
  apply mul_left_cancel₀ hc
  have ht : e.v.mulVec ((e.act g.l).mulVec v) = g.l.mulVec (e.v.mulVec v) := by
    rw [mulVec_mulVec,mulVec_mulVec,RationalChange.act,←mul_assoc,←mul_assoc,e.vl,one_mul]
  rw [←he,←he,e.pairing_pushPairing,e.pairing_pushPairing,ht,hg]

theorem TraceSquare.act {g : Mat 3} (h : TraceSquare g) (e : RationalChange 3) :
    TraceSquare (e.act g) := by
  have he : (e.act g).trace = g.trace := by rw [RationalChange.act,trace_mul_comm,←mul_assoc,e.vl,one_mul]
  simpa only [TraceSquare,twist,trace_smul,e.det_act,he] using h

end
end ZilberPink.Fuchsian.SpinSquare
