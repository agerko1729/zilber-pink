import ZilberPink.SpinCrossRay
import ZilberPink.PermutedDerivTransfer
import ZilberPink.SpinGlobalUnique

/-! Neutral corrections along a matching branch in different markings. -/

namespace ZilberPink.Fuchsian.SpinSquare.Cross

open Matrix Coordinates Set Function Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {Q Q' : Square 3 ℚ} {v w : ℂ → Vec 3} {D E : ℂ → Mat 3} {x y : ℂ}
    {f : ℂ → ℂ} {R : RationalChange 3}

theorem neutral_pull (h : Neutral Q w E y) (hf : Tendsto f (𝓝 x) (𝓝 y)) :
    Neutral Q (w ∘ f) (E ∘ f) x := by
  obtain ⟨U,hU,L,hL,hh⟩ := h
  exact ⟨f ⁻¹' U,hf hU,L,hL,fun T ht ht' t hu s hv hm => hh T ht ht' (f t) hu (f s) hv hm⟩

theorem neutral_transport (h : Neutral Q v D x) (hr : Similarity Q Q' R) :
    Neutral Q' (fun t => R.l.mulVec (v t)) (fun t => R.act (D t)) x := by
  have he (u v : Vec 3) : pairing (R.pushPairing Q) (R.l.mulVec u) (R.l.mulVec v) = pairing Q u v := by
    rw [R.pairing_pushPairing,mulVec_mulVec,mulVec_mulVec,R.vl,one_mulVec,one_mulVec]
  obtain ⟨U,hU,L,hL,hh⟩ := h.isometry R he .rfl .rfl
  obtain ⟨d,hd,hq⟩ := hr.push
  refine ⟨U,hU,L,hL,fun T ht => hh T ?_⟩
  intro u v
  exact mul_left_cancel₀ hd (by rw [←hq,←hq,ht])

theorem neutral_branch (h : Neutral Q' w E y) (hf : Tendsto f (𝓝 x) (𝓝 y))
    (hr : Similarity Q Q' R) (hm : ∀ᶠ t in 𝓝 x, Match v w R.l t (f t) ∧ v t ≠ 0) :
    Neutral Q v (fun t => R.reverse.act (E (f t))) x := by
  have hu := neutral_transport (neutral_pull h hf) hr.reverse
  apply hu.of_proportional
  filter_upwards [hm] with t ht
  obtain ⟨c,hc,he⟩ := ht.1.nonzero ht.2
  refine ⟨c⁻¹,inv_ne_zero hc,?_⟩
  have hh := congrArg R.v.mulVec he
  rw [mulVec_mulVec,R.vl,one_mulVec,mulVec_smul] at hh
  change R.v.mulVec (w (f t)) = _
  rw [hh,smul_smul,inv_mul_cancel₀ hc,one_smul]

theorem neutral_constant (h : Neutral Q v D x) (he : ∀ᶠ t in 𝓝 x, ∃ c : ℂ, D x - D t = c • (1 : Mat 3)) :
    Neutral Q v (fun _ => D x) x := by
  obtain ⟨U,hU,L,hL,hh⟩ := h
  refine ⟨_,inter_mem hU he,L,hL,?_⟩
  rintro T hT hT' t ⟨ht,a,ha⟩ s ⟨hs,b,hb⟩ hm
  obtain ⟨c,hc⟩ := hh T hT hT' t ht s hs hm
  refine ⟨c+b-a,?_⟩
  change D x * T.l - T.l * D x = _
  calc
    _ = SpinSquare.deltaAction D T.l t s + (D x-D s)*T.l - T.l*(D x-D t) := by
      simp only [SpinSquare.deltaAction,sub_mul,mul_sub];abel
    _ = _ := by rw [hc,ha,hb,smul_mul_assoc,mul_smul_comm,mul_one,one_mul,sub_smul,add_smul]

theorem scalar_on_branch {a : Fin 3 → ℤ} {H : Mat 3} (hv : MovingRay a Q H v x)
    (hD : Neutral Q v D x) (hE : Neutral Q' w E y) (hf : Tendsto f (𝓝 x) (𝓝 y)) (hx : f x = y)
    (hr : Similarity Q Q' R) (hm : ∀ᶠ t in 𝓝 x, Match v w R.l t (f t) ∧ v t ≠ 0)
    (he : ∀ᶠ t in 𝓝 x, ∃ c : ℂ, deltaAction D E R.l x y - deltaAction D E R.l t (f t) = c • R.l) :
    ∃ c : ℂ, deltaAction D E R.l x y = c • R.l := by
  let T := fun t => R.reverse.act (E (f t)) - D t
  have ht : Neutral Q v T x := (neutral_branch hE hf hr hm).sub hD
  have hu (t) : R.v * deltaAction D E R.l t (f t) = T t := by
    simp only [deltaAction,mul_sub,←mul_assoc,R.vl,one_mul]
    rfl
  have hc : Neutral Q v (fun _ => T x) x := by
    apply neutral_constant ht
    filter_upwards [he] with t hh
    obtain ⟨c,hc⟩ := hh
    exact ⟨c,by rw [←hu,←hu,hx,←mul_sub,hc,mul_smul_comm,R.vl]⟩
  obtain ⟨c,hc⟩ := Neutral.constant hv.polarized hv.shape hv.analytic hv.nonzero hv.highest hv.moving hv.null hc
  rw [←hu,hx] at hc
  refine ⟨c,?_⟩
  simpa only [←mul_assoc,R.lv,one_mul,mul_smul_comm,mul_one] using congrArg (fun T => R.l * T) hc

end
end ZilberPink.Fuchsian.SpinSquare.Cross
