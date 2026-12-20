import ZilberPink.SpinCrossBridge
import ZilberPink.SpinCrossPieces
import ZilberPink.SpinJetDisk

/-! Local graphs of identifications between independently marked conics. -/

namespace ZilberPink.Fuchsian.SpinSquare.Cross

open Matrix Coordinates Set Function Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

def Match (v w : ℂ → Vec 3) (R : Mat 3) (x y : ℂ) : Prop := ∃ c : ℂ, R.mulVec (v x) = c • w y

variable {v w : ℂ → Vec 3} {R S : Mat 3} {x y t u : ℂ}

theorem Match.compose (h : Match w v R u y) (k : Match v w S x u) : rayMatch v (R*S) x y := by
  obtain ⟨a,ha⟩ := h
  obtain ⟨b,hb⟩ := k
  refine ⟨b*a,?_⟩
  rw [←mulVec_mulVec,hb,mulVec_smul,ha,smul_smul]

theorem Match.nonzero {R : RationalChange 3} (h : Match v w R.l x y) (hn : v x ≠ 0) :
    ∃ c : ℂ, c ≠ 0 ∧ R.l.mulVec (v x) = c • w y := by
  obtain ⟨c,hc⟩ := h
  refine ⟨c,fun hz => hn ?_,hc⟩
  have hh := congrArg R.v.mulVec hc
  simpa only [mulVec_mulVec,R.vl,one_mulVec,hz,zero_smul,mulVec_zero] using hh

theorem Match.reverse {R : RationalChange 3} (h : Match v w R.l x y) (hn : v x ≠ 0) :
    Match w v R.v y x := by
  obtain ⟨a,h₀,ha⟩ := h.nonzero hn
  have hh := congrArg R.v.mulVec ha
  rw [mulVec_mulVec,R.vl,one_mulVec,mulVec_smul] at hh
  exact ⟨a⁻¹,by rw [hh,smul_smul,inv_mul_cancel₀ h₀,one_smul]⟩

variable {F G : ℂ → Mat 3} {j k : Fin 3}

theorem match_iff_bridge (h : (G u).det ≠ 0) :
    Match (highColumn j F) (highColumn k G) R t u ↔ ∀ i ≠ k, bridge F G R t u i j = 0 := by
  have he : (G u).mulVec (R.mulVec (highColumn j F t)) = (bridge F G R t u).col j := by
    rw [mulVec_mulVec];rfl
  have h₁ : (G u).mulVec (highColumn k G u) = (1 : Mat 3).col k := by
    change (G u * (G u)⁻¹).col k = _
    rw [mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h)]
  constructor
  · rintro ⟨a,ha⟩ i hi
    have hh := congrArg (G u).mulVec ha
    rw [he,mulVec_smul,h₁] at hh
    simpa [col,Ne.symm hi] using congrFun hh i
  intro hm
  let a := bridge F G R t u k j
  have hh : (G u).mulVec (R.mulVec (highColumn j F t)) = (G u).mulVec (a • highColumn k G u) := by
    rw [he,mulVec_smul,h₁]
    ext i
    by_cases hi : i = k
    · simp [hi,col,a]
    simp [Ne.symm hi,col,hm i hi]
  refine ⟨a,?_⟩
  have hn := congrArg (G u)⁻¹.mulVec hh
  rw [mulVec_mulVec _ _ (G u),mulVec_mulVec _ _ (G u),nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h),
    one_mulVec,one_mulVec] at hn
  exact hn

variable {a b : Fin 3 → ℤ} {Q Q' : Square 3 ℚ} {B C : Mat 3} {e : RationalChange 3}

theorem exists_match (hv : MovingRay a Q B v x) (hw : MovingRay b Q' C w y)
    (he : Similarity Q Q' e) (hm : Match v w e.l x y) :
    ∃ f : ℂ → ℂ, f x = y ∧ AnalyticAt ℂ f x ∧ ∀ᶠ t in 𝓝 x, Match v w e.l t (f t) := by
  obtain ⟨c,hc,hm⟩ := hm.nonzero hv.nonzero
  obtain ⟨K,hK,h₀,hi,_⟩ := exists_coordinate hw.polarized hw.shape hw.analytic hw.nonzero hw.highest hw.moving hw.null
  let u := fun t => c⁻¹ • e.l.mulVec (v t)
  have hu : AnalyticAt ℂ u x := (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ => c⁻¹) x).smul
    ((e.l.mulVecLin.toContinuousLinearMap.analyticAt (v x)).comp hv.analytic)
  have hz : u x = w y := by simp only [u,hm,smul_smul,inv_mul_cancel₀ hc,one_smul]
  refine ⟨K ∘ u,by rw [Function.comp_apply,hz,h₀],hK.comp_of_eq hu hz,?_⟩
  rw [←hz] at hi
  obtain ⟨d,_,hd⟩ := he
  filter_upwards [hv.null,hu.continuousAt.tendsto.eventually hi] with t ht hk
  have hnull : pairing Q' (u t) (u t) = 0 := by
    rw [show u t = c⁻¹ • e.l.mulVec (v t) from rfl,pairing_eq_dotProduct,smul_dotProduct,mulVec_smul,dotProduct_smul,
      ←pairing_eq_dotProduct,hd,ht]
    simp
  obtain ⟨s,hs⟩ := hk hnull
  refine ⟨c*s,?_⟩
  rw [Function.comp_apply,mul_smul,←hs,show u t = c⁻¹ • e.l.mulVec (v t) from rfl,smul_smul,
    mul_inv_cancel₀ hc,one_smul]

end
end ZilberPink.Fuchsian.SpinSquare.Cross
