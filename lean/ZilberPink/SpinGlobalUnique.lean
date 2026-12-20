import ZilberPink.SpinGlobalAdjust
import ZilberPink.SpinRotateBasis
import ZilberPink.SpinInnerSpan

/-!
# Uniqueness modulo scalars on a moving polarized conic

Differences of local solutions are constant in a flat
frame. A neutral constant endomorphism commutes with a
spanning family of rational isometries. Each isometry in
the family may fix a different nearby point.
-/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Coordinates Set Function Filter Infinitesimal DiskFlow
open scoped Topology Matrix.Norms.Frobenius
noncomputable section
variable {Q : Square 3 ℚ} {v : ℂ → Vec 3} {x : ℂ} {D K : ℂ → Mat 3}

theorem Neutral.sub (h : Neutral Q v D x) (k : Neutral Q v K x) : Neutral Q v (fun t => D t - K t) x := by
  obtain ⟨U,hU,L,hL,h⟩ := h
  obtain ⟨U',hU',L',hL',k⟩ := k
  refine ⟨_,inter_mem hU hU',_,inter_mem hL hL',fun R hR hr t ht s hs hts => ?_⟩
  obtain ⟨a,ha⟩ := h R hR hr.1 t ht.1 s hs.1 hts
  obtain ⟨b,hb⟩ := k R hR hr.2 t ht.2 s hs.2 hts
  refine ⟨a-b,?_⟩
  rw [sub_smul,← ha,← hb]
  simp only [deltaAction,sub_mul,mul_sub]
  abel

private theorem commute_of_scalar {E : Mat 3} {R : RationalChange 3} {c : ℂ}
    (h : E * R.l - R.l * E = c • R.l) : E * R.l = R.l * E := by
  have he := congrArg (fun X : Mat 3 => (X * R.v).trace) h
  dsimp only at he
  rw [sub_mul,mul_assoc E,R.lv,mul_one,smul_mul_assoc,R.lv,
    trace_sub,trace_mul_comm (R.l * E),← mul_assoc,R.vl,one_mul,sub_self,
    trace_smul,trace_one,Fintype.card_fin,smul_eq_mul] at he
  have hc : c = 0 := (mul_eq_zero.mp he.symm).resolve_right (by norm_num)
  exact sub_eq_zero.mp (by rw [h,hc,zero_smul])

variable {a : Fin 3 → ℤ} {B : Mat 3}
    (hB : Polarized 0 a Q B) (hs : Shape a)
    (hv : AnalyticAt ℂ v x) (hn : v x ≠ 0) (hp : v x ∈ piece a B 1)
    (hm : ∀ c : ℂ, deriv v x ≠ c • v x) (he : ∀ᶠ t in 𝓝 x, pairing Q (v t) (v t) = 0)

include hB hs hv hn hp hm he

theorem Neutral.constant {E : Mat 3} (h : Neutral Q v (fun _ => E) x) : ∃ c : ℂ, E = c • (1 : Mat 3) := by
  obtain ⟨U,hU,L,hL,h⟩ := h
  obtain ⟨b,W,hW,hb,hspan,hfix⟩ := rotation_basis hB hs hv hn hp hm he hU hL
  have h₁ : Isom Q 1 := by
    intro u w
    change pairing Q ((1 : Mat 3).mulVec u) ((1 : Mat 3).mulVec w) = _
    rw [one_mulVec,one_mulVec]
  apply exists_scalar _ hspan E
  intro i
  have hg := (hfix 1 h₁ (mem_of_mem_nhds hW) i i i).1
  rw [mul_one] at hg
  obtain ⟨t,ht,hf⟩ := hg
  obtain ⟨c,hc⟩ := h (b i) (hb i).1 (hb i).2 t ht t ht hf
  exact commute_of_scalar hc

variable {δ : ArithmeticDerivation} {A F B₁ B₂ : ℂ → Mat 3}

theorem Neutral.unique (hd : (F x).det ≠ 0) (hf : ∀ᶠ t in 𝓝 x, LinearAt A F t)
    (h : Neutral Q v (discrepancy δ F B₁) x) (k : Neutral Q v (discrepancy δ F B₂) x)
    (h₁ : ∀ᶠ t in 𝓝 x, SolvesAt A (arithVel δ A) B₁ t)
    (h₂ : ∀ᶠ t in 𝓝 x, SolvesAt A (arithVel δ A) B₂ t) :
    ∃ c : ℂ, B₁ x - B₂ x = c • (1 : Mat 3) := by
  let G := fun t => B₁ t - B₂ t
  let E := (F x)⁻¹ * G x * F x
  have hg : ∀ᶠ t in 𝓝 x, Between A A G t := by
    filter_upwards [h₁,h₂] with t ht ht'
    refine (ht.sub ht').congr_deriv ?_
    simp only [G,sub_mul,mul_sub]
    abel
  have hF := fundamental_near hd hf
  have hh : G =ᶠ[𝓝 x] connect F F E := connected_germ hF hF hg
  have hu : Neutral Q v (fun _ => E) x := by
    apply (k.sub h).congr
    filter_upwards [hh,hF] with t ht hn'
    have hi := isUnit_iff_ne_zero.mpr hn'.1
    calc
      _ = (F t)⁻¹ * G t * F t := by
        simp only [discrepancy,G,mul_sub,sub_mul,mul_assoc]
        abel
      _ = E := by
        rw [ht,connect]
        simp only [mul_assoc,(F t).nonsing_inv_mul hi,mul_one,(F t).nonsing_inv_mul_cancel_left _ hi]
  obtain ⟨c,hc⟩ := Neutral.constant hB hs hv hn hp hm he hu
  refine ⟨c,?_⟩
  change G x = _
  rw [hh.self_of_nhds,connect,hc,mul_smul_comm,mul_one,smul_mul_assoc,(F x).mul_nonsing_inv (isUnit_iff_ne_zero.mpr hd)]

end
end ZilberPink.Fuchsian.SpinSquare
