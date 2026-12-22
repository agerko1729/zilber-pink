import ZilberPink.CommonPole.Matrices
import ZilberPink.CommonPole.PolynomialGraphs

/-!
# The nome of a scaled monic polynomial

In the parameter r = 1/t at infinity, the nome is den r^d exp(r B(r)).
All Taylor coefficients of B are rational, including those after
the first positions where two polynomials differ.
-/

namespace ZilberPink.Legendre.ModularValuation

open CM Node Filter Polynomial
open scoped Topology
noncomputable section

theorem reverse_eq (P : Polynomial ℤ) {r : ℂ} (hr : r ≠ 0) :
    aeval r⁻¹ P = aeval r P.reverse / r^P.natDegree := by
  letI := invertibleOfNonzero (inv_ne_zero hr)
  have h := eval₂_reverse_mul_pow (algebraMap ℤ ℂ) r⁻¹ P
  simpa only [invOf_eq_inv,inv_inv,inv_pow,aeval_def,div_eq_mul_inv] using h.symm

theorem modular_reciprocal (den : ℤ) (P : Polynomial ℤ) {r : ℂ} (hr : r ≠ 0) :
    (modularValue den r⁻¹ P)⁻¹ = (den:ℂ)*r^P.natDegree / aeval r P.reverse := by
  rw [modularValue,reverse_eq P hr,inv_div,div_div_eq_mul_div]

structure PolynomialJet (u : ℂ → ℂ) (den : ℤ) (n : ℕ) (P : Polynomial ℤ) (B : ℂ → ℂ) : Prop where
  nonzero : den ≠ 0
  rational : RationalGerm B
  nome : ∀ᶠ r : ℂ in 𝓝 0, r ≠ 0 →
    (den:ℂ)*r^(n+1) * Complex.exp (r*B r) = (modularValue den r⁻¹ P)⁻¹ * u ((modularValue den r⁻¹ P)⁻¹)

theorem polynomial_jet {den : ℤ} (hden : den ≠ 0) {u : ℂ → ℂ} (hu : RationalGerm u) (hu₀ : u 0 = 1)
    {n : ℕ} {P : Polynomial ℤ} (hP : P.Monic) (hd : P.natDegree = n+1) :
    ∃ B, PolynomialJet u den n P B := by
  let U (r : ℂ) := aeval r P.reverse
  let s := fun r => (den:ℂ)*r^(n+1)/U r
  let F := fun r => u (s r)/U r
  let L := fun r => Complex.log (F r)
  have hU : RationalGerm U := RationalGerm.polynomial _
  have hU₀ : U 0 = 1 := by
    unfold U
    rw [←coeff_zero_eq_aeval_zero',coeff_zero_reverse,hP.leadingCoeff,map_one]
  have hn : U 0 ≠ 0 := by simp [hU₀]
  have hs : RationalGerm s := ((RationalGerm.const (intCast_mem _ den)).mul (RationalGerm.var.pow _)).div hU hn
  have hs₀ : s 0 = 0 := by simp [s]
  have hF : RationalGerm F := (hu.comp hs hs₀).div hU hn
  have hF₀ : F 0 = 1 := by simp [F,hu₀,hs₀,hU₀]
  have hL : RationalGerm L := hF.log hF₀
  have hl (r : ℂ) : r*dslope L 0 r = Complex.log (F r) := by
    simpa [L,hF₀,smul_eq_mul] using sub_smul_dslope L 0 r
  refine ⟨dslope L 0,hden,hL.tail,?_⟩
  filter_upwards [hF.analytic.continuousAt.eventually_ne (by simp [hF₀] : F 0 ≠ 0)] with r hr hn'
  have hrec : (modularValue den r⁻¹ P)⁻¹ = s r := by rw [modular_reciprocal den P hn',hd]
  rw [hrec,hl,Complex.exp_log hr]
  unfold F s
  ring

end
end ZilberPink.Legendre.ModularValuation

/-! At sufficient height the nome determines the polynomial lift, and conversely. -/

namespace ZilberPink.Legendre.ModularValuation

open CM Node Filter Polynomial
open scoped Topology
noncomputable section

variable {den : ℤ} {P : Polynomial ℤ} {n : ℕ} {B u : ℂ → ℂ}
  (b : PolynomialJet u den n P B)

def polyNome (den : ℤ) (n : ℕ) (B : ℂ → ℂ) (r : ℂ) := (den:ℂ)*r^(n+1)*Complex.exp (r*B r)

theorem exists_poly_period (hden : den ≠ 0) (n : ℕ) (B : ℂ → ℂ) {r : ℂ} (hr : r ≠ 0) :
    ∃ z, q z = polyNome den n B r := by
  let t := polyNome den n B r
  have ht : t ≠ 0 := mul_ne_zero (mul_ne_zero (Int.cast_ne_zero.mpr hden) (pow_ne_zero _ hr)) (Complex.exp_ne_zero _)
  refine ⟨Complex.log t / κ,?_⟩
  rw [q_exp,mul_div_cancel₀ _ κ_ne,Complex.exp_log ht]

theorem poly_period_translate (D : ℂ → ℂ) {z r : ℂ} (hz : q z = polyNome den n B r) :
    q (z+r*((D r-B r)/κ)) = polyNome den n D r := by
  rw [q_exp,mul_add,Complex.exp_add,←q_exp,hz,
    show κ*(r*((D r-B r)/κ)) = r*(D r-B r) by field_simp [κ_ne]]
  unfold polyNome
  rw [mul_assoc,←Complex.exp_add,show r*B r+r*(D r-B r)=r*D r by ring]

variable (hJ : ∀ᶠ s in 𝓝 0, ∀ z : ℂ, 0 < z.im → q z = s*u s → Delta.J z+768 = s⁻¹)
include b hJ

theorem PolynomialJet.period (hP : P.Monic) (hd : P.natDegree = n+1) (K : ℝ) :
    ∀ᶠ r : ℂ in 𝓝 0, r ≠ 0 → ∀ z : ℂ, q z = polyNome den n B r →
      K ≤ z.im ∧ Delta.J z+768 = modularValue den r⁻¹ P := by
  let k := max 1 K
  let U (r : ℂ) := aeval r P.reverse
  have h₀ : U 0 = 1 := by
    unfold U
    rw [←coeff_zero_eq_aeval_zero',coeff_zero_reverse,hP.leadingCoeff,map_one]
  have hc : ContinuousAt U 0 := by unfold U;fun_prop
  have ht : Tendsto (fun r : ℂ => (den:ℂ)*r^(n+1)/U r) (𝓝 0) (𝓝 0) := by
    have hv : ContinuousAt (fun r : ℂ => (den:ℂ)*r^(n+1)/U r) 0 :=
      (continuousAt_const.mul (continuousAt_id.pow _)).div hc (by simp [h₀])
    simpa using hv.tendsto
  have hq : ContinuousAt (polyNome den n B) 0 :=
    (continuousAt_const.mul (continuousAt_id.pow _)).mul ((continuousAt_id.mul b.rational.analytic.continuousAt).cexp)
  have hm := hq.norm.tendsto.eventually (gt_mem_nhds
    (show ‖polyNome den n B 0‖ < Real.exp (-(2*Real.pi*k)) by simp [polyNome,Real.exp_pos]))
  filter_upwards [b.nome,hm,ht.eventually hJ] with r he hr hj
  intro hr' z hz
  have hi : k < z.im := by
    rw [←hz,q_exp,Complex.norm_exp,Real.exp_lt_exp,κ] at hr
    simp [Complex.mul_re,Complex.mul_im] at hr
    nlinarith only [hr,Real.pi_pos]
  have hrec : (modularValue den r⁻¹ P)⁻¹ = (den:ℂ)*r^(n+1)/U r := by rw [modular_reciprocal den P hr',hd]
  rw [←hrec] at hj
  exact ⟨(le_max_right ..).trans hi.le,by
    simpa only [inv_inv] using hj z ((zero_lt_one.trans_le (le_max_left ..)).trans hi) (hz.trans (he hr'))⟩

theorem PolynomialJet.high (hu : AnalyticAt ℂ u 0) (hu₀ : u 0 = 1) :
    ∃ K : ℝ, ∀ᶠ r : ℂ in 𝓝 0, r ≠ 0 → ∀ z : ℂ, K ≤ z.im →
      Delta.J z+768 = modularValue den r⁻¹ P → q z = polyNome den n B r := by
  obtain ⟨k,hk⟩ := eventually_atTop.mp (eventually_comap.mp (IncidenceCount.lift_cusp hu hu₀ hJ))
  refine ⟨max 1 k,?_⟩
  filter_upwards [b.nome] with r hr hn z hz he
  obtain ⟨s,hs,h⟩ := hk z.im ((le_max_right ..).trans hz) z rfl
  have hv := h z (zero_lt_one.trans_le ((le_max_left ..).trans hz)) hs
  rw [he] at hv
  unfold polyNome
  rw [hr hn,hv,inv_inv,hs]

end
end ZilberPink.Legendre.ModularValuation

/-! Taking a root of the nome gives all the periods a common logarithmic term. -/

namespace ZilberPink.Legendre.ModularValuation

open CM Node Filter Polynomial
open scoped Topology
noncomputable section

variable {den : ℤ} {d : ℕ} {u B : ℂ → ℂ} {P : WeightedPoly d}

structure NormalizedJet (u : ℂ → ℂ) (den : ℤ) (P : WeightedPoly d) (B : ℂ → ℂ) : Prop where
  rational : RationalGerm B
  jet : PolynomialJet u (den^P.m) (P.p.natDegree-1) P.p (fun r => (P.m:ℂ)*B r)

theorem normalized_jet (hden : den ≠ 0) (hu : RationalGerm u) (hu₀ : u 0 = 1) (P : WeightedPoly d) :
    ∃ B, NormalizedJet u den P B := by
  have hm : (P.m:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr P.pos.ne'
  obtain ⟨A,hA⟩ := polynomial_jet (pow_ne_zero P.m hden) hu hu₀ P.monic (Nat.sub_add_cancel P.degree_pos).symm
  let B := fun r => A r/(P.m:ℂ)
  refine ⟨B,hA.rational.div (RationalGerm.const (natCast_mem _ P.m)) hm,?_⟩
  rw [show (fun r => (P.m:ℂ)*B r) = A from funext fun r => mul_div_cancel₀ _ hm]
  exact hA

theorem normalized_nome (P : WeightedPoly d) (B : ℂ → ℂ) (r : ℂ) :
    (polyNome den d B r)^P.m =
      polyNome (den^P.m) (P.p.natDegree-1) (fun r => (P.m:ℂ)*B r) r := by
  unfold polyNome
  rw [Nat.sub_add_cancel P.degree_pos,P.degree,Int.cast_pow,pow_mul,mul_pow,mul_pow,←Complex.exp_nat_mul]
  simp only [mul_left_comm (P.m:ℂ)]

theorem nome_scale (m : ℕ) (z : ℂ) : q (m*z) = (q z)^m := by
  rw [q_exp,q_exp,mul_left_comm,Complex.exp_nat_mul]

variable (b : NormalizedJet u den P B)
    (hJ : ∀ᶠ s in 𝓝 0, ∀ z : ℂ, 0 < z.im → q z = s*u s → Delta.J z+768 = s⁻¹)
include b hJ

theorem NormalizedJet.period (K : ℝ) :
    ∀ᶠ r : ℂ in 𝓝 0, r ≠ 0 → ∀ z : ℂ, q z = polyNome den d B r →
      K ≤ z.im ∧ Delta.J (P.m*z)+768 = P.value den r⁻¹ := by
  filter_upwards [b.jet.period hJ P.monic (Nat.sub_add_cancel P.degree_pos).symm (P.m*K)] with r h
  intro hr z hz
  obtain ⟨hk,he⟩ := h hr (P.m*z) (by rw [nome_scale,hz,normalized_nome])
  refine ⟨le_of_mul_le_mul_left ?_ (Nat.cast_pos.mpr P.pos : 0 < (P.m:ℝ)),he⟩
  simpa [Complex.mul_im] using hk

theorem NormalizedJet.high (hu : AnalyticAt ℂ u 0) (hu₀ : u 0 = 1) :
    ∃ K : ℝ, ∀ᶠ r : ℂ in 𝓝 0, r ≠ 0 → ∀ z : ℂ, K ≤ z.im →
      Delta.J z+768 = P.value den r⁻¹ → q z = (polyNome den d B r)^P.m := by
  obtain ⟨K,hK⟩ := b.jet.high hJ hu hu₀
  refine ⟨K,?_⟩
  filter_upwards [hK] with r h hr z hz he
  rw [normalized_nome]
  exact h hr z hz he

end
end ZilberPink.Legendre.ModularValuation

/-! Apply the matrix bound to the actual period displacement at a common pole. -/

namespace ZilberPink.Legendre.ModularValuation

open CM Node Filter Polynomial FrameTaylor
open scoped Topology
noncomputable section

variable {den : ℤ} {n : ℕ} {u b f g h : ℂ → ℂ} {P Q R S : WeightedPoly n}

theorem NormalizedJet.separate (eb : NormalizedJet u den P b) (ef : NormalizedJet u den Q f)
    (hJ : ∀ᶠ s in 𝓝 0, ∀ z : ℂ, 0 < z.im → q z = s*u s → Delta.J z+768 = s⁻¹)
    (hne : P ≠ Q) : ∀ᶠ r : ℂ in 𝓝 0, r ≠ 0 → b r ≠ f r := by
  have hd : den ≠ 0 := fun e => eb.jet.nonzero (by rw [e,zero_pow P.pos.ne'])
  let Y := {t : ℂ | Correspondence (P.m*Q.m) (P.value den t) (Q.value den t)}
  let W := (fun t : ℂ => t⁻¹) '' Y \ {0}
  have hf : Y.Finite := IncidenceCount.finite_weighted_fixed hd hne (Nat.mul_pos P.pos Q.pos)
  have hw : W.Finite := (hf.image (fun t : ℂ => t⁻¹)).subset fun _ h => h.1
  have hW : ∀ᶠ r : ℂ in 𝓝 0, r ∉ W := hw.isClosed.isOpen_compl.mem_nhds (by simp [W])
  filter_upwards [eb.period hJ 1,ef.period hJ 1,hW] with r hp hq hw hn he
  obtain ⟨z,hz⟩ := exists_poly_period hd n b hn
  have hz' : q z = polyNome den n f r := by simp only [hz,polyNome,he]
  obtain ⟨hi,hv⟩ := hp hn z hz
  have hpos := zero_lt_one.trans_le hi
  apply hw
  refine ⟨⟨r⁻¹,?_,inv_inv _⟩,hn⟩
  change Correspondence (P.m*Q.m) (P.value den r⁻¹) (Q.value den r⁻¹)
  rw [←hv,←(hq hn z hz').2]
  exact CM.compose P.pos Q.pos (Node.correspondence_symm P.pos (scale_origin hpos P.m)) (scale_origin hpos Q.m)

private def shift (f : ℂ → ℂ) (r : ℂ) := r*(f r/κ)

private theorem rational_shift {f : ℂ → ℂ} (h : RationalGerm f) :
    RationalGerm (fun r => κ*shift f r) := by
  apply (RationalGerm.var.mul h).congr
  filter_upwards with r
  unfold shift
  simp only [id_eq]
  field_simp [κ_ne]

private theorem shift_ne {f : ℂ → ℂ} (h : ∀ᶠ r in 𝓝 (0:ℂ), r ≠ 0 → f r ≠ 0) :
    ¬ ∀ᶠ r in 𝓝 (0:ℂ), shift f r = 0 := by
  intro he
  obtain ⟨r,hr,hf,hv⟩ := (eventually_mem_nhdsWithin.and
    ((h.and he).filter_mono (nhdsWithin_le_nhds : 𝓝[≠] (0:ℂ) ≤ 𝓝 0))).exists
  exact (mul_ne_zero hr (div_ne_zero (hf hr) κ_ne)) hv

theorem weighted_period_gap {m : ℕ} (hm : 0 < m) (eb : NormalizedJet u den P b) (ef : NormalizedJet u den Q f)
    (eg : NormalizedJet u den R g) (eh : NormalizedJet u den S h)
    (hJ : ∀ᶠ s in 𝓝 0, ∀ z : ℂ, 0 < z.im → q z = s*u s → Delta.J z+768 = s⁻¹)
    (hPR : P ≠ R) (hPS : P ≠ S) (hRS : R ≠ S) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ r : ℂ in 𝓝 0, r ≠ 0 → ∀ z : ℂ, K ≤ z.im →
      ∀ A B : MatZ, 0 < A.det → 0 < B.det → (P ≠ Q ∨ A = B) →
        frac A z = z + r*(((m:ℂ)*(f r-b r))/κ) → frac B (z + r*(((m:ℂ)*(g r-b r))/κ)) = z + r*(((m:ℂ)*(h r-b r))/κ) →
        1 ≤ K*(max (A.det:ℝ) (B.det:ℝ))^2*‖r‖ := by
  let F := fun r => (m:ℂ)*(f r-b r)
  let G := fun r => (m:ℂ)*(g r-b r)
  let H := fun r => (m:ℂ)*(h r-b r)
  have hn₀ : (m:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hm' : RationalGerm (fun _ => (m:ℂ)) := RationalGerm.const (natCast_mem _ m)
  have hF : RationalGerm F := hm'.mul (ef.rational.sub eb.rational)
  have hG : RationalGerm G := hm'.mul (eg.rational.sub eb.rational)
  have hH : RationalGerm H := hm'.mul (eh.rational.sub eb.rational)
  have hg' : ∀ᶠ r in 𝓝 (0:ℂ), r ≠ 0 → G r ≠ 0 :=
    (eg.separate eb hJ hPR.symm).mono fun _ hv hn => mul_ne_zero hn₀ (sub_ne_zero.mpr (hv hn))
  have hh' : ∀ᶠ r in 𝓝 (0:ℂ), r ≠ 0 → H r ≠ 0 :=
    (eh.separate eb hJ hPS.symm).mono fun _ hv hn => mul_ne_zero hn₀ (sub_ne_zero.mpr (hv hn))
  have hf' : ∀ᶠ r in 𝓝 (0:ℂ), r ≠ 0 → P ≠ Q → F r ≠ 0 := by
    by_cases he : P = Q
    · simp [he]
    exact (ef.separate eb hJ (Ne.symm he)).mono fun _ hv hn _ => mul_ne_zero hn₀ (sub_ne_zero.mpr (hv hn))
  obtain ⟨K,hK,he⟩ := rational_gap (rational_shift hF) (rational_shift hG) (rational_shift hH)
    (zero_mul _) (zero_mul _) (zero_mul _) (shift_ne hg') (shift_ne hh')
  refine ⟨K,hK,?_⟩
  filter_upwards [he,hf',eg.separate eh hJ hRS] with r hr hf hg
  intro hn z hz A B hA hB hAB ha hb
  have h₁ : shift F r ≠ 0 ∨ A = B := hAB.imp_left fun h => mul_ne_zero hn (div_ne_zero (hf hn h) κ_ne)
  have h₂ : shift G r ≠ shift H r := fun hh =>
    hg hn (sub_left_inj.mp (mul_left_cancel₀ hn₀ ((div_left_inj' κ_ne).mp (mul_left_cancel₀ hn hh))))
  exact hr hn z hz A B hA hB h₁ h₂ ha hb

end
end ZilberPink.Legendre.ModularValuation

/-! Two correspondences and a common pole bound the parameter. -/

namespace ZilberPink.Legendre.ModularValuation

open Filter CM CM.Node Delta Polynomial
open scoped Topology
noncomputable section

variable {den : ℤ} (hden : den ≠ 0) {n : ℕ} {P Q R S : WeightedPoly n}
    (ha : P ≠ Q) (hb : P ≠ R)
    (hc : P ≠ S) (hbc : R ≠ S)

include hden ha hb hc hbc

private theorem weighted_gap :
    ∃ K : ℝ, ∀ᶠ r in 𝓝 (0:ℂ), r ≠ 0 → ∀ N M : ℕ, 0 < N → 0 < M →
      Correspondence N (P.value den r⁻¹) (Q.value den r⁻¹) →
      Correspondence M (R.value den r⁻¹) (S.value den r⁻¹) →
      1 ≤ K*((max N M:ℕ)+1:ℝ)^2*‖r‖ := by
  obtain ⟨u,hu,hu₀,hJ⟩ := rational_cusp
  obtain ⟨b,eb⟩ := normalized_jet hden hu hu₀ P
  obtain ⟨d,ed⟩ := normalized_jet hden hu hu₀ Q
  obtain ⟨e,ee⟩ := normalized_jet hden hu hu₀ R
  obtain ⟨f,ef⟩ := normalized_jet hden hu hu₀ S
  obtain ⟨K,hK,hgap⟩ := weighted_period_gap (by decide : 0 < 1) eb ed ee ef hJ hb hc hbc
  simp only [Nat.cast_one,one_mul] at hgap
  let L := max (P.m*Q.m) (R.m*S.m)
  refine ⟨K*(L:ℝ)^2,?_⟩
  filter_upwards [hgap,eb.period hJ K,ed.period hJ 1,
    ee.period hJ 1,ef.period hJ 1] with r hgap b' d' e' f'
  intro hr N M hN hM hA hB
  obtain ⟨z,hz⟩ := exists_poly_period hden n b hr
  obtain ⟨hi,hv⟩ := b' hr z hz
  obtain ⟨hj,hw⟩ := d' hr _ (poly_period_translate d hz)
  obtain ⟨hk,hx⟩ := e' hr _ (poly_period_translate e hz)
  obtain ⟨hl,hy⟩ := f' hr _ (poly_period_translate f hz)
  rw [←hv,←hw] at hA
  rw [←hx,←hy] at hB
  have hA' := normalize_match P.pos Q.pos hN (zero_lt_one.trans_le (hK.trans hi)) (zero_lt_one.trans_le hj) hA
  have hB' := normalize_match R.pos S.pos hM (zero_lt_one.trans_le hk) (zero_lt_one.trans_le hl) hB
  have h₁ := Nat.mul_pos (Nat.mul_pos P.pos Q.pos) hN
  have h₂ := Nat.mul_pos (Nat.mul_pos R.pos S.pos) hM
  obtain ⟨A,hdA,eA⟩ := (correspondence_iff_frac h₁ (zero_lt_one.trans_le (hK.trans hi)) (zero_lt_one.trans_le hj)).mp hA'
  obtain ⟨B,hdB,eB⟩ := (correspondence_iff_frac h₂ (zero_lt_one.trans_le hk) (zero_lt_one.trans_le hl)).mp hB'
  have he := hgap hr z hi A B (by omega) (by omega) (Or.inl ha) eA eB
  rw [hdA,hdB,Int.cast_natCast,Int.cast_natCast,←Nat.cast_max] at he
  have hw : max (P.m*Q.m*N) (R.m*S.m*M) ≤ L*(max N M+1) :=
    max_le (Nat.mul_le_mul (le_max_left ..) (by omega)) (Nat.mul_le_mul (le_max_right ..) (by omega))
  calc
    _ ≤ _ := he
    _ ≤ K*(↑(L*(max N M+1)):ℝ)^2*‖r‖ := by gcongr
    _ = _ := by rw [Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_pow];ring

theorem weighted_arch :
    ∃ F : ℝ, 1 ≤ F ∧ ∀ (N M : ℕ) (x : ℂ), 0 < N → 0 < M →
      Correspondence N (P.value den x) (Q.value den x) → Correspondence M (R.value den x) (S.value den x) →
      ‖x‖ ≤ F*((max N M:ℕ)+1:ℝ)^2 := by
  obtain ⟨K,hK⟩ := weighted_gap hden ha hb hc hbc
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp hK
  let F := max 1 (max r⁻¹ K)
  have hF : 1 ≤ F := le_max_left ..
  refine ⟨F,hF,fun N M x hN hM h₁ h₂ => ?_⟩
  by_cases hx : ‖x‖ ≤ F
  · exact hx.trans (le_mul_of_one_le_right (by positivity) (one_le_pow₀ (le_add_of_nonneg_left (Nat.cast_nonneg _))))
  have hp := zero_lt_one.trans (hF.trans_lt (lt_of_not_ge hx))
  have hh : dist x⁻¹ 0 < r := by
    rw [dist_zero_right,norm_inv,inv_lt_comm₀ hp hr]
    exact ((le_max_left ..).trans (le_max_right ..)).trans_lt (lt_of_not_ge hx)
  have he := h hh (inv_ne_zero (norm_pos_iff.mp hp)) N M hN hM
  rw [inv_inv,norm_inv,←div_eq_mul_inv,le_div_iff₀ hp,one_mul] at he
  exact (he h₁ h₂).trans (mul_le_mul_of_nonneg_right ((le_max_right ..).trans (le_max_right ..)) (by positivity))

end
end ZilberPink.Legendre.ModularValuation
