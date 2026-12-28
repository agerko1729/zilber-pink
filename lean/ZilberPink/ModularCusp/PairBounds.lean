import ZilberPink.ModularCusp.PowerRatios
import ZilberPink.BoundaryMatch.DoublePole
import ZilberPink.ModularCusp.TranslatedJets

/-!
# Separation at the complex places and a bound for the parameter height
-/

/-!
## Heights from simultaneous matches near a translated cusp

One matched pair clears the denominator of a parameter on the curve.
At each complex place the separation estimate uses both pairs. The
coordinate detecting separation can vary with the embedding.
-/

namespace ZilberPink.Legendre.CM.TripleCusp
open PoleLimits Precision.LineApprox
open private TwoPoles.fiber_exp from ZilberPink.BoundaryMatch.DoublePole
noncomputable section

def ShiftBound (a e d : ℚ) : Prop :=
  ∃ k : ℕ, ∀ (x y z w : ℂ) (M N : ℕ), x ≠ 0 → 0 < M → 0 < N →
    Correspondence M x y → Correspondence N z w →
    1 ≤ Real.exp ((2 + Real.log M + Real.log N)^k) *
      max (max ‖x⁻¹‖ ‖x*(y-x-a)‖) (max ‖x*(z-x-e)‖ ‖x*(w-x-((e:ℂ)+d))‖)

theorem ShiftBound.height {a e d : ℚ} (h : ShiftBound a e d) {X Y R A B C : Fiber}
    (hX : ∀ i,X.a i = 0) (hY : ∀ i,Y.a i = 0) (hR : ∀ i,R.a i = 1)
    (hA : ∀ i,A.a i = 0) (hB : ∀ i,B.a i = 0) (hC : ∀ i,C.a i = 0) :
    ∃ H : ℝ, ∃ b : ℕ, 0 ≤ H ∧
      ∀ {t x y z w : ℂ} {M N : ℕ}, x ≠ 0 → y ≠ 0 → 0 < M → 0 < N →
        Correspondence M x y → Correspondence N z w → ¬Correspondence 1 x y →
        X.On t x⁻¹ → Y.On t y⁻¹ → R.On t (y/x) →
        A.On t (x*(y-x-a)) → B.On t (x*(z-x-e)) → C.On t (x*(w-x-((e:ℂ)+d))) →
        IsAlgebraic ℚ t ∧ ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (v : K),
          (v:ℂ) = t → absoluteHeight v ≤ H*(1 + Real.log (↑(max M N):ℝ))^b := by
  obtain ⟨k,hk⟩ := h
  obtain ⟨U,hu,fx⟩ := TwoPoles.fiber_exp isAlgebraic_zero X hX
  obtain ⟨V,_,fa⟩ := TwoPoles.fiber_exp isAlgebraic_zero A hA
  obtain ⟨S,_,fb⟩ := TwoPoles.fiber_exp isAlgebraic_zero B hB
  obtain ⟨T,_,fc⟩ := TwoPoles.fiber_exp isAlgebraic_zero C hC
  let W := max (max U V) (max S T)
  have hW : 1 ≤ W := hu.trans ((le_max_left ..).trans (le_max_left ..))
  obtain ⟨D,n,hD,hden⟩ := Fiber.denominator_unity X Y R zero_lt_one zero_lt_one hX hY hR
  have hD' := Real.log_nonneg (Nat.one_le_cast.mpr hD : 1 ≤ (D:ℝ))
  refine ⟨Real.log D + n + W*2^k,k+1,by positivity,?_⟩
  intro t x y z w M N hx hy hM hN h₁ h₂ he xt yt rt ht ut vt
  let L := 1 + Real.log (↑(max M N):ℝ)
  have hL : 1 ≤ L := le_add_of_nonneg_right (Real.log_nonneg (Nat.one_le_cast.mpr (hM.trans_le (le_max_left ..))))
  have hm : Real.log (M:ℝ) ≤ Real.log (↑(max M N):ℝ) :=
    Real.log_le_log (by positivity) (Nat.cast_le.mpr (le_max_left ..))
  have hn : Real.log (N:ℝ) ≤ Real.log (↑(max M N):ℝ) :=
    Real.log_le_log (by positivity) (Nat.cast_le.mpr (le_max_right ..))
  have hlog : 1 ≤ 2 + Real.log M + Real.log N := by
    linarith only [Real.log_nonneg (Nat.one_le_cast.mpr hM : 1 ≤ (M:ℝ)),
      Real.log_nonneg (Nat.one_le_cast.mpr hN : 1 ≤ (N:ℝ))]
  have hs := one_le_pow₀ hlog (n:=k)
  have hb {G : ℝ} (hG : G ≤ W) :
      Real.exp (G*(2 + Real.log M + Real.log N)^k) ≤ Real.exp (W*(2*L)^k) := by
    refine Real.exp_le_exp.mpr (mul_le_mul hG (pow_le_pow_left₀ (by positivity) ?_ k)
      (by positivity) (by positivity))
    unfold L
    linarith only [hm,hn]
  have ho (σ : ℂ ≃+* ℂ) : ‖σ t‖ ≤ Real.exp (W*(2*L)^k) := by
    have hv := hk _ _ _ _ M N ((map_ne_zero σ).mpr hx) hM hN (h₁.map hM σ) (h₂.map hN σ)
    simp only [mul_max_of_nonneg _ _ (Real.exp_nonneg _),le_max_iff] at hv
    rcases hv with (hv | hv) | (hv | hv)
    · exact (fx σ hs xt (by simpa using hv)).trans (hb (by simp [W]))
    · exact (fa σ hs ht (by simpa using hv)).trans (hb (by simp [W]))
    · exact (fb σ hs ut (by simpa using hv)).trans (hb (by simp [W]))
    exact (fc σ hs vt (by simpa using hv)).trans (hb (by simp [W]))
  have ht' := algebraic_of_bounded_conjugates ho
  have hd := hden ht' hM hx hy xt yt (by simpa only [pow_one] using rt) h₁ he
  refine ⟨ht',fun K _ v hv => ?_⟩
  rw [←hv] at hd ho
  refine (height_of_orbit K v (mul_pos hD (pow_pos hM _)) hd (by positivity) ho).trans ?_
  change Real.log (↑(D*M^n):ℝ) + W*(2*L)^k ≤ (Real.log D + n + W*2^k)*L^(k+1)
  rw [Nat.cast_mul,Nat.cast_pow,Real.log_mul (by positivity) (by positivity),Real.log_pow,
    mul_pow,←mul_assoc,add_mul,add_mul]
  have hL' : L ≤ L^(k+1) := by simpa using pow_le_pow_right₀ hL (Nat.succ_pos k)
  exact add_le_add (add_le_add (le_mul_of_one_le_right hD' (hL.trans hL'))
    (mul_le_mul_of_nonneg_left ((hm.trans (le_add_of_nonneg_left zero_le_one)).trans hL') (by positivity)))
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hL (Nat.le_succ k)) (by positivity))

end
end ZilberPink.Legendre.CM.TripleCusp

/-!
## Separation at a simultaneous cusp
-/
namespace ZilberPink.Legendre.CM.TripleCusp
open Filter Topology Node TwoPoles RatioLog PoleLimits Coordinates.UpperCharts
noncomputable section

variable {I : Type} {U : Ultrafilter I} {F : Filter I} {b : I → ℕ}
    {a e d : ℚ}

private theorem correction_limit {x u : I → ℂ} {z : ℂ} (hn : ∀ᶠ i in F,x i ≠ 0)
    (hx : Tendsto (fun i => (x i)⁻¹) F (𝓝 0))
    (hu : Tendsto (fun i => x i*(u i-z)) F (𝓝 0)) : Tendsto u F (𝓝 z) := by
  refine tendsto_sub_nhds_zero_iff.mp ?_
  have h := hx.mul hu
  rw [zero_mul] at h
  exact h.congr' (hn.mono fun i hi => inv_mul_cancel_left₀ hi _)

private def length (M N : ℕ) := 2 + Real.log M + Real.log N

private def shiftError (a e d : ℚ) (x y z w : ℂ) :=
  max (max ‖x⁻¹‖ ‖x*(y-x-a)‖) (max ‖x*(z-x-e)‖ ‖x*(w-x-((e:ℂ)+d))‖)

private theorem rapidly_approaching (h : ¬ ShiftBound a e d) :
    ∃ (U : Ultrafilter ℕ) (x y z w : ℕ → ℂ) (M N : ℕ → ℕ),
      Tendsto (fun i => ‖x i‖) U atTop ∧
      (∀ i,x i ≠ 0 ∧ 0 < M i ∧ 0 < N i ∧ Correspondence (M i) (x i) (y i) ∧
        Correspondence (N i) (z i) (w i)) ∧
      Rapid U (fun i => length (M i) (N i)) (fun i => shiftError a e d (x i) (y i) (z i) (w i)) := by
  unfold ShiftBound at h
  push Not at h
  choose x y z w M N hx hM hN h₁ h₂ he using fun i => h (i+i)
  let L i := length (M i) (N i)
  let u i := shiftError a e d (x i) (y i) (z i) (w i)
  have ht i : ‖(x i)⁻¹‖ ≤ u i := (le_max_left ..).trans (le_max_left ..)
  have hu i := (norm_pos_iff.mpr (inv_ne_zero (hx i))).trans_le (ht i)
  have hL i : 2 ≤ L i := by
    have h₃ := Real.log_nonneg (Nat.one_le_cast.mpr (hM i))
    have h₄ := Real.log_nonneg (Nat.one_le_cast.mpr (hN i))
    unfold L length
    linarith only [h₃,h₄]
  have hL' i : 1 ≤ L i := one_le_two.trans (hL i)
  have he' (i : ℕ) : Real.exp ((i:ℝ)*L i ^ i) < (u i)⁻¹ := by
    rw [←one_div,lt_div_iff₀ (hu i)]
    have hg : (i:ℝ) ≤ (2:ℝ)^i := by exact_mod_cast (Nat.lt_two_pow_self (n:=i)).le
    have hp : (i:ℝ)*L i ^ i ≤ L i^(i+i) := by
      rw [pow_add]
      exact mul_le_mul_of_nonneg_right (hg.trans (pow_le_pow_left₀ zero_le_two (hL i) _))
        (pow_nonneg (zero_le_one.trans (hL' i)) _)
    exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hp) (hu i).le).trans_lt (he i)
  let U := Ultrafilter.of (atTop : Filter ℕ)
  have hl : Tendsto (fun i => ‖x i‖) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_ (tendsto_natCast_atTop_atTop (R:=ℝ))
    refine .of_forall fun i => ?_
    have hg := (Real.exp_le_exp.mpr (le_mul_of_one_le_right
      (Nat.cast_nonneg i) (one_le_pow₀ (hL' i) (n:=i)))).trans (he' i).le
    have hv := inv_anti₀ (norm_pos_iff.mpr (inv_ne_zero (hx i))) (ht i)
    rw [norm_inv,inv_inv] at hv
    linarith only [hg,hv,Real.add_one_le_exp (i:ℝ)]
  refine ⟨U,x,y,z,w,M,N,hl.mono_left (Ultrafilter.of_le _),fun i =>
    ⟨hx i,hM i,hN i,h₁ i,h₂ i⟩,?_⟩
  intro C s
  simpa only [inv_inv] using ((rapid_sequence L _ hL' he') C s).mono_left (Ultrafilter.of_le _)

/-- Uniform separation for two disjoint modular correspondences. -/
theorem shiftBound (ha : a ≠ 0) (hd : d ≠ 0) (he : e ≠ 0) (hed : e+d ≠ 0) :
    ShiftBound a e d := by
  by_contra hh
  obtain ⟨U,x,y,z,v,M,N,hx,hg,h⟩ := rapidly_approaching hh
  let L := fun i => length (M i) (N i)
  let Y := fun i => y i - x i
  let Z := fun i => z i - x i
  let V := fun i => v i - x i
  have hn : ∀ᶠ i in (U : Filter ℕ),x i ≠ 0 := .of_forall fun i => (hg i).1
  have aux (s : ℕ → ℂ) (hu : ∀ i,‖s i‖ ≤ shiftError a e d (x i) (y i) (z i) (v i)) :
      Rapid U L (fun i => ‖s i‖) :=
    h.mono (.of_forall fun i => norm_nonneg _) (.of_forall hu)
  have hs := aux (fun i => (x i)⁻¹) (fun _ => (le_max_left ..).trans (le_max_left ..))
  have hy := aux (fun i => x i*(Y i-a)) (fun _ => (le_max_right ..).trans (le_max_left ..))
  have hz := aux (fun i => x i*(Z i-e)) (fun _ => (le_max_left ..).trans (le_max_right ..))
  have hv := aux (fun i => x i*(V i-((e:ℂ)+d))) (fun _ => (le_max_right ..).trans (le_max_right ..))
  have hl {s : ℕ → ℂ} {r : ℂ} (hr : Rapid U L (fun i => ‖x i*(s i-r)‖)) :
      Tendsto s U (𝓝 r) :=
    correction_limit hn (tendsto_zero_iff_norm_tendsto_zero.mpr hs.limit)
      (tendsto_zero_iff_norm_tendsto_zero.mpr hr.limit)
  obtain ⟨t,ht,ht₀,hj⟩ := rational_cusp
  have hM : ∀ᶠ i in (U : Filter ℕ),0 < M i ∧ Correspondence (M i) (x i) (x i+Y i) := by
    refine .of_forall fun i => ⟨(hg i).2.1,?_⟩
    simpa [Y] using (hg i).2.2.2.1
  have hN : ∀ᶠ i in (U : Filter ℕ),0 < N i ∧ Correspondence (N i) (x i+Z i) (x i+V i) := by
    refine .of_forall fun i => ⟨(hg i).2.2.1,?_⟩
    simpa [Z,V] using (hg i).2.2.2.2
  obtain ⟨b,w,hw,hb,hX,hD⟩ := paired_data hx ht.analytic ht₀ hj (hl hy) (hl hz) (hl hv) hM hN
  have hs' := Tiny.of_rapid hs hb
  have h₀ : Tiny U b (fun i => x i*((0:ℂ)-0)) := by intro n; simp
  have hY := Tiny.of_rapid hy hb
  have hZ := Tiny.of_rapid hz hb
  have hV := Tiny.of_rapid hv hb
  have jA := translate_jet ht.analytic ht₀ hn hs' (u:=0) (U:=fun _ => 0) h₀ hY
  have jE := translate_jet ht.analytic ht₀ hn hs' (u:=0) (U:=fun _ => 0) h₀ hZ
  have jD := translate_jet ht.analytic ht₀ hn hs' hZ hV
  simp only [add_zero,sub_zero,zero_pow (by decide : 2 ≠ 0)] at jA jE
  simp only [add_sub_cancel_left] at jD
  have hA₀ : (0:ℂ) ≠ a := by exact_mod_cast ha.symm
  have hD₀ : (e:ℂ) ≠ e+d := by simpa using hd
  have alg (r : ℚ) : IsAlgebraic ℚ (r:ℂ) := by simpa using isAlgebraic_algebraMap (A:=ℂ) r
  obtain ⟨X⟩ := hX jA.2.1 (jA.2.2 hA₀)
  obtain ⟨D⟩ := hD jD.2.1 (jD.2.2 hD₀)
  exact X.translated_obstruction D κ_ne hw hs' (hn.mono fun _ h => inv_ne_zero h)
    (alg a) (alg e) (alg d) (by simp) (by simp) (by simp)
    (by exact_mod_cast he) (by exact_mod_cast hed) jA.1 jE.1 jD.1

end
end ZilberPink.Legendre.CM.TripleCusp
