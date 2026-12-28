import ZilberPink.ModularCusp.QuadraticJets
import ZilberPink.NodeHeckeInvariant

/-!
# The obstruction at a cusp for two disjoint isogeny relations
-/

/-!
## Cusp logarithms of two translates

After removing the vanishing factor at the cusp, the first
derivative depends only on the two shifts and the first
derivative of the analytic unit in the nome.
-/

namespace ZilberPink.Legendre.CM.TripleCusp
open Topology Filter TwoPoles
noncomputable section

namespace TranslateJet

private theorem expand (f : ℂ → ℂ) (z : ℂ) : f z = f 0 + z * dslope f 0 z := by
  have h := sub_smul_dslope f 0 z
  simp only [sub_zero,smul_eq_mul] at h
  rw [h,add_sub_cancel]

private def L := dslope (fun z : ℂ => Complex.log (1+z)) 0

private theorem analytic_L : AnalyticAt ℂ L 0 :=
  Node.analytic_dslope ((analyticAt_const.add analyticAt_id).clog (by simp))

private theorem L_zero : L 0 = 1 := by
  rw [L,dslope_same]
  simpa using (((hasDerivAt_id (0:ℂ)).const_add 1).clog (by simp)).deriv

private theorem L_deriv : deriv L 0 = -1/2 := by
  have he : (fun z : ℂ => z*L z) = fun z => Complex.log (1+z) := by
    funext z
    simpa [L] using (expand (fun y => Complex.log (1+y)) z).symm
  have hs : ∀ᶠ z : ℂ in 𝓝 0,1+z ∈ Complex.slitPlane :=
    (continuousAt_const.add continuousAt_id).eventually (Complex.isOpen_slitPlane.mem_nhds (by simp))
  have hh : (fun z => L z + z * deriv L z) =ᶠ[𝓝 0] (fun z => (1+z)⁻¹) := by
    filter_upwards [analytic_L.eventually_analyticAt,hs] with z hz hsl
    have ht := (hasDerivAt_id z).mul hz.differentiableAt.hasDerivAt
    change HasDerivAt (fun z => z*L z) _ z at ht
    rw [he] at ht
    simpa using ht.unique (((hasDerivAt_id z).const_add 1).clog hsl)
  have h₁ := analytic_L.differentiableAt.hasDerivAt.add
    ((hasDerivAt_id (0:ℂ)).mul analytic_L.deriv.differentiableAt.hasDerivAt)
  have h₂ := ((hasDerivAt_id (0:ℂ)).const_add 1).inv (by simp)
  have h := h₁.unique (h₂.congr_of_eventuallyEq hh)
  simp at h
  linear_combination h / 2

private def arg (u z : ℂ) := z/(1+z*u)
private def q (t : ℂ → ℂ) (u z : ℂ) := u + dslope (fun x => (t x)⁻¹) 0 (arg u z)
private def E (t : ℂ → ℂ) (u v z : ℂ) := (q t v z - q t u z) / (1+z*q t u z)
private def G (t : ℂ → ℂ) (u v z : ℂ) := E t u v z * L (z*E t u v z)

variable {t : ℂ → ℂ} (ht : AnalyticAt ℂ t 0) (ht₀ : t 0 = 1)

include ht ht₀ in
private theorem q_jet (u : ℂ) :
    AnalyticAt ℂ (q t u) 0 ∧ q t u 0 = u-deriv t 0 ∧
      deriv (q t u) 0 = deriv (dslope (fun x => (t x)⁻¹) 0) 0 := by
  let d := dslope (fun x => (t x)⁻¹) 0
  have hd : AnalyticAt ℂ d 0 := Node.analytic_dslope (ht.inv (by simp [ht₀]))
  have ha : AnalyticAt ℂ (arg u) 0 :=
    analyticAt_id.div (analyticAt_const.add (analyticAt_id.mul analyticAt_const)) (by simp)
  have h₀ : arg u 0 = 0 := by simp [arg]
  refine ⟨analyticAt_const.add (hd.comp_of_eq ha h₀),?_,?_⟩
  · have he := (ht.differentiableAt.hasDerivAt.inv (by simp [ht₀])).deriv
    change deriv (fun x => (t x)⁻¹) 0 = _ at he
    simp [q,h₀,dslope_same,he,ht₀,sub_eq_add_neg]
  have hh : HasDerivAt (arg u) 1 0 := by
    have hx := hasDerivAt_id (0:ℂ)
    simpa [arg] using hx.div ((hx.mul_const u).const_add 1) (by simp)
  have hh' := ((hd.differentiableAt.hasDerivAt.comp_of_eq _ hh h₀.symm).const_add u).deriv
  simpa only [mul_one] using hh'

include ht ht₀ in
private theorem G_jet (u v : ℂ) :
    AnalyticAt ℂ (G t u v) 0 ∧ G t u v 0 = v-u ∧
      deriv (G t u v) 0 = deriv t 0*(v-u) - (v^2-u^2)/2 := by
  obtain ⟨ha,h₀,h₁⟩ := q_jet ht ht₀ u
  obtain ⟨hb,j₀,j₁⟩ := q_jet ht ht₀ v
  have hE : AnalyticAt ℂ (E t u v) 0 :=
    (hb.sub ha).div (analyticAt_const.add (analyticAt_id.mul ha)) (by simp)
  have he₀ : E t u v 0 = v-u := by simp [E,h₀,j₀]
  refine ⟨hE.mul (analytic_L.comp_of_eq (analyticAt_id.mul hE) (by simp)),by simp [G,he₀,L_zero],?_⟩
  have h := hasDerivAt_id (0:ℂ)
  have hu := ha.differentiableAt.hasDerivAt
  have hv := hb.differentiableAt.hasDerivAt
  have he := ((hv.sub hu).div ((h.mul hu).const_add 1) (by simp)).deriv
  change deriv (E t u v) 0 = _ at he
  have hx := hE.differentiableAt.hasDerivAt
  have hy := (hx.mul (analytic_L.differentiableAt.hasDerivAt.comp_of_eq _ (h.mul hx) (by simp))).deriv
  change deriv (G t u v) 0 = _ at hy
  rw [hy,he]
  simp [h₀,j₀,h₁,j₁,he₀,L_zero,L_deriv]
  ring

include ht ht₀ in
private theorem analytic_q (u : ℂ) :
    AnalyticAt ℂ (fun p : ℂ × ℂ => q t p.1 p.2) (u,0) := by
  have ha : AnalyticAt ℂ (fun p : ℂ × ℂ => arg p.1 p.2) (u,0) :=
    analyticAt_snd.div (analyticAt_const.add (analyticAt_snd.mul analyticAt_fst)) (by simp)
  exact analyticAt_fst.add ((Node.analytic_dslope (ht.inv (by simp [ht₀]))).comp_of_eq ha (by simp [arg]))

include ht ht₀ in
private theorem analytic_G (u v : ℂ) :
    AnalyticAt ℂ (fun p : (ℂ × ℂ) × ℂ => G t p.1.1 p.1.2 p.2) ((u,v),0) := by
  have ha : AnalyticAt ℂ (fun p : (ℂ × ℂ) × ℂ => q t p.1.1 p.2) ((u,v),0) :=
    (analytic_q ht ht₀ u).comp_of_eq ((analyticAt_fst.comp analyticAt_fst).prod analyticAt_snd) rfl
  have hb : AnalyticAt ℂ (fun p : (ℂ × ℂ) × ℂ => q t p.1.2 p.2) ((u,v),0) :=
    (analytic_q ht ht₀ v).comp_of_eq ((analyticAt_snd.comp analyticAt_fst).prod analyticAt_snd) rfl
  have he : AnalyticAt ℂ (fun p : (ℂ × ℂ) × ℂ => E t p.1.1 p.1.2 p.2) ((u,v),0) :=
    (hb.sub ha).div (analyticAt_const.add (analyticAt_snd.mul ha)) (by simp)
  exact he.mul (analytic_L.comp_of_eq (analyticAt_snd.mul he) (by simp))

include ht ht₀ in
private theorem unit_ratio (u₀ : ℂ) :
    ∀ᶠ p : ℂ × ℂ in 𝓝 (u₀,0), 1+p.2*q t p.1 p.2 ≠ 0 ∧ 1+p.2*p.1 ≠ 0 ∧
      1+p.2*q t p.1 p.2 = (1+p.2*p.1) / t (arg p.1 p.2) := by
  have hq : ContinuousAt (fun p : ℂ × ℂ => 1+p.2*q t p.1 p.2) (u₀,0) :=
    continuousAt_const.add (continuousAt_snd.mul (analytic_q ht ht₀ u₀).continuousAt)
  have hu : ContinuousAt (fun p : ℂ × ℂ => 1+p.2*p.1) (u₀,0) := by fun_prop
  filter_upwards [hq.eventually_ne (show 1+0*q t u₀ 0 ≠ 0 by simp),
    hu.eventually_ne (show 1+0*u₀ ≠ 0 by simp)] with p hz hn
  obtain ⟨u,z⟩ := p
  refine ⟨hz,hn,?_⟩
  rw [div_eq_mul_inv, expand (fun y => (t y)⁻¹) (arg u z)]
  simp only [ht₀,inv_one,q]
  have he : (1+z*u) * arg u z = z := mul_div_cancel₀ _ hn
  rw [mul_add (1+z*u),←mul_assoc,he]
  ring

private theorem regular {u v z : ℂ} (hn : z ≠ 0)
    (hu : 1+z*q t u z ≠ 0 ∧ 1+z*u ≠ 0 ∧ 1+z*q t u z = (1+z*u)/t (arg u z))
    (hv : 1+z*q t v z ≠ 0 ∧ 1+z*v ≠ 0 ∧ 1+z*q t v z = (1+z*v)/t (arg v z)) :
    cuspTerm t 1 1 (z⁻¹+u) (z⁻¹+v) = z * G t u v z := by
  have hw (w : ℂ) : z⁻¹+w = (1+z*w)/z := by field_simp
  have ha (w : ℂ) : (z⁻¹+w)⁻¹ = arg w z := by rw [hw,inv_div]; rfl
  have he : 1+z*E t u v z = (1+z*q t v z)/(1+z*q t u z) := by
    unfold E
    field_simp [hu.1]
    ring
  have hlog := expand (fun y : ℂ => Complex.log (1+y)) (z*E t u v z)
  simp only [add_zero,Complex.log_one,zero_add,mul_assoc] at hlog
  change _ = z * G t u v z at hlog
  rw [←hlog,he,hu.2.2,hv.2.2,cuspTerm]
  simp only [pow_one,ha]
  rw [hw u,hw v]
  congr 1
  field_simp

end TranslateJet
open TranslateJet
variable {t : ℂ → ℂ} (ht : AnalyticAt ℂ t 0) (ht₀ : t 0 = 1)
variable {I : Type} {F : Filter I} {b : I → ℕ} {x : I → ℂ}

theorem Scale.of_limit {a : ℂ} (ht : Tendsto x F (𝓝 a)) : Scale F b x := by
  apply (Scale.const (‖a‖+1 : ℝ)).mono
  rw [Complex.norm_real,Real.norm_of_nonneg (by positivity)]
  exact ht.norm.eventually (eventually_le_nhds (lt_add_one _))

theorem translate_limit {U : I → ℂ} {u : ℂ} (hx : ∀ᶠ i in F,x i ≠ 0)
    (hs : Tiny F b (fun i => (x i)⁻¹)) (hU : Tiny F b (fun i => x i*(U i-u))) :
    Tendsto U F (𝓝 u) := by
  have ht := (hs.limit.mul hU.limit).add_const u
  rw [zero_mul,zero_add] at ht
  exact ht.congr' (hx.mono fun i hi => by simp [hi])

include ht ht₀ in
theorem translate_jet {u v : ℂ} {U V : I → ℂ}
    (hx : ∀ᶠ i in F,x i ≠ 0) (hs : Tiny F b (fun i => (x i)⁻¹))
    (hU : Tiny F b (fun i => x i*(U i-u))) (hV : Tiny F b (fun i => x i*(V i-v))) :
    let A i := cuspTerm t 1 1 (x i+U i) (x i+V i)
    Tiny F b (fun i => (A i / (x i)⁻¹ - (v-u)) / (x i)⁻¹ -
      (deriv t 0*(v-u) - (v^2-u^2)/2)) ∧ Tiny F b A ∧
      (u ≠ v → ∀ᶠ i in F,A i ≠ 0) := by
  intro A
  let s i := (x i)⁻¹
  let g := G t u v
  let gl i := G t (U i) (V i) (s i)
  let d := dslope g 0
  obtain ⟨h,h₀,h₁⟩ := G_jet ht ht₀ u v
  have hu := translate_limit hx hs hU
  have hv := translate_limit hx hs hV
  have hr := (hu.prodMk_nhds hv).prodMk_nhds hs.limit
  have hf : ∀ᶠ i in F,s i ≠ 0 ∧ A i = s i * gl i := by
    filter_upwards [hx,(hu.prodMk_nhds hs.limit).eventually (unit_ratio ht ht₀ u),
      (hv.prodMk_nhds hs.limit).eventually (unit_ratio ht ht₀ v)] with i hi he he'
    exact ⟨inv_ne_zero hi,by simpa only [inv_inv] using regular (inv_ne_zero hi) he he'⟩
  have ha := analytic_G ht ht₀ u v
  have hg := ha.continuousAt.tendsto.comp hr
  change Tendsto gl F (𝓝 (G t u v 0)) at hg
  rw [h₀] at hg
  have hΔ : Tiny F b (fun i => x i*(gl i-g (s i))) := by
    obtain ⟨K,T,hT,hK⟩ := ha.hasStrictFDerivAt.exists_lipschitzOnWith
    have ht' : Tendsto (fun i => ((u,v),s i)) F (𝓝 ((u,v),0)) :=
      tendsto_const_nhds.prodMk_nhds hs.limit
    intro n
    have hn := ((hU n).add (hV n)).const_mul (K:ℝ)
    simp only [add_zero,mul_zero] at hn
    refine squeeze_zero' (.of_forall fun _ => by positivity) ?_ hn
    filter_upwards [hr.eventually hT,ht'.eventually hT] with i hri hti
    have hj := hK.dist_le_mul _ hri _ hti
    rw [dist_prod_same_right,Prod.dist_eq] at hj
    simp only [dist_eq_norm] at hj
    have hh : ‖gl i-g (s i)‖ ≤ K * (‖U i-u‖+‖V i-v‖) :=
      hj.trans (mul_le_mul_of_nonneg_left (max_le (le_add_of_nonneg_right (norm_nonneg _))
        (le_add_of_nonneg_left (norm_nonneg _))) K.coe_nonneg)
    simp only [norm_mul]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (norm_nonneg _))
      (by positivity)).trans_eq (by ring)
  have hd := (Node.analytic_dslope (Node.analytic_dslope h)).continuousAt.tendsto.comp hs.limit
  refine ⟨((hs.mul (Scale.of_limit hd)).add hΔ).congr ?_,
    (hs.mul (Scale.of_limit hg)).congr (hf.mono fun _ hi => hi.2.symm),fun hn => ?_⟩
  · filter_upwards [hf] with i hi
    change s i * dslope d 0 (s i) + x i*(gl i-g (s i)) = (A i / s i - (v-u))/s i - _
    change g 0 = _ at h₀
    have h₂ : d 0 = deriv t 0*(v-u) - (v^2-u^2)/2 := (dslope_same g 0).trans h₁
    have hx' : x i = (s i)⁻¹ := (inv_inv _).symm
    rw [hi.2,mul_div_cancel_left₀ _ hi.1,expand g,h₀,←h₂,hx']
    change _ + _ * (gl i - (v-u+s i*d (s i))) = _
    rw [expand d (s i)]
    field_simp [hi.1]
    ring
  filter_upwards [hf,hg.eventually_ne (sub_ne_zero.mpr hn.symm)] with i hi hne
  rw [hi.2]
  exact mul_ne_zero hi.1 hne

end
end ZilberPink.Legendre.CM.TripleCusp

/-!
## Aligning lifts for two disjoint pairs
-/
namespace ZilberPink.Legendre.CM.TripleCusp
open Filter Topology Node TwoPoles RatioLog PoleLimits Coordinates.UpperCharts
noncomputable section

variable {I : Type} {U : Ultrafilter I} {F : Filter I} {b : I → ℕ}
    {w v A : I → ℂ} {t : ℂ → ℂ}

/-- Change the real origin for a lift and its quadratic. -/
theorem PoleData.move {κ : ℂ} (X : PoleData F b v A κ) (j : ℤ)
    (he : ∀ᶠ i in F,w i = v i + j) : Nonempty (PoleData F b w A κ) := by
  have hj : BitBound (fun _ => (j:ℂ)) b :=
    BitBound.const (by simpa using isAlgebraic_algebraMap (A := ℂ) (j:ℚ))
  let H i := X.H i - j
  let B i := X.B i - (j:ℂ) - j
  let C i := X.C i - (X.B i - j)*j
  have hH i : (H i).im = 0 := by simp [H,X.h_im]
  have hB i : (B i).im = 0 := by simp [B,X.b_im]
  have hC i : (C i).im = 0 := by simp [C,Complex.mul_im,X.b_im,X.c_im]
  refine ⟨⟨B,C,H,(X.b_bits.sub hj).sub hj,X.c_bits.sub ((X.b_bits.sub hj).mul hj),
    X.h_bits.sub hj,hB,hC,hH,?_,?_⟩⟩
  · filter_upwards [X.eqn,he] with i hi he
    rw [he]
    unfold B C H monic
    unfold monic at hi
    linear_combination hi
  obtain ⟨n,hn⟩ := X.scale.add (Scale.bits hj)
  exact ⟨n,(he.and hn).mono fun i hi => hi.1.symm ▸ hi.2⟩

open private shift from ZilberPink.ModularCusp.Periods in
theorem link_origins {x y : I → ℂ}
    (hw : ∀ᶠ i in (U : Filter I), q (w i) = (x i)⁻¹ * t (x i)⁻¹ ∧ Andre.j (w i) = x i ∧ Strip (w i))
    (hv : ∀ᶠ i in (U : Filter I), q (v i) = (y i)⁻¹ * t (y i)⁻¹ ∧ Andre.j (v i) = y i ∧ Strip (v i)) :
    ∃ j : ℤ, ∀ᶠ i in (U : Filter I), w i - cuspTerm t 1 1 (x i) (y i)/κ = v i + j := by
  have hs : ∀ᶠ i in (U : Filter I),∃ j : ↥(Finset.Icc (-3:ℤ) 3),
      w i - cuspTerm t 1 1 (x i) (y i)/κ = v i + (j:ℤ) := by
    filter_upwards [hw,hv] with i h₁ h₂
    obtain ⟨s,hb,h⟩ := shift Nat.zero_lt_one 1 h₁.2.2 h₂.2.2 h₁.1 h₂.1
    refine ⟨⟨s,Finset.mem_Icc.mpr (abs_le.mp hb)⟩,?_⟩
    simp only [Nat.cast_one,one_mul,div_one] at h
    rw [h,mul_div_cancel_left₀ _ κ_ne,sub_sub_cancel]
  obtain ⟨j,hj⟩ := Ultrafilter.eventually_exists_iff.mp hs
  exact ⟨j,hj⟩

open private bit_cap from ZilberPink.ModularCusp.QuadraticJets in
theorem paired_bits (w p v z : ℂ) (M N : ℕ) (P Q : MatZ) :
    ∃ b : ℕ, (∀ i j, |P i j| ≤ 2^b) ∧ (∀ i j, |Q i j| ≤ 2^b) ∧ M ≤ 2^b ∧ N ≤ 2^b ∧
    (Lift w p M P → Lift v z N Q →
      (b:ℝ)+1 ≤ (7/Real.log 2+2)*(2+Real.log M+Real.log N)) := by
  obtain ⟨b,hP,_,hM,_,hb⟩ := bit_cap w p p M M P P
  obtain ⟨c,hQ,_,hN,_,hc⟩ := bit_cap v z z N N Q Q
  have hi (k : ℕ) (h : k ≤ b+c) : (2:ℤ)^k ≤ 2^(b+c) :=
    pow_le_pow_right₀ (by norm_num) h
  have hn (k : ℕ) (h : k ≤ b+c) : (2:ℕ)^k ≤ 2^(b+c) :=
    pow_le_pow_right₀ (by norm_num) h
  refine ⟨b+c, fun i j => (hP i j).trans (hi _ (by omega)),
    fun i j => (hQ i j).trans (hi _ (by omega)),hM.trans (hn _ (by omega)),
    hN.trans (hn _ (by omega)),fun x y => ?_⟩
  rw [max_self] at hb hc
  rw [Nat.cast_add]
  linarith only [hb x x,hc y y]

open private choose_lift from ZilberPink.ModularCusp.Periods in
theorem translated_lift (ht : AnalyticAt ℂ t 0) (ht₀ : t 0 = 1)
    (hj : ∀ᶠ s in 𝓝 0,∀ z : ℂ,0 < z.im → q z = s*t s → Andre.j z = s⁻¹)
    {x : I → ℂ} (hx : Tendsto (fun i => ‖x i‖) U atTop) {c : ℂ} {u : I → ℂ} (hu : Tendsto u U (𝓝 c)) :
    ∃ w : I → ℂ,Tendsto (fun i => (w i).im) U atTop ∧
      ∀ᶠ i in (U : Filter I),q (w i) = (x i+u i)⁻¹*t (x i+u i)⁻¹ ∧
        Andre.j (w i) = x i+u i ∧ Strip (w i) := by
  have hy : Tendsto (fun i => ‖x i+u i‖) U atTop := by
    refine tendsto_atTop.mpr fun r => ?_
    filter_upwards [hx.eventually (eventually_ge_atTop (r+‖c‖+1)),
      hu.norm.eventually (gt_mem_nhds (lt_add_one ‖c‖))] with i hi hc
    have hf := norm_sub_le (x i+u i) (u i)
    rw [add_sub_cancel_right] at hf
    linarith only [hi,hf,hc]
  refine choose_lift ht ht₀ hj ((hy.eventually (eventually_gt_atTop 0)).mono
    fun _ h => norm_pos_iff.mp h) (tendsto_zero_iff_norm_tendsto_zero.mpr ?_)
  simpa only [norm_inv,Function.comp_def] using tendsto_inv_atTop_zero.comp hy

open private choose_target from ZilberPink.ModularCusp.Periods in
theorem paired_data {x : I → ℂ} (hx : Tendsto (fun i => ‖x i‖) U atTop)
    (ht : AnalyticAt ℂ t 0) (ht₀ : t 0 = 1)
    (hj : ∀ᶠ s in 𝓝 0,∀ z : ℂ,0 < z.im → q z = s*t s → Andre.j z = s⁻¹)
    {a e c : I → ℂ} {a' e' c' : ℂ}
    (ha : Tendsto a U (𝓝 a')) (he : Tendsto e U (𝓝 e')) (hc : Tendsto c U (𝓝 c')) {M N : I → ℕ}
    (hM : ∀ᶠ i in (U : Filter I),0 < M i ∧ Correspondence (M i) (x i) (x i+a i))
    (hN : ∀ᶠ i in (U : Filter I),0 < N i ∧ Correspondence (N i) (x i+e i) (x i+c i)) :
    let A := fun i => cuspTerm t 1 1 (x i) (x i+a i)
    let E := fun i => cuspTerm t 1 1 (x i) (x i+e i)
    let D := fun i => cuspTerm t 1 1 (x i+e i) (x i+c i)
    ∃ (b : I → ℕ) (w : I → ℂ),Tendsto (fun i => (w i).im) U atTop ∧
      (∀ᶠ i in (U : Filter I),(b i:ℝ)+1 ≤ (7/Real.log 2+2)*(2+Real.log (M i)+Real.log (N i))) ∧
      (Tiny U b A → (∀ᶠ i in (U : Filter I),A i ≠ 0) → Nonempty (PoleData U b w A κ)) ∧
      (Tiny U b D → (∀ᶠ i in (U : Filter I),D i ≠ 0) →
        Nonempty (PoleData U b (fun i => w i - E i/κ) D κ)) := by
  intro A E D
  obtain ⟨w,hw,ew⟩ := translated_lift ht ht₀ hj hx (c:=0) tendsto_const_nhds
  simp only [add_zero] at ew
  obtain ⟨p,_,ep⟩ := translated_lift ht ht₀ hj hx ha
  obtain ⟨v,_,ev⟩ := translated_lift ht ht₀ hj hx he
  obtain ⟨z,_,ez⟩ := translated_lift ht ht₀ hj hx hc
  obtain ⟨P,s,_,hp⟩ := choose_target Nat.zero_lt_one 1 ew ep hM
  obtain ⟨Q,r,_,hq⟩ := choose_target Nat.zero_lt_one 1 ev ez hN
  obtain ⟨j,he⟩ := link_origins ew ev
  choose b hP hQ hM' hN' hb using fun i => paired_bits (w i) (p i) (v i) (z i) (M i) (N i) (P i) (Q i)
  refine ⟨b,w,hw,(hp.and hq).mono (fun i h => hb i h.1.1 h.2.1),?_,?_⟩
  · intro ht hn
    apply data_of_lift (p:=p) (n:=1) (s:=s) Nat.zero_lt_one κ_ne hP hM' _ ht
    filter_upwards [hp,hn] with i hi hn
    exact ⟨hi.1,by simpa only [Nat.cast_one,one_mul,div_one,delta] using hi.2,hn⟩
  intro ht hn
  have hy : Nonempty (PoleData U b v D κ) := by
    apply data_of_lift (p:=z) (n:=1) (s:=r) Nat.zero_lt_one κ_ne hQ hN' _ ht
    filter_upwards [hq,hn] with i hi hn
    exact ⟨hi.1,by simpa only [Nat.cast_one,one_mul,div_one,delta] using hi.2,hn⟩
  exact hy.some.move j he

end
end ZilberPink.Legendre.CM.TripleCusp

/-!
## Two pairs of poles with translated centers

After the monic quadratics coincide, their difference is affine
in the first center. Separation annihilates the first-order
coefficients. The common complex term of the second jets
then cancels, leaving a real slope at unbounded height.
-/

namespace ZilberPink.Legendre.CM.TripleCusp
open Filter Topology RatioLog
noncomputable section

variable {I : Type} {F : Filter I} {b : I → ℕ} {w s A E D : I → ℂ} {κ a e d r : ℂ}

open private PoleData.slope_le from ZilberPink.ModularCusp.QuadraticJets in
private theorem affine_vanish {f g : I → ℂ} (hf : BitBound f b) (hg : BitBound g b)
    (hfi : ∀ i,(f i).im = 0) (hgi : ∀ i,(g i).im = 0) (hw : ∀ᶠ i in F,1 ≤ (w i).im)
    (h : Tiny F b (fun i => f i*w i + g i)) : ∀ᶠ i in F, f i = 0 ∧ g i = 0 := by
  have ht : Tiny F b f := h.mono (hw.mono fun i hi => PoleData.slope_le (hfi i) (hgi i) hi)
  have hx := ht.vanish hf
  have hy : Tiny F b g := h.congr (hx.mono fun i hi => by simp only [hi,zero_mul,zero_add])
  exact hx.and (hy.vanish hg)

private theorem small_scale {f : I → ℂ} (h : Tiny F b f) : Scale F b f := by
  refine ⟨0,?_⟩
  filter_upwards [(tendsto_zero_iff_norm_tendsto_zero.mp h.limit).eventually
    (gt_mem_nhds zero_lt_one)] with i hi
  simpa only [zero_mul,pow_zero] using hi.le

private theorem first_jet (hs : Tiny F b s) (hn : ∀ᶠ i in F,s i ≠ 0)
    {p : ℂ} (h : Tiny F b (fun i => (A i / s i - a) / s i - p)) :
    Tiny F b (fun i => A i / s i - a) ∧ Scale F b (fun i => A i / s i) ∧ Tiny F b A := by
  have ht : Tiny F b (fun i => A i / s i - a) := by
    apply (hs.mul ((small_scale h).add (Scale.const p))).congr
    filter_upwards [hn] with i hi
    rw [sub_add_cancel,mul_div_cancel₀ _ hi]
  have hu : Scale F b (fun i => A i / s i) := by
    simpa only [sub_add_cancel] using (small_scale ht).add (Scale.const a)
  exact ⟨ht,hu,(hs.mul hu).congr (hn.mono fun i hi => mul_div_cancel₀ _ hi)⟩

namespace PoleData
variable (X : PoleData F b w A κ) (Y : PoleData F b (fun i => w i - E i/κ) D κ)

private def form (i : I) (p q v : ℂ) :=
  q*(2*w i+X.B i) + v*(w i+Y.H i) - p*(w i+X.H i)

private theorem form_tiny {p q v : I → ℂ} (hp : Tiny F b p) (hq : Tiny F b q) (hv : Tiny F b v) :
    Tiny F b (fun i => form X Y i (p i) (q i) (v i)) :=
  ((hq.mul (((Scale.const 2).mul X.scale).add (Scale.bits X.b_bits))).add
    (hv.mul (X.scale.add (Scale.bits Y.h_bits)))).sub (hp.mul (X.scale.add (Scale.bits X.h_bits)))

private theorem translated_equation (hk : κ ≠ 0) (hw : ∀ᶠ i in F,1 ≤ (w i).im)
    (ha : Tiny F b A) (he : Tiny F b E) (hd : Tiny F b D) :
    ∀ᶠ i in F, form X Y i (A i) (E i) (D i) = E i*(E i+D i)/κ := by
  have hy : Tiny F b (fun i => monic (Y.B i) (Y.C i) (w i)) := by
    have h := (he.mul (Scale.const κ⁻¹)).mul ((X.scale.add Y.scale).add (Scale.bits Y.b_bits))
    apply ((Y.small hk hd).add h).congr
    exact .of_forall fun i => by unfold monic; ring
  have hz : Tiny F b (fun i => (X.B i - Y.B i)*w i + (X.C i - Y.C i)) := by
    apply ((X.small hk ha).sub hy).congr
    exact .of_forall fun i => by unfold monic; ring
  have hc := affine_vanish (X.b_bits.sub Y.b_bits) (X.c_bits.sub Y.c_bits)
    (fun i => by simp [X.b_im,Y.b_im]) (fun i => by simp [X.c_im,Y.c_im]) hw hz
  filter_upwards [hc,X.eqn,Y.eqn] with i hi hx hy'
  rw [←sub_eq_zero.mp hi.1,←sub_eq_zero.mp hi.2] at hy'
  unfold monic at hx hy'
  unfold form
  field_simp at hy' ⊢
  linear_combination hy' - κ*hx

include X Y in
theorem translated_obstruction [F.NeBot] (hk : κ ≠ 0) (hw : Tendsto (fun i => (w i).im) F atTop)
    (hs : Tiny F b s) (hn : ∀ᶠ i in F,s i ≠ 0)
    (ha : IsAlgebraic ℚ a) (he : IsAlgebraic ℚ e) (hd : IsAlgebraic ℚ d)
    (hai : a.im = 0) (hei : e.im = 0) (hdi : d.im = 0)
    (he₀ : e ≠ 0) (hed₀ : e+d ≠ 0)
    (hA : Tiny F b (fun i => (A i / s i - a) / s i - (r*a - a^2/2)))
    (hE : Tiny F b (fun i => (E i / s i - e) / s i - (r*e - e^2/2)))
    (hD : Tiny F b (fun i => (D i / s i - d) / s i - (r*d - ((e+d)^2-e^2)/2))) : False := by
  obtain ⟨h₁,_,h₁'⟩ := first_jet hs hn hA
  obtain ⟨h₂,h₂b,h₂'⟩ := first_jet hs hn hE
  obtain ⟨h₃,_,h₃'⟩ := first_jet hs hn hD
  have hw' := hw.eventually (eventually_ge_atTop 1)
  have hz := translated_equation X Y hk hw' h₁' h₂' h₃'
  let c i := e*X.B i+d*Y.H i-a*X.H i
  have ht : Tiny F b (fun i => (e+e+d-a)*w i+c i) := by
    have hv := ((h₂'.add h₃').mul h₂b).mul (Scale.const κ⁻¹)
    apply (hv.sub (form_tiny X Y h₁ h₂ h₃)).congr
    filter_upwards [hz] with i hi
    unfold form at hi ⊢
    unfold c
    linear_combination -(s i)⁻¹ * hi
  have hb : BitBound c b :=
    (((BitBound.const he).mul X.b_bits).add ((BitBound.const hd).mul Y.h_bits)).sub
      ((BitBound.const ha).mul X.h_bits)
  have hh := affine_vanish (BitBound.const (((he.add he).add hd).sub ha)) hb
    (fun _ => by simp [hai,hei,hdi])
    (fun i => by simp [c,Complex.mul_im,hai,hei,hdi,X.b_im,X.h_im,Y.h_im]) hw' ht
  have heq : a = e+e+d := (sub_eq_zero.mp (hh.exists.choose_spec.1)).symm
  have hc : ∀ᶠ i in F,form X Y i a e d = 0 := by
    filter_upwards [hh] with i hi
    unfold form
    unfold c at hi
    linear_combination w i*hi.1 + hi.2
  let V i := form X Y i (-(a^2/2)) (-(e^2/2)) (-(((e+d)^2-e^2)/2))
  have h₂l : Tendsto (fun i => E i/s i) F (𝓝 e) := by
    simpa only [sub_add_cancel,zero_add] using h₂.limit.add_const e
  have h₃l : Tendsto (fun i => D i/s i) F (𝓝 d) := by
    simpa only [sub_add_cancel,zero_add] using h₃.limit.add_const d
  have hv : Tendsto V F (𝓝 (e*(e+d)/κ)) := by
    have h := ((h₂l.mul (h₂l.add h₃l)).div_const κ).sub (form_tiny X Y hA hE hD).limit
    rw [sub_zero] at h
    apply h.congr'
    filter_upwards [hz,hc] with i hi hj
    unfold V
    unfold form at hi hj ⊢
    linear_combination -((s i)⁻¹)^2 * hi + ((s i)⁻¹+r)*hj
  have hm : e*(e+d) ≠ 0 := mul_ne_zero he₀ hed₀
  have hmi : (e*(e+d)).im = 0 := by simp [Complex.mul_im,hei,hdi]
  have hmr : (e*(e+d)).re ≠ 0 := fun h => hm (Complex.ext h hmi)
  have hv' : Tendsto (fun i => (w i).im) F (𝓝 ((e*(e+d)/κ).im/(e*(e+d)).re)) := by
    refine (((Complex.continuous_im.tendsto _).comp hv).div_const _).congr' (.of_forall fun i => ?_)
    change (V i).im/(e*(e+d)).re = (w i).im
    rw [div_eq_iff hmr]
    have h : V i = e*(e+d)*w i - e^2/2*X.B i - ((e+d)^2-e^2)/2*Y.H i + a^2/2*X.H i := by
      unfold V form
      rw [heq]
      ring
    rw [h]
    simp [Complex.mul_im,pow_two,hai,hei,hdi,X.b_im,X.h_im,Y.h_im,mul_comm]
  exact not_tendsto_nhds_of_tendsto_atTop hw _ hv'

end PoleData
end
end ZilberPink.Legendre.CM.TripleCusp
