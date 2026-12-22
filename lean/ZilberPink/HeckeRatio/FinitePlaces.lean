import ZilberPink.HeckeRatio.Valuations
import ZilberPink.HeckeRatio.Locus
import ZilberPink.QuadraticSum.Divisors

/-!
# Height after clearing the finite places

The clearing multiplier may be any nonzero algebraic integer.
Only an upper bound for all its complex conjugates is used.
-/

namespace ZilberPink.Legendre.CM.DiscPart

open NumberField Precision.LineApprox Node.HeckeTarget
noncomputable section

theorem height_scaled (K : IntermediateField ℚ ℂ) [NumberField K] (t : K)
    (s : ℂ) (hs : s ≠ 0) (hi : IsIntegral ℤ s) (ht : IsIntegral ℤ (s*t))
    {H : ℝ} (hH : 0 ≤ H) (hb : ∀ σ : ℂ ≃+* ℂ, ‖σ s‖ * max ‖σ (t:ℂ)‖ 1 ≤ Real.exp H) :
    absoluteHeight t ≤ H := by
  let F := IntermediateField.adjoin ℚ {s}
  have : FiniteDimensional ℚ F := IntermediateField.adjoin.finiteDimensional hi.tower_top
  let E := K ⊔ F
  have : NumberField E := NumberField.of_module_finite ℚ _
  let j := (IntermediateField.inclusion (show K ≤ E from le_sup_left)).toRingHom
  let x : E := ⟨s,(show F ≤ E from le_sup_right) (IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _))⟩
  have hx : x ≠ 0 := fun h => hs (congrArg Subtype.val h)
  have ha (τ : E →+* ℂ) : ‖τ x‖ * max ‖τ (j t)‖ 1 ≤ Real.exp H * max ‖τ 1‖ 1 := by
    obtain ⟨σ,hσ⟩ := aut_embeddings (algebraMap E ℂ) τ
    rw [map_one,norm_one,max_self,mul_one,←hσ,←hσ]
    exact hb σ
  have hc (v : FinitePlace E) (y : E) (hy : IsIntegral ℤ (y:ℂ)) : v y ≤ 1 := by
    rw [←v.norm_embedding_eq]
    exact FinitePlace.norm_le_one E v.maximalIdeal
      ⟨y,(isIntegral_algebraMap_iff (algebraMap E ℂ).injective).mp hy⟩
  have hf (v : FinitePlace E) : v x * max (v (j t)) 1 ≤ max (v 1) 1 := by
    rw [map_one,max_self,mul_max_of_nonneg _ _ (apply_nonneg v x),←map_mul,mul_one]
    exact max_le (hc v _ ht) (hc v x hi)
  have h := height_of_local_ratio 1 (j t) x hx (Real.exp H) (Real.one_le_exp hH) ha hf
  rw [absoluteHeight_map] at h
  simpa [absoluteHeight] using h

theorem small_product {L ε : ℝ} (hL : 1 ≤ L) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N : ℕ, 0 < N →
      L * (L*(N:ℝ)^12)^N.divisors.card ≤ Real.exp (C*(N:ℝ)^ε) := by
  let δ := ε/2
  have hd : 0 < δ := half_pos hε
  obtain ⟨B,hB,h⟩ := divisor_bound δ hd
  have hl := Real.log_nonneg hL
  refine ⟨Real.log L+B*(Real.log L+12/δ),by positivity,fun N hn => ?_⟩
  have hN : 1 ≤ (N:ℝ) := Nat.one_le_cast.mpr hn
  have hp : 0 < (N:ℝ) := by positivity
  let u := (N:ℝ)^δ
  have hu : 1 ≤ u := Real.one_le_rpow hN hd.le
  have he : (N:ℝ)^ε = u*u := by rw [show ε = δ+δ by unfold δ;ring,Real.rpow_add hp]
  have hn' : Real.log N ≤ u/δ := (le_div_iff₀ hd).mpr (by
    unfold u
    rw [Real.rpow_def_of_pos hp]
    linarith only [Real.add_one_le_exp (Real.log (N:ℝ)*δ)])
  have hL' : Real.log (L*(N:ℝ)^12) ≤ (Real.log L+12/δ)*u := by
    rw [Real.log_mul (by positivity) (by positivity),Real.log_pow]
    have hh := le_mul_of_one_le_right hl hu
    calc
      _ ≤ Real.log L*u + 12*(u/δ) := by exact add_le_add hh (by norm_num only;gcongr)
      _ = _ := by ring
  have hL'' := Real.log_nonneg (one_le_mul_of_one_le_of_one_le hL (one_le_pow₀ hN (n:=12)))
  rw [←Real.log_le_iff_le_exp (by positivity),Real.log_mul (by positivity) (by positivity),Real.log_pow,he]
  calc
    _ ≤ Real.log L*(u*u)+(B*u)*((Real.log L+12/δ)*u) :=
      add_le_add (le_mul_of_one_le_right hl (one_le_mul_of_one_le_of_one_le hu hu))
        (mul_le_mul (h N) hL' hL'' (by positivity))
    _ = _ := by ring

end
end ZilberPink.Legendre.CM.DiscPart

/-!
# The local bound for a plane equation

The two pure top coefficients make the ratio bounded at a pole
and the initial polynomial nonzero. Excluding the diagonal as
a component supplies the fixed-ratio certificates.
-/

namespace ZilberPink.Legendre.CM.DiscPart.Plane

open Node.HeckeTarget Filter
open scoped Topology
noncomputable section

theorem branches (F : Curve) {d : ℕ} (ht : F.totalDegree ≤ d)
    (hδ : ∃ t : ℂ, MvPolynomial.aeval ![t,t] F ≠ 0) (l : Coeff) (hl : l ≠ 0) :
    Nonempty (Branch (equation F d) l) := by
  have hl' : (l:ℂ) ≠ 0 := by exact_mod_cast hl
  obtain ⟨z,w,v,hz,hw,hv,he,h,hn⟩ := fixed_branch F hδ l hl'
  refine ⟨⟨z,w,v,hz,hw,hv,he.trans_ne hl',h,fun hh => hn ?_⟩⟩
  filter_upwards [hh,self_mem_nhdsWithin,
    (hv.continuousAt.eventually_ne (he.trans_ne hl')).filter_mono nhdsWithin_le_nhds] with r hr h₁ h₂
  rw [equation_eval F ht h₁ h₂] at hr
  exact (mul_eq_zero.mp hr).resolve_left (pow_ne_zero _ (mul_ne_zero h₁ h₂))

theorem local_clear (F : Curve) {d : ℕ} (hd : 0 < d) (ht : F.totalDegree ≤ d)
    (h₁ : F.coeff (Finsupp.single 0 d) ≠ 0) (h₂ : F.coeff (Finsupp.single 1 d) ≠ 0)
    (hδ : ∃ t : ℂ, MvPolynomial.aeval ![t,t] F ≠ 0) :
    ∃ B : ℕ, 0 < B ∧ ∀ {N : ℕ} {A : MatZ} {z : ℂ}, 0 < N → A.det = N → 0 < z.im →
      MvPolynomial.aeval ![Delta.J z,Delta.J (frac A z)] F = 0 →
      ∀ V : ValuationSubring ℂ, (B:ℂ)*Delta.J z ∉ V →
        ∃ e ∈ N.divisors, (B:ℂ)*Delta.J z*factors (initial (equation F d)).roots e (multiplier N A z) ∈ V := by
  obtain ⟨D,_,hD,_,h⟩ := extreme_places F 0 1 (by decide) hd ht h₁
  let G := equation F d
  obtain ⟨E,hE,h'⟩ := Sample.factors_scaled hD (branches F ht hδ) (initial_ne F ht h₂)
  refine ⟨D*E,mul_pos hD hE,fun {N A z} hN hA hz he V hp => ?_⟩
  let x := Delta.J z
  let y := Delta.J (frac A z)
  let u := multiplier N A z
  have hxD : (D:ℂ)*x ∉ V := fun hh => hp (by
    rw [Nat.cast_mul,mul_right_comm];exact V.toSubring.mul_mem hh (natCast_mem _ E))
  have hxE : (E:ℂ)*x ∉ V := fun hh => hp (by
    rw [Nat.cast_mul,mul_assoc];exact V.toSubring.mul_mem (natCast_mem _ D) hh)
  have hx : x ∉ V := fun hh => hxD (V.toSubring.mul_mem (natCast_mem _ D) hh)
  have hf := (h _ he).1 V
  change ∀ a : ℂ, a ∈ V → a*y ∈ V → a*(D:ℂ)*x ∈ V at hf
  have hy : y ∉ V := fun hh => hxD (by simpa using hf 1 V.one_mem (by rwa [one_mul]))
  have hx₀ := pole_ne V hx
  have hy₀ := pole_ne V hy
  have hv : (D:ℂ)*x/y ∈ V := by
    rw [div_eq_mul_inv,mul_comm _ y⁻¹,←mul_assoc]
    exact hf y⁻¹ (V.nonunits_subset (inv_small V hy)) (by rw [inv_mul_cancel₀ hy₀];exact V.one_mem)
  have hh : (D:ℂ)*x/x ∈ V := by rw [mul_div_cancel_right₀ _ hx₀];exact natCast_mem _ _
  obtain ⟨e,he',hh⟩ := simultaneous hN hA hz V hxD hx hy hh hv
  have hr : ev x⁻¹ (x/y) G = 0 := by
    rw [equation_eval F ht (inv_ne_zero hx₀) (div_ne_zero hx₀ hy₀),
      show x⁻¹*(x/y)=y⁻¹ by field_simp,inv_inv,inv_inv,he,mul_zero]
  have hu : u ≠ 0 := by
    have ha : 0 < A.det := by rw [hA];exact_mod_cast hN
    exact mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hN.ne')) (div_ne_zero
      (Node.disc_ne (frac_pos ha hz)) (mul_ne_zero (pow_ne_zero _ (row_ne ha hz)) (Node.disc_ne hz)))
  let i : Sample G D := ⟨V,x,y,u,e,hu,hx,hy,hv,hr,hh⟩
  refine ⟨e,he',?_⟩
  rw [Nat.cast_mul,mul_assoc,mul_assoc]
  exact V.toSubring.mul_mem (natCast_mem _ D) (h' i hxE)

end
end ZilberPink.Legendre.CM.DiscPart.Plane

/-!
# Combining the valuation estimates

A divisor may depend on the valuation ring. Multiply the integral
factors for every divisor and every root of the initial equation.
The conjugates of this product cost a subpower of the determinant
on the logarithmic scale.
-/

namespace ZilberPink.Legendre.CM.DiscPart.Plane

open Node.HeckeTarget
noncomputable section

private theorem clear_ne (e : ℕ) (he : e ≠ 0) (c u : ℂ) : clear e c u ≠ 0 := by
  unfold clear
  split_ifs with h
  · exact pow_ne_zero _ (Nat.cast_ne_zero.mpr he)
  · exact h

private theorem integral_clear {c u : ℂ} {a b : ℕ} (hc : (a:ℂ)*c ∈ O) (hu : (b:ℂ)*u ∈ O) (e : ℕ) :
    (a*b:ℕ)*clear e c u ∈ O := by
  have he := O.pow_mem (O.natCast_mem e) 12
  unfold clear
  split_ifs
  · exact O.mul_mem (O.natCast_mem _) he
  rw [Nat.cast_mul]
  convert O.sub_mem (O.mul_mem (O.natCast_mem a) hu)
    (O.mul_mem (O.mul_mem (O.natCast_mem b) he) hc) using 1;ring

private theorem norm_clear {N e : ℕ} (he : e ∈ N.divisors) {A B : ℝ} {c u : ℂ}
    (σ : ℂ ≃+* ℂ) (hc : ‖σ c‖ ≤ A) (hu : ‖σ u‖ ≤ B*(N:ℝ)^12) (hB : 0 ≤ B) :
    ‖σ (clear e c u)‖ ≤ (1+A+B)*(N:ℝ)^12 := by
  have ha := (norm_nonneg _).trans hc
  have hp : ‖σ ((e:ℂ)^12)‖ ≤ (N:ℝ)^12 := by
    rw [map_pow,map_natCast,norm_pow,Complex.norm_natCast]
    exact pow_le_pow_left₀ (by positivity) (Nat.cast_le.mpr (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp he).2) (Nat.mem_divisors.mp he).1)) _
  unfold clear
  split_ifs
  · exact hp.trans (le_mul_of_one_le_left (by positivity) (by linarith))
  rw [map_sub,map_mul]
  calc
    _ ≤ ‖σ u‖ + ‖σ ((e:ℂ)^12)‖ * ‖σ c‖ := by rw [←norm_mul];exact norm_sub_le ..
    _ ≤ B*(N:ℝ)^12+(N:ℝ)^12*A := add_le_add hu (mul_le_mul hp hc (norm_nonneg _) (by positivity))
    _ ≤ _ := by linarith only [show 0 ≤ (N:ℝ)^12 by positivity]

def product (N a : ℕ) (f : ℕ → ℂ) := ∏ e ∈ N.divisors, (a:ℂ)*f e

private theorem product_dom {B ε : ℝ} (hB : 1 ≤ B) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ), 0 < N → ∀ (a : ℕ) (f : ℕ → ℂ) (σ : ℂ ≃+* ℂ),
      (∀ e ∈ N.divisors, ‖σ ((a:ℂ)*f e)‖ ≤ B*(N:ℝ)^12) →
      ‖σ (product N a f)‖ ≤ Real.exp (C*(N:ℝ)^ε) := by
  obtain ⟨C,hC,h⟩ := small_product hB hε
  refine ⟨C,hC,fun N hn a f σ he => ?_⟩
  apply le_trans _ (h N hn)
  apply le_trans _ (le_mul_of_one_le_left (by positivity) hB)
  rw [product,map_prod,norm_prod,←Finset.prod_const]
  exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) he

variable {b : ℕ} {M ε : ℝ} (hb : 0 < b) (hM : 0 ≤ M) (hε : 0 < ε)

private def Cost (b : ℕ) (M ε : ℝ) (f : ℕ → ℂ → ℂ) : Prop :=
  ∃ (a : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (N : ℕ) (u : ℂ), 0 < N → IsIntegral ℤ ((b:ℂ)*u) →
    (∀ σ : ℂ ≃+* ℂ, ‖σ u‖ ≤ M*(N:ℝ)^12) →
    (∀ e ∈ N.divisors, (a:ℂ)*f e u ≠ 0 ∧ (a:ℂ)*f e u ∈ O) ∧
    (∀ σ : ℂ ≃+* ℂ, ‖σ (product N a (fun e => f e u))‖ ≤ Real.exp (C*(N:ℝ)^ε))

include hb hM hε in
private theorem cost_clear (c : Coeff) : Cost b M ε (fun e u => clear e c u) := by
  obtain ⟨a,ha,hi⟩ := denominator c
  obtain ⟨L,h₃⟩ := ((finite_conjugates (mem_algebraicClosure_iff.mp c.property)).image norm).bddAbove
  have hL (σ : ℂ ≃+* ℂ) : ‖σ (c:ℂ)‖ ≤ L := h₃ ⟨_,⟨σ,rfl⟩,rfl⟩
  let m := a*b
  have hm : 0 < m := mul_pos ha hb
  let B := max 1 ((m:ℝ)*(1+L+M))
  obtain ⟨C,hC,h⟩ := product_dom (show 1 ≤ B from le_max_left ..) hε
  refine ⟨m,C,hC,fun N u hN hu hv => ⟨fun e he => ?_,fun σ => h N hN _ _ σ (fun e he => ?_)⟩⟩
  · exact ⟨mul_ne_zero (Nat.cast_ne_zero.mpr hm.ne') (clear_ne e (Nat.pos_of_mem_divisors he).ne' c u),
      integral_clear hi hu e⟩
  rw [map_mul,map_natCast,norm_mul,Complex.norm_natCast]
  calc
    _ ≤ m*((1+L+M)*(N:ℝ)^12) :=
      mul_le_mul_of_nonneg_left (norm_clear he σ (hL σ) (hv σ) hM) (by positivity)
    _ ≤ _ := by rw [←mul_assoc];exact mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)

private theorem Cost.mul {f g : ℕ → ℂ → ℂ} (hf : Cost b M ε f) (hg : Cost b M ε g) :
    Cost b M ε (fun e u => f e u * g e u) := by
  obtain ⟨a,A,hA,h⟩ := hf
  obtain ⟨c,B,hB,h'⟩ := hg
  refine ⟨a*c,A+B,add_nonneg hA hB,fun N u hn hi hu => ?_⟩
  obtain ⟨ha,hf⟩ := h N u hn hi hu
  obtain ⟨hc,hg⟩ := h' N u hn hi hu
  have he (e) : (↑(a*c):ℂ) * (f e u*g e u) = ((a:ℂ)*f e u)*((c:ℂ)*g e u) := by rw [Nat.cast_mul];ring
  refine ⟨fun e hv => ?_,fun σ => ?_⟩
  · simp only [he]
    exact ⟨mul_ne_zero (ha e hv).1 (hc e hv).1,O.mul_mem (ha e hv).2 (hc e hv).2⟩
  simp only [product,he]
  rw [Finset.prod_mul_distrib,map_mul,norm_mul,add_mul,Real.exp_add]
  exact mul_le_mul (hf σ) (hg σ) (norm_nonneg _) (Real.exp_pos _).le

include hb hM hε in
private theorem cost_factors (S : Multiset Coeff) : Cost b M ε (factors S) := by
  induction S using Multiset.induction_on with
  | empty =>
    exact ⟨1,0,le_rfl,fun _ _ _ _ _ => by simp [product]⟩
  | cons l S ih =>
    rw [show factors (l ::ₘ S) = fun e u => clear e l u * factors S e u by funext e u;exact factors_cons ..]
    exact (cost_clear hb hM hε l).mul ih

private theorem product_integral (D m N : ℕ) (t : ℂ) (f : ℕ → ℂ)
    (hi : ∀ e ∈ N.divisors, (m:ℂ)*f e ∈ O)
    (h : ∀ V : ValuationSubring ℂ, (D:ℂ)*t ∉ V → ∃ e ∈ N.divisors, (D:ℂ)*t*f e ∈ V) :
    IsIntegral ℤ (((D:ℂ)*product N m f)*t) := by
  change _ ∈ (integralClosure ℤ ℂ).toSubring
  by_contra hn
  obtain ⟨V,_,hn'⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hn
  apply hn'
  let g := fun e => (m:ℂ)*f e
  change ((D:ℂ) * ∏ e ∈ N.divisors, g e)*t ∈ V
  rw [mul_right_comm]
  have hh (s : Finset ℕ) (hs : s ⊆ N.divisors) : (∏ e ∈ s, g e) ∈ V :=
    V.toSubring.prod_mem (fun e he => integral_mem V (hi e (hs he)))
  by_cases ht : (D:ℂ)*t ∈ V
  · exact V.toSubring.mul_mem ht (hh _ (by rfl))
  obtain ⟨e,he,hv⟩ := h V ht
  rw [←Finset.mul_prod_erase _ _ he,←mul_assoc]
  apply V.toSubring.mul_mem _ (hh _ (Finset.erase_subset ..))
  unfold g
  rw [mul_left_comm]
  exact V.toSubring.mul_mem (natCast_mem V.toSubring m) hv

include hb hM hε in
theorem cost_product (S : Multiset Coeff) (D : ℕ) (hD : 0 < D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ) (u t : ℂ), 0 < N → IsIntegral ℤ ((b:ℂ)*u) →
      (∀ σ : ℂ ≃+* ℂ, ‖σ u‖ ≤ M*(N:ℝ)^12) →
      (∀ V : ValuationSubring ℂ, (D:ℂ)*t ∉ V → ∃ e ∈ N.divisors, (D:ℂ)*t*factors S e u ∈ V) →
      ∃ s : ℂ, s ≠ 0 ∧ IsIntegral ℤ s ∧ IsIntegral ℤ (s*t) ∧
        ∀ σ : ℂ ≃+* ℂ, ‖σ s‖ ≤ Real.exp (C*(N:ℝ)^ε) := by
  obtain ⟨a,C,hC,h⟩ := cost_factors hb hM hε S
  refine ⟨(D:ℝ)+C,by positivity,fun N u t hN hi hu ht => ?_⟩
  obtain ⟨hf,hg⟩ := h N u hN hi hu
  let f := fun e => factors S e u
  let s := (D:ℂ)*product N a f
  have hs : s ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hD.ne')
    (Finset.prod_ne_zero_iff.mpr (fun e he => (hf e he).1))
  have hs' : s ∈ O := O.mul_mem (O.natCast_mem D) (O.prod_mem (fun e he => (hf e he).2))
  refine ⟨s,hs,hs',product_integral D a N t f (fun e he => (hf e he).2) ht,fun σ => ?_⟩
  unfold s
  rw [map_mul,map_natCast,norm_mul,Complex.norm_natCast,add_mul,Real.exp_add]
  apply mul_le_mul _ (hg σ) (norm_nonneg _) (Real.exp_pos _).le
  exact (le_mul_of_one_le_right (Nat.cast_nonneg D) (Real.one_le_rpow (Nat.one_le_cast.mpr hN) hε.le)).trans
    (le_trans (le_add_of_nonneg_right zero_le_one) (Real.add_one_le_exp _))

end
end ZilberPink.Legendre.CM.DiscPart.Plane

/-!
# Finite-place cost for plane curves with two pure top terms

The algebraic integer clearing the source invariant has all
its conjugates bounded by exp(C N^ε). This estimate also
applies at quadratic periods and on reducible curves, provided
the diagonal is not a component.
-/

namespace ZilberPink.Legendre.CM.Node.HeckeTarget

open MvPolynomial Precision.LineApprox DiscPart.Plane
noncomputable section

theorem plane_small_denominator (F : MvPolynomial (Fin 2) Coeff) {d : ℕ}
    (hd : 0 < d) (ht : F.totalDegree ≤ d) (hx : F.coeff (Finsupp.single 0 d) ≠ 0)
    (hy : F.coeff (Finsupp.single 1 d) ≠ 0) (hn : ∃ v : ℂ, aeval ![v,v] F ≠ 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ} {x y : ℂ}, 0 < N → IsAlgebraic ℚ x → IsAlgebraic ℚ y →
      aeval ![x,y] F = 0 → Correspondence N (x+768) (y+768) →
      ∃ s : ℂ, s ≠ 0 ∧ IsIntegral ℤ s ∧ IsIntegral ℤ (s*x) ∧
        ∀ σ : ℂ ≃+* ℂ, ‖σ s‖ ≤ Real.exp (C*(N:ℝ)^ε) := by
  obtain ⟨b,M,hb,hM,h⟩ := plane_multiplier_bounds F hd ht hx
  obtain ⟨D,hD,h'⟩ := local_clear F hd ht hx hy hn
  obtain ⟨C,hC,hC'⟩ := cost_product hb hM.le hε (initial (equation F d)).roots D hD
  refine ⟨C,hC,fun {N x y} hN hx hy hv ⟨z,hz,h₁,A,hA,h₂⟩ => ?_⟩
  have hx' : x = Delta.J z := add_right_cancel h₁.symm
  have hy' : y = Delta.J (frac A z) := add_right_cancel h₂.symm
  subst x
  subst y
  obtain ⟨hi,hu⟩ := h hN hA hz hx hy hv
  exact hC' _ _ _ hN hi hu (h' hN hA hz hv)

theorem plane_height_bound (F : MvPolynomial (Fin 2) Coeff) {d : ℕ}
    (hd : 0 < d) (ht : F.totalDegree ≤ d) (hx : F.coeff (Finsupp.single 0 d) ≠ 0)
    (hy : F.coeff (Finsupp.single 1 d) ≠ 0) (hn : ∃ v : ℂ, aeval ![v,v] F ≠ 0)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (K : IntermediateField ℚ ℂ) [NumberField K] (x y : K) {N : ℕ},
      0 < N → aeval ![(x:ℂ),(y:ℂ)] F = 0 → Correspondence N ((x:ℂ)+768) ((y:ℂ)+768) →
      ∀ H : ℝ, 0 ≤ H → (∀ σ : ℂ ≃+* ℂ, ‖σ (x:ℂ)‖ ≤ Real.exp H) →
        absoluteHeight x ≤ H+C*(N:ℝ)^ε := by
  obtain ⟨C,hC,h⟩ := plane_small_denominator F hd ht hx hy hn ε hε
  refine ⟨C,hC,?_⟩
  intro K _ x y N hN hf hm H hH hu
  have he (t : K) : IsAlgebraic ℚ (t:ℂ) := ((IsIntegral.of_finite ℚ t).map K.val).isAlgebraic
  obtain ⟨s,hs,hi,hx,hσ⟩ := h hN (he x) (he y) hf hm
  refine DiscPart.height_scaled K x s hs hi hx (by positivity) (fun σ => ?_)
  rw [Real.exp_add,mul_comm (Real.exp H)]
  exact mul_le_mul (hσ σ) (max_le (hu σ) (Real.one_le_exp hH)) (by positivity) (by positivity)

end
end ZilberPink.Legendre.CM.Node.HeckeTarget
