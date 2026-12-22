import ZilberPink.CMMatrices
import ZilberPink.CommonPole.RationalGerms

/-! The integral linear gap in the upper half-plane. -/

namespace ZilberPink.Legendre.CM

noncomputable section
variable {a b : ℤ} {z w v : ℂ} {A B : MatZ} {M C R : ℝ}

theorem short_linear (hz : 1 ≤ z.im) (h : ‖(a:ℂ)*z+b‖ < 1) :
    a = 0 ∧ (a:ℂ)*z+b = 0 := by
  have ha : a = 0 := by
    by_contra hn
    have hi := (Complex.abs_im_le_norm ((a:ℂ)*z+b)).trans_lt h
    simp [Complex.mul_im,abs_mul,abs_of_pos (zero_lt_one.trans_le hz)] at hi
    have hu : 1 ≤ |(a:ℝ)| := by exact_mod_cast Int.one_le_abs hn
    exact hi.not_ge (one_le_mul_of_one_le_of_one_le hu hz)
  simp only [ha,Int.cast_zero,zero_mul,zero_add,Complex.norm_intCast] at h
  have hb : b = 0 := by
    by_contra hn
    exact h.not_ge (by exact_mod_cast Int.one_le_abs hn)
  simp [ha,hb]

end
end ZilberPink.Legendre.CM

/-! Cross-multiplication cancels both quadratic terms in the period. -/

namespace ZilberPink.Legendre.ModularValuation.CuspGap

open Filter CM CM.Node Delta
open scoped Topology
noncomputable section

private theorem rows {z x y : ℂ} {A : MatZ} {D δ : ℝ}
    (hz : 2 ≤ z.im) (hx : ‖x‖ ≤ δ) (hy : ‖y‖ ≤ δ)
    (hD : 1 ≤ D) (hδ : 8*D^2*δ < 1) (ha : 0 < A.det) (hA : (A.det:ℝ) ≤ D)
    (h : frac A (z+x) = z+y) :
    (x ≠ y → A 1 0 ≠ 0) ∧ ‖(A 1 0:ℂ)‖ ≤ D ∧ ‖row A z 1‖ ≤ 2*D ∧ ‖(A 0 0:ℂ)-A 1 0*z‖ ≤ 2*D ∧
      row A z 0 - z*row A z 1 = row A z 1*y - ((A 0 0:ℂ)-A 1 0*z)*x + A 1 0*x*y := by
  have hd := (norm_nonneg _).trans hx
  have hd' : 4*D*δ < 1 :=
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by nlinarith only [hD]) hd) hδ
  have h₁ : δ ≤ 1 := by nlinarith only [hd',hd,hD]
  have hi {u : ℂ} (hu : ‖u‖ ≤ δ) : 1 ≤ (z+u).im := by
    rw [Complex.add_im]
    linarith only [hz,h₁,hu,neg_le_of_abs_le (Complex.abs_im_le_norm u)]
  let r := row A (z+x) 1
  let t := (A 0 0:ℂ)-A 1 0*(z+y)
  have he := (div_eq_iff (row_ne ha (zero_lt_one.trans_le (hi hx)))).mp h
  have hrt : r*t = (A.det:ℂ) := by
    simp only [r,t,row,Matrix.det_fin_two,Int.cast_mul,Int.cast_sub] at he ⊢
    linear_combination (A 1 0:ℂ)*he
  have he' : row A z 0 - z*row A z 1 =
      row A z 1*y - ((A 0 0:ℂ)-A 1 0*z)*x + A 1 0*x*y := by
    unfold row at he ⊢
    linear_combination he
  obtain ⟨hr,ht⟩ := mul_ne_zero_iff.mp (hrt ▸ (Int.cast_ne_zero.mpr ha.ne' : (A.det:ℂ) ≠ 0))
  have hr' : 1 ≤ ‖r‖ := le_of_not_gt fun hh => hr (short_linear (hi hx) hh).2
  have ht' : 1 ≤ ‖t‖ := by
    have e : t = ((-A 1 0:ℤ):ℂ)*(z+y)+A 0 0 := by unfold t;push_cast;ring
    rw [e] at ht ⊢
    exact le_of_not_gt fun hh => ht (short_linear (hi hy) hh).2
  have hh : ‖r‖*‖t‖ ≤ D := by
    rw [←norm_mul,hrt,Complex.norm_intCast,abs_of_nonneg (by exact_mod_cast ha.le)]
    exact hA
  have hrD := (le_mul_of_one_le_right (norm_nonneg _) ht').trans hh
  have htD := (le_mul_of_one_le_left (norm_nonneg _) hr').trans hh
  have hp : ‖(A 1 0:ℂ)‖ ≤ D := by
    have he : ‖(A 1 0:ℂ)‖*(z+x).im ≤ ‖r‖ := by
      rw [Complex.norm_intCast,←abs_of_pos (zero_lt_one.trans_le (hi hx)),←abs_mul]
      simpa [r,row] using Complex.abs_im_le_norm r
    exact (le_mul_of_one_le_right (norm_nonneg _) (hi hx)).trans (he.trans hrD)
  have hu {u : ℂ} (hu : ‖u‖ ≤ δ) : ‖(A 1 0:ℂ)*u‖ ≤ D := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hu.trans h₁)).trans hp
  have hR : ‖row A z 1‖ ≤ 2*D := by
    rw [show row A z 1 = r-(A 1 0:ℂ)*x by unfold r row;ring]
    exact (norm_sub_le ..).trans (by linarith only [hrD,hu hx])
  have hT : ‖(A 0 0:ℂ)-A 1 0*z‖ ≤ 2*D := by
    rw [show (A 0 0:ℂ)-A 1 0*z = t+A 1 0*y by unfold t;ring]
    exact (norm_add_le ..).trans (by linarith only [htD,hu hy])
  refine ⟨?_,hp,hR,hT,he'⟩
  intro hxy hp'
  have e : ((A 0 0-A 1 1:ℤ):ℂ)*z+A 0 1 = r*y-t*x := by
    simp only [r,t,row,hp',Int.cast_zero,Int.cast_sub,zero_mul,sub_zero,zero_add] at he' ⊢
    linear_combination he'
  have hn : ‖((A 0 0-A 1 1:ℤ):ℂ)*z+A 0 1‖ < 1 := by
    rw [e]
    apply (norm_sub_le ..).trans_lt
    rw [norm_mul,norm_mul]
    linarith only [hd',mul_le_mul hrD hy (norm_nonneg _) (by positivity),
      mul_le_mul htD hx (norm_nonneg _) (by positivity)]
  obtain ⟨hl,hv⟩ := short_linear (by linarith only [hz]) hn
  have hh : t = r := by simp [t,r,row,hp',sub_eq_zero.mp hl]
  rw [e,hh,sub_eq_zero] at hv
  exact hxy (mul_left_cancel₀ hr hv.symm)

def weights (A B : MatZ) (z : ℂ) : Fin 4 → ℂ :=
  let p := A 1 0
  let r := B 1 0
  ![(r:ℂ)*row A z 1, (p:ℂ)*(B 0 0-r*z), -(p:ℂ)*row B z 1, -(p:ℂ)*r]

def leading (a b c : ℤ) : Fin 4 → ℂ := ![a,b,c,0]
def terminal (a b c d : ℤ) : Fin 4 → ℂ := ![κ*a,κ*b,κ*c,d]

private theorem real_gap {a b c : ℤ} {Y : ℝ} (ha : a ≠ 0) (hc : c ≠ 0)
    (hY : 2+|(c:ℝ)| ≤ Y) : 1 ≤ |(a:ℝ)*(2*Real.pi*Y*b+c)| := by
  have h (n : ℤ) (hn : n ≠ 0) : 1 ≤ |(n:ℝ)| := by exact_mod_cast Int.one_le_abs hn
  rw [abs_mul]
  refine one_le_mul_of_one_le_of_one_le (h a ha) ?_
  by_cases hb : b = 0
  · simpa [hb] using h c hc
  have hy : 0 ≤ Y := by linarith [abs_nonneg (c:ℝ)]
  have he : Y ≤ |2*Real.pi*Y*(b:ℝ)| := by
    rw [abs_mul,abs_of_nonneg (by positivity)]
    exact (le_mul_of_one_le_left hy (show 1 ≤ 2*Real.pi by linarith [Real.two_le_pi])).trans
      (le_mul_of_one_le_right (by positivity) (h b hb))
  have hv := abs_sub_abs_le_abs_sub (2*Real.pi*Y*(b:ℝ)) (-(c:ℝ))
  rw [abs_neg,sub_neg_eq_add] at hv
  linarith

theorem dot_small {X y : Fin 4 → ℂ} {D δ : ℝ} (hδ : 8*D^2*δ < 1)
    (hX : ∀ i, ‖X i‖ ≤ 2*D^2) (hy : ∀ i, ‖y i‖ ≤ δ) : ‖dotProduct X y‖ < 1 := by
  calc
    _ ≤ ∑ _ : Fin 4, (2*D^2)*δ := (norm_sum_le ..).trans (Finset.sum_le_sum fun i _ => by
      rw [norm_mul]
      exact mul_le_mul (hX i) (hy i) (norm_nonneg _) (by positivity))
    _ = 8*D^2*δ := by simp;ring
    _ < _ := hδ

theorem eliminate {z x y w : ℂ}
    {A B : MatZ} {D δ : ℝ} (hD : 1 ≤ D) (hδ : 8*D^2*δ < 1) (hz : 2 ≤ z.im)
    (hx : x ≠ 0 ∨ A = B) (hy : y ≠ w)
    (ha : 0 < A.det) (hA : (A.det:ℝ) ≤ D) (h : frac A z = z+x)
    (hb' : 0 < B.det) (hB : (B.det:ℝ) ≤ D) (h' : frac B (z+y) = z+w)
    (hU : ∀ i, ‖(![x,y,w,y*w] : Fin 4 → ℂ) i‖ ≤ δ) :
    A 1 0 ≠ 0 ∧ B 1 0 ≠ 0 ∧ (∀ i, ‖weights A B z i‖ ≤ 2*D^2) ∧
      dotProduct (weights A B z) ![x,y,w,y*w] = 0 := by
  have hd : ‖(0:ℂ)‖ ≤ δ := by rw [norm_zero];exact (norm_nonneg _).trans (hU 0)
  obtain ⟨hn,hp,hR,_,e⟩ := rows hz hd (hU 0) hD hδ ha hA (by simpa using h)
  obtain ⟨hn',hr,hS,hT,e'⟩ := rows hz (hU 1) (hU 2) hD hδ hb' hB h'
  have hrn := hn' hy
  have hpn : A 1 0 ≠ 0 := hx.elim (fun hh => hn hh.symm) (fun hh => hh ▸ hrn)
  let p := A 1 0
  let r := B 1 0
  let X : Fin 4 → ℂ := ![(r:ℂ)*row A z 1, (p:ℂ)*(B 0 0-r*z), -(p:ℂ)*row B z 1, -(p:ℂ)*r]
  have hX (i : Fin 4) : ‖X i‖ ≤ 2*D^2 := by
    have hm {s t : ℂ} (hs : ‖s‖ ≤ D) (ht : ‖t‖ ≤ 2*D) : ‖s*t‖ ≤ 2*D^2 := by
      rw [norm_mul,show 2*D^2 = D*(2*D) by ring]
      exact mul_le_mul hs ht (norm_nonneg _) (by positivity)
    have hh : ‖-(p:ℂ)‖ ≤ D := by rw [norm_neg];exact hp
    fin_cases i
    · exact hm hr hR
    · exact hm hp hT
    · exact hm hh hS
    exact hm hh (hr.trans (by linarith))
  have hz' : 1 ≤ z.im := by linarith
  let m := r*(A 0 0-A 1 1) - p*(B 0 0-B 1 1)
  let n := r*A 0 1 - p*B 0 1
  have ef : dotProduct X ![x,y,w,y*w] = (m:ℂ)*z+n := by
    simp [X,dotProduct,Fin.sum_univ_succ,m,n,p,r,row] at e e' ⊢
    linear_combination (A 1 0:ℂ)*e' - (B 1 0:ℂ)*e
  have ht := dot_small hδ hX hU
  rw [ef] at ht
  exact ⟨hpn,hrn,hX,ef.trans (short_linear hz' ht).2⟩

theorem leading_gap {z : ℂ} {A B : MatZ} {a b c : ℤ} (hz : 1 ≤ z.im)
    (ht : ‖dotProduct (weights A B z) (leading a b c)‖ < 1) :
    dotProduct (weights A B z) (leading a b c) = 0 := by
  let p := A 1 0
  let r := B 1 0
  let m := p*r*(a-b-c)
  let n := r*A 1 1*a + p*B 0 0*b - p*B 1 1*c
  have ep : dotProduct (weights A B z) (leading a b c) = (m:ℂ)*z+n := by
    simp [weights,dotProduct,Fin.sum_univ_succ,leading,m,n,p,r,row]
    ring
  rw [ep] at ht ⊢
  exact (short_linear hz ht).2

theorem terminal_gap {z : ℂ} {A B : MatZ} {a b c d : ℤ}
    (hp : A 1 0 ≠ 0) (hr : B 1 0 ≠ 0) (hd : d ≠ 0) (hY : 2+|(d:ℝ)| ≤ z.im) :
    1 ≤ ‖dotProduct (weights A B z) (terminal a b c d)‖ := by
  have eqn : (dotProduct (weights A B z) (terminal a b c d)).re =
      -((↑(A 1 0*B 1 0):ℝ)*(2*Real.pi*z.im*(↑(a-b-c):ℝ)+d)) := by
    simp [weights,dotProduct,Fin.sum_univ_succ,terminal,row,κ,Complex.mul_re,Complex.mul_im]
    ring
  refine le_trans ?_ (Complex.abs_re_le_norm _)
  rw [eqn,abs_neg]
  exact real_gap (mul_ne_zero hp hr) hd hY

theorem linear_size {F : ℂ → Fin 4 → ℂ} (h : ∀ i, AnalyticAt ℂ (fun s => F s i) 0) :
    ∃ K : ℝ, ∀ᶠ s in 𝓝 (0:ℂ), ∀ i, ‖(F s - F 0) i‖ ≤ K*‖s‖ := by
  let H := fun s i => dslope (fun u => F u i) 0 s
  have hH : AnalyticAt ℂ H 0 := analyticAt_pi_iff.mpr fun i => analytic_dslope (h i)
  refine ⟨‖H 0‖+1,?_⟩
  filter_upwards [hH.continuousAt.norm.tendsto.eventually (gt_mem_nhds (lt_add_one ‖H 0‖))] with s hs
  intro i
  have e : (F s - F 0) i = s * H s i := by
    simpa [H,smul_eq_mul] using (sub_smul_dslope (fun t => F t i) 0 s).symm
  rw [e,norm_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right ((norm_le_pi_norm (H s) i).trans hs.le) (norm_nonneg _)

end
end ZilberPink.Legendre.ModularValuation.CuspGap

/-!
# Rational displacement germs

Clear the denominators in each Taylor coefficient of the first
three coordinates, normalized by κ, and of the product coordinate,
normalized by κ². As long as the product coefficient vanishes, the
integral linear gap forces the relation to persist on the divided
differences. At the first nonzero product coefficient, multiplication
by κ gives the real-part obstruction.
-/

namespace ZilberPink.Legendre.ModularValuation

open Filter CM Node CuspGap FrameTaylor
open scoped Topology
noncomputable section

private def scale (i : Fin 4) := if i = 3 then κ^2 else κ

private theorem clear_rat {x : Fin 4 → ℂ} (h : ∀ i, x i ∈ rationalField) :
    ∃ (u : ℂ) (b : Fin 4 → ℤ), u ≠ 0 ∧ ∀ i, u * x i = (b i:ℂ) := by
  have hx (i : Fin 4) : ∃ r : ℚ, (r:ℂ) = x i := h i
  choose q hq using hx
  let n := ∏ i, (q i).den
  have hn : n ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun i _ => (q i).pos.ne')
  have he (i : Fin 4) : ∃ b : ℤ, (n:ℂ)*x i = b := by
    obtain ⟨d,hd⟩ := Finset.dvd_prod_of_mem (fun i => (q i).den) (Finset.mem_univ i)
    change n = _ at hd
    have hh : q i * ((q i).den:ℚ) = (q i).num :=
      (eq_div_iff (Nat.cast_ne_zero.mpr (q i).pos.ne')).mp (Rat.num_div_den _).symm
    have hh' : (q i:ℂ) * ((q i).den:ℂ) = (q i).num := by exact_mod_cast hh
    refine ⟨(q i).num*d,?_⟩
    rw [hd,←hq,Nat.cast_mul,Int.cast_mul,Int.cast_natCast,←hh']
    ring
  choose b hb using he
  exact ⟨n,b,Nat.cast_ne_zero.mpr hn,hb⟩

private structure Small (K D : ℝ) (s z : ℂ) (A B : MatZ) : Prop where
  height : K ≤ z.im
  size : K*D^2*‖s‖ < 1
  hp : A 1 0 ≠ 0
  hr : B 1 0 ≠ 0
  bound : ∀ i, ‖weights A B z i‖ ≤ 2*D^2

private theorem Small.mono {K L D : ℝ} {s z : ℂ} {A B : MatZ}
    (h : Small K D s z A B) (hl : L ≤ K) : Small L D s z A B :=
  ⟨hl.trans h.height,(mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hl (sq_nonneg _))
    (norm_nonneg _)).trans_lt h.size,h.hp,h.hr,h.bound⟩

private theorem step {V : ℂ → Fin 4 → ℂ} (h : ∀ i, AnalyticAt ℂ (fun t => V t i) 0)
    (hq : ∀ i, scale i * V 0 i ∈ rationalField) :
    ∃ K : ℝ, ∀ᶠ s in 𝓝 (0:ℂ), ∀ D z A B, Small K D s z A B →
      dotProduct (weights A B z) (V s) = 0 → V 0 3 = 0 ∧ dotProduct (weights A B z) (V 0) = 0 := by
  obtain ⟨u,b,hu,hb⟩ := clear_rat hq
  let a := if b 3 = 0 then u*κ else u*κ^2
  have ha : a ≠ 0 := by unfold a;split <;> simp [κ_ne,hu]
  let U := fun t => a • V t
  obtain ⟨C,hC⟩ := linear_size (F:=U) (fun i => analyticAt_const.mul (h i))
  let K := max (2+|(b 3:ℝ)|) (8*C)
  refine ⟨K,hC.mono fun s hC D z A B hh he => ?_⟩
  have hz : 2+|(b 3:ℝ)| ≤ z.im := (le_max_left ..).trans hh.height
  have ht := (hh.mono (le_max_right ..)).size
  have ht' : 8*D^2*(C*‖s‖) < 1 := by convert ht using 1;ring
  have hv := dot_small ht' hh.bound hC
  have e : dotProduct (weights A B z) (U s) = 0 := by unfold U;rw [dotProduct_smul,he,smul_zero]
  rw [dotProduct_sub,e,zero_sub,norm_neg] at hv
  have hb' (i : Fin 4) (hi : i ≠ 3) : u*κ*V 0 i = (b i:ℂ) := by simpa [scale,hi,mul_assoc] using hb i
  have hi : u*κ^2*V 0 3 = (b 3:ℂ) := by simpa [scale,mul_assoc] using hb 3
  by_cases hn : b 3 = 0
  · have h₃ : V 0 3 = 0 := by simpa [hn,hu,κ_ne] using hi
    have e : U 0 = leading (b 0) (b 1) (b 2) := by
      funext i
      fin_cases i <;> simp [U,a,hn,leading,h₃,hb']
    rw [e] at hv
    have h' := leading_gap (by linarith [abs_nonneg (b 3:ℝ)]) hv
    rw [←e,show U 0 = a • V 0 from rfl,dotProduct_smul,smul_eq_mul,mul_eq_zero] at h'
    exact ⟨h₃,h'.resolve_left ha⟩
  have e : U 0 = terminal (b 0) (b 1) (b 2) (b 3) := by
    have hd (i : Fin 4) (hi : i ≠ 3) : u*κ^2*V 0 i = κ*(b i:ℂ) := by rw [←hb' i hi];ring
    funext i
    fin_cases i <;> simp [U,a,hn,terminal,hi,hd]
  rw [e] at hv
  exact (hv.not_ge (terminal_gap hh.hp hh.hr hn hz)).elim

private theorem steps (k : ℕ) (V : ℂ → Fin 4 → ℂ) (h : ∀ i, AnalyticAt ℂ (fun t => V t i) 0)
    (hq : ∀ j ≤ k, ∀ i, scale i * scaled 1 (fun t => V t i) j ∈ rationalField) :
    ∃ K : ℝ, ∀ᶠ s in 𝓝 (0:ℂ), s ≠ 0 → ∀ D z A B, Small K D s z A B →
      dotProduct (weights A B z) (V s) = 0 → scaled 1 (fun t => V t 3) k = 0 := by
  induction k generalizing V with
  | zero =>
    obtain ⟨K,hK⟩ := step h (by simpa using hq 0 le_rfl)
    exact ⟨K, hK.mono fun s hs _ D z A B hh he => by simpa using (hs D z A B hh he).1⟩
  | succ k ih =>
    obtain ⟨L,hL⟩ := step h (by simpa using hq 0 (by omega))
    let U := fun t i => dslope (fun r => V r i) 0 t
    have e (i : Fin 4) (j : ℕ) : scaled 1 (fun t => U t i) j = scaled 1 (fun t => V t i) (j+1) :=
      coeff_dslope (h i) j
    obtain ⟨K,hK⟩ := ih U (fun i => analytic_dslope (h i)) (by
      intro j hj i
      rw [e]
      exact hq _ (by omega) i)
    refine ⟨max L K,?_⟩
    filter_upwards [hL,hK] with s hL hK
    intro hs D z A B hh he
    obtain ⟨_,he'⟩ := hL D z A B (hh.mono (le_max_left ..)) he
    rw [←e]
    apply hK hs D z A B (hh.mono (le_max_right ..))
    have hv : s • U s = V s - V 0 := by
      funext i
      simpa [U] using sub_smul_dslope (fun t => V t i) 0 s
    have h' := congrArg (dotProduct (weights A B z)) hv
    rw [dotProduct_smul,dotProduct_sub,he,he',sub_zero,smul_eq_mul,mul_eq_zero] at h'
    exact h'.resolve_left hs

variable {f g h : ℂ → ℂ}

/-- Only coefficients through a nonzero coefficient of the product
are needed. All functions here are the actual displacements. -/
theorem rational_gap_at (k : ℕ) (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (hh : AnalyticAt ℂ h 0)
    (f₀ : f 0 = 0) (g₀ : g 0 = 0) (h₀ : h 0 = 0)
    (hF : ∀ j ≤ k, scaled 1 (fun t => κ*f t) j ∈ rationalField)
    (hG : ∀ j ≤ k, scaled 1 (fun t => κ*g t) j ∈ rationalField)
    (hH : ∀ j ≤ k, scaled 1 (fun t => κ*h t) j ∈ rationalField)
    (hk : scaled 1 (fun t => g t*h t) k ≠ 0) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ s : ℂ in 𝓝 0, s ≠ 0 → ∀ z : ℂ, K ≤ z.im →
      ∀ A B : MatZ, 0 < A.det → 0 < B.det → (f s ≠ 0 ∨ A = B) → g s ≠ h s →
        frac A z = z+f s → frac B (z+g s) = z+h s →
        1 ≤ K*(max (A.det:ℝ) (B.det:ℝ))^2*‖s‖ := by
  let V := fun t => ![f t,g t,h t,g t*h t]
  have hV (i : Fin 4) : AnalyticAt ℂ (fun t => V t i) 0 := by
    fin_cases i
    · exact hf
    · exact hg
    · exact hh
    exact hg.mul hh
  have v₀ : V 0 = 0 := by funext i;fin_cases i <;> simp [V,f₀,g₀,h₀]
  have hq (j : ℕ) (hj : j ≤ k) (i : Fin 4) : scale i * scaled 1 (fun t => V t i) j ∈ rationalField := by
    rw [←scaled_const_mul]
    fin_cases i
    · exact hF j hj
    · exact hG j hj
    · exact hH j hj
    change scaled 1 (fun t => κ^2*(g t*h t)) j ∈ rationalField
    rw [show (fun t => κ^2*(g t*h t)) = (fun t => (κ*g t)*(κ*h t)) by ext;ring,
      scaled_mul 1 (analyticAt_const.fun_mul hg) (analyticAt_const.fun_mul hh)]
    apply rationalField.sum_mem
    intro i hi
    have := Finset.mem_range.mp hi
    exact rationalField.mul_mem (hG _ (by omega)) (hH _ (by omega))
  obtain ⟨L,hL⟩ := steps k V hV hq
  obtain ⟨C,hC⟩ := linear_size hV
  let K := max 2 (max L (8*C))
  have hK : 2 ≤ K := le_max_left ..
  refine ⟨K,by linarith,?_⟩
  filter_upwards [hL,hC] with s hL hC
  intro hs z hz A B ha hb hx hy hA hB
  by_contra! hsmall
  let D := max (A.det:ℝ) (B.det:ℝ)
  have hD : 1 ≤ D := (show 1 ≤ (A.det:ℝ) by exact_mod_cast (show 1 ≤ A.det by omega)).trans (le_max_left ..)
  have hd : 8*D^2*(C*‖s‖) < 1 := by
    rw [show 8*D^2*(C*‖s‖) = 8*C*D^2*‖s‖ by ring]
    have h : 8*C ≤ K := (le_max_right ..).trans (le_max_right ..)
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h (sq_nonneg D)) (norm_nonneg _)).trans_lt hsmall
  rw [v₀,sub_zero] at hC
  obtain ⟨hp,hr,hX,he⟩ := eliminate hD hd (hK.trans hz) hx hy ha (le_max_left ..) hA hb (le_max_right ..) hB hC
  have H : Small K D s z A B := ⟨hz,hsmall,hp,hr,hX⟩
  exact hk (hL hs D z A B (H.mono ((le_max_left ..).trans (le_max_right ..))) he)

private theorem some_product {g h : ℂ → ℂ} (hg : AnalyticAt ℂ g 0) (hh : AnalyticAt ℂ h 0)
    (gn : ¬ ∀ᶠ s in 𝓝 0, g s = 0) (hn : ¬ ∀ᶠ s in 𝓝 0, h s = 0) :
    ∃ k : ℕ, scaled 1 (fun t => g t*h t) k ≠ 0 := by
  obtain ⟨a,ha⟩ := ENat.ne_top_iff_exists.mp (mt analyticOrderAt_eq_top.mp gn)
  obtain ⟨b,hb⟩ := ENat.ne_top_iff_exists.mp (mt analyticOrderAt_eq_top.mp hn)
  by_contra! he
  have hle : (↑(a+b+1):ℕ∞) ≤ analyticOrderAt (g*h) 0 := by
    apply (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hg.mul hh)).mpr
    intro i _
    have hv := he i
    simp only [scaled,one_pow,one_mul,OrbitDescent.Jet.coeff,div_eq_zero_iff] at hv
    exact hv.resolve_right (Nat.cast_ne_zero.mpr i.factorial_ne_zero)
  rw [analyticOrderAt_mul hg hh,←ha,←hb,←Nat.cast_add,Nat.cast_le] at hle
  omega

/-- The estimate applies equally to disjoint pairs, a chain, and
a match fixing the reference period. No order bound is assumed. -/
theorem rational_gap (hf : RationalGerm (fun s => κ*f s)) (hg : RationalGerm (fun s => κ*g s))
    (hh : RationalGerm (fun s => κ*h s)) (f₀ : f 0 = 0) (g₀ : g 0 = 0) (h₀ : h 0 = 0)
    (gn : ¬ ∀ᶠ s in 𝓝 0, g s = 0) (hn : ¬ ∀ᶠ s in 𝓝 0, h s = 0) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ s : ℂ in 𝓝 0, s ≠ 0 → ∀ z : ℂ, K ≤ z.im →
      ∀ A B : MatZ, 0 < A.det → 0 < B.det → (f s ≠ 0 ∨ A = B) → g s ≠ h s →
        frac A z = z+f s → frac B (z+g s) = z+h s →
        1 ≤ K*(max (A.det:ℝ) (B.det:ℝ))^2*‖s‖ := by
  have H {u : ℂ → ℂ} (hu : RationalGerm (fun s => κ*u s)) : AnalyticAt ℂ u 0 := by
    have hv : AnalyticAt ℂ (fun s => κ*u s / κ) 0 := hu.analytic.div_const
    simpa [κ_ne] using hv
  obtain ⟨k,hk⟩ := some_product (H hg) (H hh) gn hn
  exact rational_gap_at k (H hf) (H hg) (H hh) f₀ g₀ h₀
    (fun j _ => hf.coeff j) (fun j _ => hg.coeff j) (fun j _ => hh.coeff j) hk

end
end ZilberPink.Legendre.ModularValuation
