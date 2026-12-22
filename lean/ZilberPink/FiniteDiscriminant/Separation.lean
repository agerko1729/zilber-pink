import ZilberPink.EllipticPeriods.Discriminant
import ZilberPink.FiniteDiscriminant.Jets
import ZilberPink.FiniteDiscriminant.Specialization

namespace ZilberPink.Schneider.Tate

open Filter RatioLog
noncomputable section

structure Sizes (m : ℕ) : Prop where
  big : 1000 ≤ m
  exp : 16*m^102 ≤ 2^m

theorem eventually_sizes : ∀ᶠ m : ℕ in atTop, Sizes m := by
  filter_upwards [eventually_ge_atTop 1000,power_large 16 102] with m hm hb
  unfold b at hb
  exact ⟨hm,by exact_mod_cast hb.le⟩

namespace Sizes
variable {m r : ℕ} (h : Sizes m)
include h

theorem pos : 0 < m := by have := h.big;omega

theorem inc {i j : ℕ} (hh : i ≤ j) : m^i ≤ m^j := Nat.pow_le_pow_right h.pos hh

theorem card : m^16*m^16 ≤ 2^m := by
  rw [←pow_add]
  have ht := h.inc (by decide : 16+16 ≤ 102)
  have he := h.exp
  omega

theorem small (hr : r ≤ m^102) : 2*m^16+2*r+6 ≤ 2^m := by
  have ht := h.inc (by decide : 16 ≤ 102)
  have he := h.exp
  have hh := pow_pos h.pos 102
  omega

theorem surplus : 6*m^2*m^29 < m^16*m^16 := calc
  _ = 6*m^31 := by ring
  _ < m*m^31 := Nat.mul_lt_mul_of_pos_right (by have := h.big;omega) (pow_pos h.pos _)
  _ = _ := by ring

theorem stop : (m^16+2)^6 ≤ m^102 := by
  have hp := pow_pos h.pos 16
  have ht : m^16+2 ≤ m^17 := by
    rw [pow_succ' m 16]
    nlinarith only [hp,h.big]
  exact (Nat.pow_le_pow_left ht 6).trans_eq (pow_mul m 17 6).symm

def weight (m r : ℕ) := m+(m+expense m (m^16) (m^29)+3+expense m (m^16) r)

theorem price (hr : m^29 ≤ r) : weight m r ≤ 30*m*r := by
  have hx := (h.inc (by decide : 16 ≤ 29)).trans hr
  have hy := (pow_pos h.pos _).trans_le hr
  unfold weight expense
  nlinarith only [h.big,hy,hr,hx,Nat.mul_le_mul_left m hr,Nat.mul_le_mul_left m hx]

theorem precision (hr : m^29 ≤ r) : m*(1+weight m r*m^2) ≤ m^5*r := by
  have hp := (pow_pos h.pos _).trans_le hr
  have hg : 0 < m^3*r := mul_pos (pow_pos h.pos _) hp
  calc
    _ ≤ m*(1+30*m*r*m^2) := by gcongr; exact h.price hr
    _ ≤ m*(31*m^3*r) := by gcongr; nlinarith only [hg]
    _ ≤ m*(m*m^3*r) := by gcongr;have := h.big;omega
    _ = _ := by ring

theorem room (hr : m^29 ≤ r) (hr' : r ≤ m^102) :
    2*(8*m^16*(m^6+1)^2 + m^5*r + 100*(m^16+r+1)*m^2) ≤ m^6*r ∧
      m^5*r+200*(m^16+r+1)*m^2 ≤ m^110 := by
  have hx := (h.inc (by decide : 16 ≤ 29)).trans hr
  have hy := (pow_pos h.pos _).trans_le hr
  have hp : m^6+1 ≤ 2*m^6 := by have := pow_pos h.pos 6; omega
  have h₁ : 8*m^16*(m^6+1)^2 ≤ r := calc
    _ ≤ 8*m^16*(2*m^6)^2 := by gcongr
    _ = 32*m^28 := by ring
    _ ≤ m*m^28 := Nat.mul_le_mul_right _ (by have := h.big;omega)
    _ ≤ r := by rwa [←pow_succ']
  have h₂ : 200*(m^16+r+1)*m^2 ≤ m^5*r := calc
    _ ≤ 200*(3*r)*m^2 := by gcongr;omega
    _ = 600*(m^2*r) := by ring
    _ ≤ m^3*(m^2*r) := Nat.mul_le_mul_right _ ((show 600 ≤ m by have := h.big;omega).trans (Nat.le_self_pow (by decide) _))
    _ = _ := by ring
  have h₃ : r ≤ m^5*r := Nat.le_mul_of_pos_left _ (pow_pos h.pos _)
  have h₄ : 6*(m^5*r) ≤ m^6*r := by
    rw [pow_succ' m 5,mul_assoc]
    exact Nat.mul_le_mul_right _ (by have := h.big;omega)
  have h₅ : m^6*r ≤ m^110 := (Nat.mul_le_mul_left _ hr').trans (by
    rw [←pow_add]
    exact h.inc (by decide))
  rw [mul_assoc 200] at h₂ ⊢
  rw [mul_assoc 100]
  omega

end Sizes
end
end ZilberPink.Schneider.Tate

namespace ZilberPink.Schneider.Tate

open Filter Set ExpPeriod RatioLog Polynomial
noncomputable section

theorem cubic_fields (D : Curve) :
    ∀ᶠ m : ℕ in atTop, ∀ ν x : ℂ, Bounded ν m m → 4*x^3 = D.G*x+D.H →
      ∃ (U : Germ) (K : IntermediateField ℚ ℂ) (_ : NumberField K) (F : Seed K m),
        Module.finrank ℚ K ≤ m^2 ∧ U.x 0 = x ∧ U.y 0 = 0 ∧ U.h = -D.G/2 ∧
        Matches F (algebraMap K ℂ) U ν := by
  let S := {x : ℂ | 4*x^3 = D.G*x+D.H}
  have hS : S.Finite := by
    let P := C 4 * X^3 - C D.G*X - C D.H
    have hp : P.natDegree = 3 := by unfold P; compute_degree!
    refine (finite_setOf_isRoot (ne_zero_of_natDegree_gt (show 0 < P.natDegree by omega))).subset ?_
    intro x hx
    change P.eval x = 0
    change 4*x^3 = D.G*x+D.H at hx
    simp only [P,eval_sub,eval_mul,eval_C,eval_X,eval_pow,hx]
    ring
  have : Finite S := hS.to_subtype
  have h (x : S) : ∃ U : Germ, U.L=D.L ∧ U.w=D.w ∧ U.x 0=x ∧ U.y 0=0 :=
    cubic_center D.L D.hw D.algebraic₂ D.algebraic₃ x.property
  choose U hL hw hx hy using h
  filter_upwards [eventually_all.mpr (fun x => (U x).fields)] with m hm ν x hν he
  let y : S := ⟨x,he⟩
  obtain ⟨K,hK,F,hk,hF⟩ := hm y ν hν
  refine ⟨U y,K,hK,F,hk,hx y,hy y,?_,hF⟩
  rw [Germ.h,hL,hw,Curve.G]

theorem roots_bounded : ∃ M : ℕ, ∀ k β, Bounded β k k → ∀ ν : ℂ, (2*ν)^12=β → Bounded ν (M*k^2) (M*k^2) := by
  obtain ⟨M,h⟩ := normalized_roots (τ:=0) isAlgebraic_zero
  refine ⟨M,fun k β hk ν hν => h k β hk 1 0
    (by simpa using (one_le_pow₀ (by norm_num : (1:ℤ)≤2) (n:=k))) (by simp) ν ?_⟩
  simp only [Int.cast_one,Int.cast_zero,mul_zero,sub_zero,mul_one,←hν,mul_pow]
  exact (mul_div_cancel_left₀ _ (by norm_num)).symm

end
end ZilberPink.Schneider.Tate

namespace ZilberPink.Schneider.Tate

open Filter Set ExpPeriod RatioLog
noncomputable section

theorem no_packet {t : ℂ} (ht : IsAlgebraic ℚ t) :
    ∀ᶠ m : ℕ in atTop, ∀ {d : Disk}, d.t=t → ∀ {K : Type} [Field K] [NumberField K]
      {U : Germ} {ν : ℂ} {σ : K →+* ℂ} {F : Seed K m},
        Module.finrank ℚ K ≤ m^2 → U.y 0 = 0 → Matches F σ U ν →
          Packet d (m^110) (m^2) ν (U.x 0) U.h → False := by
  obtain ⟨A,_,ha⟩ := finite_precision ht
  obtain ⟨D,_,hd⟩ := Disk.clear ht
  filter_upwards [eventually_sizes,eventually_ge_atTop A,eventually_ge_atTop D]
    with m hm hA hD d he K inst₁ inst₂ U ν σ F hdeg hy hF P
  have hex := hm.inc (by decide : 29 ≤ 102)
  have had {k : ℕ} (hk : 0 < k) (hk' : k ≤ 2^m) : d.At (-((m^2:ℕ):ℤ)) (k:ℂ)⁻¹ := by
    refine (hd d he hk hk').mono ?_
    have hv : D*m ≤ m^2 := by rw [pow_two]; exact Nat.mul_le_mul_right _ hD
    omega
  obtain ⟨c,hc,hb,hc'⟩ := ExpPeriod.exists_auxiliary F hm.card (hm.small hex)
    ((Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hdeg)).trans_lt hm.surplus)
  have hz (r : ℕ) (hr : r ≤ m^102) : ExpPeriod.test F c r = 0 := by
    induction r using Nat.strong_induction_on with
    | h r ih =>
      by_cases hi : r < m^29
      · exact hc' r hi
      have hv : Sized (ExpPeriod.test F c r) (Sizes.weight m r) :=
        ExpPeriod.test_bound F hb hm.card (hm.small hr) le_rfl
      obtain ⟨hs,hs'⟩ := hm.room (by omega) hr
      have h₁ := P.test hy hF (had F.a_pos F.a_le) (had F.d_pos F.d_le) c
        (fun j hj => ih j hj (by omega)) hs hs'
      have h₂ : A*(1+Sizes.weight m r*Module.finrank ℚ K) ≤ m^5*r :=
        (Nat.mul_le_mul hA (Nat.add_le_add_left (Nat.mul_le_mul_left _ hdeg) 1)).trans (hm.precision (by omega))
      apply ha σ hv d.V (he ▸ d.pole)
      have hg := h₁.mono (Int.ofNat_le.mpr h₂)
      simpa only [Disk.At,zpow_natCast,he] using hg
  obtain ⟨r,hr,hr'⟩ := U.nonzero_signal P.nonzero hc
  exact hr' (hF.vanish (hz r (hr.trans hm.stop)))

end
end ZilberPink.Schneider.Tate

/-!
# Finite-place approximation of the modular discriminant

At a fixed algebraic pole of the shifted invariant the precision
required to exclude all algebraic approximants grows at most
polynomially in their common degree and size bound. The same
precision works in every valuation ring excluding the pole.
-/

namespace ZilberPink.Schneider.Tate

open Filter Set Legendre Legendre.CM DiscPart RatioLog
noncomputable section

private theorem model {t : ℂ} (ht : IsAlgebraic ℚ t) (hn : ¬ IsIntegral ℤ t) :
    ∃ D : Curve, D.G^3 = (4/3:ℂ)^3*(t+768) ∧ D.H^2 = (8/27:ℂ)^2*(t-960) := by
  obtain ⟨x,hx,hx',h⟩ := exists_jInvariant (t+768)
  have he := Patch.covers hx hx'
  have hp := (Patch.pick x).positive_value he
  have hj := add_right_cancel ((Delta.J_patch _ he).trans h)
  obtain ⟨D,hD,hs⟩ := Curve.exists_normalized hp (fun hq => hn (hj ▸ Delta.integral_J hp hq)) (hj.symm ▸ ht)
  exact ⟨D,by rw [hs.cube,hD,hj],by rw [hs.square,hD,hj]⟩

private theorem large_precision {t : ℂ} (ht : IsAlgebraic ℚ t) (hn : ¬ IsIntegral ℤ t) :
    ∀ᶠ m : ℕ in atTop, ∀ {β : ℂ}, (∀ ν, (2*ν)^12=β → Bounded ν m m) →
      ∀ {d : Disk}, d.t=t → ∀ n : ℕ, m^112 ≤ n → ¬ d.At n (β-part n t/t) := by
  obtain ⟨D,hg,hh⟩ := model ht hn
  obtain ⟨A,C,_,h⟩ := Sample.packet ht hg hh
  filter_upwards [cubic_fields D,no_packet ht,eventually_ge_atTop A,eventually_ge_atTop C,eventually_sizes]
    with m hf hp ha hc hm β hb d hd n hn hβ
  have hi : C ≤ m^2 := hc.trans (Nat.le_self_pow (by decide) _)
  have hj : A*(m^2+m^110+1)+2 ≤ n := calc
    _ ≤ m*(3*m^110)+2 := by
      gcongr
      have := hm.inc (by decide : 2≤110)
      have := pow_pos hm.pos 110
      omega
    _ ≤ m^112 := by
      have hv := pow_pos hm.pos 111
      nlinarith only [hv,Nat.mul_le_mul_right (m^111) hm.big]
    _ ≤ _ := hn
  obtain ⟨S⟩ := sample_exists d n
  obtain ⟨ν,x,hν,hx,⟨P⟩⟩ := h hd hi hj S hβ
  obtain ⟨U,K,hK,F,hdeg,he,hy,he',hF⟩ := hf ν x (hb ν hν) hx
  letI := hK
  rw [←he,←he'] at P
  exact hp hd hdeg hy hF P

theorem finite_discriminant_bound {t : ℂ} (ht : IsAlgebraic ℚ t) :
    ∃ C : ℕ, 0 < C ∧ ∀ {m n : ℕ} {β : ℂ}, Bounded β m m → C*(1+m)^224 ≤ n →
      ∀ V : ValuationSubring ℂ, t ∉ V → t^n*(β-part n t/t) ∉ V := by
  by_cases hi : IsIntegral ℤ t
  · exact ⟨1,by decide,fun _ _ V hn => (hn (integral_mem V hi)).elim⟩
  obtain ⟨a,h⟩ := eventually_atTop.mp (large_precision ht hi)
  obtain ⟨M,hM⟩ := roots_bounded
  refine ⟨(a+M+1)^112,by positivity,fun {m n β} hβ hn V hp hv => ?_⟩
  let k := (a+M+1)*(1+m)^2
  have hk : a ≤ k := (show a ≤ a+M+1 by omega).trans (Nat.le_mul_of_pos_right _ (by positivity))
  have hj : M*m^2 ≤ k := by unfold k;gcongr <;> omega
  have hk' : k^112 ≤ n := by unfold k;rw [mul_pow,←pow_mul];exact hn
  let d : Disk := ⟨V,t,hp⟩
  have hb (ν : ℂ) (hν : (2*ν)^12=β) := (hM m β hβ ν hν).mono hj hj
  apply h k hk hb (d:=d) rfl n hk'
  simpa only [Disk.At,zpow_natCast,d] using hv

end
end ZilberPink.Schneider.Tate
