import ZilberPink.SchneiderArithmetic
import ZilberPink.CommonPole.Denominators

namespace ZilberPink.Schneider.Tate
noncomputable section

structure Disk where
  V : ValuationSubring ℂ
  t : ℂ
  pole : t ∉ V

namespace Disk
variable (d : Disk)
def At (k : ℤ) (x : ℂ) := d.t^k*x ∈ d.V

theorem ne : d.t ≠ 0 := fun h => d.pole (h.symm ▸ d.V.zero_mem)
theorem small : d.t⁻¹ ∈ d.V := (d.V.mem_or_inv_mem d.t).resolve_left d.pole

theorem at_zero (k : ℤ) : d.At k 0 := by simp [At]
theorem at_int (j : ℤ) : d.At 0 j := by simp [At]
theorem at_nat (j : ℕ) : d.At 0 j := by simp [At]
theorem at_of_mem {x : ℂ} (h : x ∈ d.V) : d.At 0 x := by simpa [At] using h
theorem gain (k : ℤ) : d.At k (d.t^(-k)) := by
  rw [At,←zpow_add₀ d.ne,add_neg_cancel,zpow_zero]
  exact d.V.one_mem

namespace At

variable {d} {k l : ℤ} {x y : ℂ}

theorem mono (h : d.At k x) (he : l ≤ k) : d.At l x := by
  let n := (k-l).toNat
  have hh : -(n:ℤ)+k = l := by unfold n;omega
  unfold At
  rw [←hh,zpow_add₀ d.ne,zpow_neg,zpow_natCast,←inv_pow,mul_assoc]
  exact d.V.toSubring.mul_mem (d.V.toSubring.pow_mem d.small n) h

theorem add (h : d.At k x) (g : d.At k y) : d.At k (x+y) := by
  rw [At,mul_add]
  exact d.V.toSubring.add_mem h g

theorem sub (h : d.At k x) (g : d.At k y) : d.At k (x-y) := by
  rw [At,mul_sub]
  exact d.V.toSubring.sub_mem h g

theorem neg (h : d.At k x) : d.At k (-x) := by
  simpa only [zero_sub] using (d.at_zero k).sub h

theorem mul (h : d.At k x) (g : d.At l y) : d.At (k+l) (x*y) := by
  rw [At,zpow_add₀ d.ne,mul_mul_mul_comm]
  exact d.V.toSubring.mul_mem h g

theorem pow (h : d.At k x) (n : ℕ) : d.At (k*n) (x^n) := by
  rw [At,zpow_mul,zpow_natCast,←mul_pow]
  exact d.V.toSubring.pow_mem h n

theorem scale (h : d.At k x) (hy : y ∈ d.V) : d.At k (y*x) := by
  simpa only [zero_add] using (d.at_of_mem hy).mul h

theorem sum {I : Type*} {s : Finset I} {f : I → ℂ} (h : ∀ i ∈ s, d.At k (f i)) :
    d.At k (∑ i ∈ s, f i) := by
  rw [At,Finset.mul_sum]
  exact d.V.toSubring.sum_mem h

end At
end Disk

end
end ZilberPink.Schneider.Tate

/-!
# Algebraic separation in a valuation ring

Fix an algebraic number t outside the ring. The degree of 1/t
controls each prime dividing an integer denominator. A height
bound on the inverse of a nonzero algebraic integer then gives a
precision, in powers of 1/t, that forces vanishing.
-/

namespace ZilberPink.RatioLog

open Legendre.ModularValuation
noncomputable section

theorem clear_local {t : ℂ} (ht : IsAlgebraic ℚ t) :
    ∃ A : ℕ, 0 < A ∧ ∀ V : ValuationSubring ℂ, t ∉ V →
      ∀ {n d : ℕ}, 0 < d → d ≤ 2^n → (t^(A*n)*(d:ℂ))⁻¹ ∈ V := by
  let A := (minpoly ℚ t⁻¹).natDegree + 1
  refine ⟨A,by unfold A;omega,fun V hv {n} => ?_⟩
  have hn : t ≠ 0 := fun he => hv (he ▸ V.zero_mem)
  have hi : t⁻¹ ∈ V.nonunits := V.inv_mem_nonunits_iff.mpr (.inr hv)
  have hj (k : ℕ) : (t^k)⁻¹ ∈ V := by
    rw [←inv_pow];exact V.toSubring.pow_mem (V.nonunits_subset hi) _
  have hp (p : ℕ) (hh : p.Prime) : (t^A*(p:ℂ))⁻¹ ∈ V := by
    by_cases hm : (p:ℂ) ∈ V.nonunits
    · apply (V.mem_or_inv_mem _).resolve_left
      intro hu
      have he : (p:ℂ)/(t⁻¹)^A ∈ V := by rwa [inv_pow,div_inv_eq_mul,mul_comm]
      have := degree_of_local V hh hm (inv_ne_zero hn) hi he ht.isIntegral.inv
      unfold A at this
      omega
    rw [V.mem_nonunits_iff_or,not_or,not_not] at hm
    rw [mul_inv_rev]
    exact V.toSubring.mul_mem hm.2 (hj A)
  induction n with
  | zero =>
    intro d hd he
    have : d = 1 := by simp only [pow_zero] at he;omega
    simp [this,V.one_mem]
  | succ n ih =>
    intro d hd he
    by_cases h : d = 1
    · simpa only [h,Nat.cast_one,mul_one] using hj (A*(n+1))
    obtain ⟨p,hp',q,rfl⟩ := Nat.exists_prime_and_dvd h
    have hq : 0 < q := Nat.pos_of_mul_pos_left hd
    have hh : q ≤ 2^n := by
      have := (Nat.mul_le_mul_right q hp'.two_le).trans he
      rw [pow_succ] at this
      omega
    rw [Nat.mul_succ,pow_add,Nat.cast_mul,show t^(A*n)*t^A*((p:ℂ)*q) =
      (t^A*(p:ℂ))*(t^(A*n)*(q:ℂ)) by ring,mul_inv_rev]
    exact V.toSubring.mul_mem (ih hq hh) (hp p hp')

theorem finite_precision {t : ℂ} (ht : IsAlgebraic ℚ t) :
    ∃ A : ℕ, 0 < A ∧ ∀ {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)
      {v : K} {p : ℕ}, Sized v p → ∀ V : ValuationSubring ℂ, t ∉ V →
      t^(A*(1+p*Module.finrank ℚ K)) * σ v ∈ V → v = 0 := by
  obtain ⟨A,hA,ha⟩ := clear_local ht
  refine ⟨A,hA,fun {K} _ _ σ {v p} hv V hn h => ?_⟩
  by_contra he
  have hσ : σ v ≠ 0 := (map_ne_zero σ).mpr he
  have ht' : t ≠ 0 := fun e => hn (e ▸ V.zero_mem)
  obtain ⟨d,hd,hb,hi⟩ := ProjectiveHeight.exists_denominator v⁻¹
  rw [Height.mulHeight₁_inv] at hb
  have hd' : (d:ℂ) ≠ 0 := by exact_mod_cast hd.ne'
  let n := p*Module.finrank ℚ K
  have hb' : d ≤ 2^n := by exact_mod_cast hb.trans hv.height
  have hu := ha V hn hd hb'
  let R := V.toSubring
  have : IsIntegrallyClosedIn R ℂ := inferInstanceAs (IsIntegrallyClosedIn V ℂ)
  have hj : (d:ℂ)*(σ v)⁻¹ ∈ R := by
    rw [←map_natCast σ d,←map_inv₀,←map_mul]
    exact mem_of_integral R (hi.map σ.toIntAlgHom)
  have hw : t^A ∈ V := by
    change t^(A*(1+n))*σ v ∈ V at h
    have hh := R.mul_mem (R.mul_mem h hj) hu
    rw [mul_add,mul_one,pow_add] at hh
    rwa [show t^A*t^(A*n)*σ v*((d:ℂ)*(σ v)⁻¹)*(t^(A*n)*d)⁻¹=t^A by field_simp] at hh
  have hy := R.mul_mem hw (R.pow_mem ((V.mem_or_inv_mem t).resolve_left hn) (A-1))
  rw [inv_pow,←pow_sub₀ _ ht' (by omega),show A-(A-1)=1 by omega,pow_one] at hy
  exact hn hy

end
end ZilberPink.RatioLog

/-!
# Root approximation over a valuation subring

Apply the valuation test to the linear factors of a monic
polynomial. No completeness or simple-root hypothesis is needed.
-/

namespace ZilberPink.Schneider.Tate

open Polynomial
noncomputable section

variable (V : ValuationSubring ℂ)

private theorem near_one (s : Multiset ℂ) (x r : ℂ) (hs : s ≠ 0)
    (h : r^s.card*(s.map (fun a => x-a)).prod ∈ V) :
    ∃ a ∈ s, r*(x-a) ∈ V := by
  induction s using Multiset.induction_on with
  | empty => exact (hs rfl).elim
  | cons a s ih =>
    rw [Multiset.card_cons,Multiset.map_cons,Multiset.prod_cons,pow_succ] at h
    by_cases he : r*(x-a) ∈ V
    · exact ⟨a,Multiset.mem_cons_self ..,he⟩
    have hn : r*(x-a) ≠ 0 := fun h => he (h.symm ▸ V.zero_mem)
    have hs : s ≠ 0 := fun hz => he (by simpa [hz] using h)
    have hv := V.toSubring.mul_mem h ((V.mem_or_inv_mem _).resolve_left he)
    rw [show ∀ u v : ℂ, u*r*((x-a)*v)*(r*(x-a))⁻¹ = u*v from fun u v => by
      rw [show u*r*((x-a)*v)=u*v*(r*(x-a)) by ring,mul_assoc,mul_inv_cancel₀ hn,mul_one]] at hv
    obtain ⟨b,hb,hb'⟩ := ih hs hv
    exact ⟨b,Multiset.mem_cons_of_mem hb,hb'⟩

theorem near_root {P : Polynomial ℂ} (hp : P.Monic) {d : ℕ} (hd : P.natDegree = d)
    (hn : 0 < d) {x r : ℂ} (h : r^d*P.eval x ∈ V) :
    ∃ a, P.eval a = 0 ∧ r*(x-a) ∈ V := by
  have hs := IsAlgClosed.splits P
  rw [←hd,hs.natDegree_eq_card_roots,hs.eval_eq_prod_roots,hp,one_mul] at h
  have hv : P.roots ≠ 0 := fun hh => by
    rw [←hd,hs.natDegree_eq_card_roots,hh,Multiset.card_zero] at hn
    exact hn.false
  obtain ⟨a,ha,ha'⟩ := near_one V _ _ _ hv h
  exact ⟨a,(mem_roots hp.ne_zero).mp ha,ha'⟩

theorem near_power {d : ℕ} (hd : 0 < d) {x a r : ℂ} (h : r^d*(x^d-a) ∈ V) :
    ∃ y, y^d=a ∧ r*(x-y) ∈ V := by
  let P := X^d-C a
  obtain ⟨y,hy,hy'⟩ := near_root V (P:=P) (monic_X_pow_sub_C _ hd.ne') (natDegree_X_pow_sub_C ..)
    hd (x:=x) (r:=r) (by simpa [P] using h)
  exact ⟨y,sub_eq_zero.mp (by simpa [P] using hy),hy'⟩

theorem near_cubic {x a b r : ℂ} (h : r^3*(x^3-(a*x+b)) ∈ V) :
    ∃ y, y^3=a*y+b ∧ r*(x-y) ∈ V := by
  let P := X^3-(C a*X+C b)
  have hp : P.Monic := by unfold P;monicity!
  have hd : P.natDegree = 3 := by unfold P;compute_degree!
  obtain ⟨y,hy,hy'⟩ := near_root V hp hd (by decide) (x:=x) (r:=r) (by simpa [P] using h)
  exact ⟨y,sub_eq_zero.mp (by simpa [P] using hy),hy'⟩

end
end ZilberPink.Schneider.Tate

/-!
# Compatible choices of elliptic invariants and a point of order two

The cube and square roots can be chosen independently. Their
normalized powers agree. A square root of their quotient gives
one scale for the two invariants and the root of the cubic.
-/

namespace ZilberPink.Schneider.Tate

noncomputable section
variable {V : ValuationSubring ℂ} {t x : ℂ} {n m : ℕ}

theorem weaken (ht : t ∉ V) (h : t^m*x ∈ V) (hn : n ≤ m) : t^n*x ∈ V := by
  have h₀ : t ≠ 0 := fun hh => ht (hh ▸ V.zero_mem)
  have hi := (V.mem_or_inv_mem t).resolve_left ht
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  have hh := V.toSubring.mul_mem h (V.toSubring.pow_mem hi k)
  rw [pow_add,inv_pow,mul_right_comm _ x,mul_assoc (t^n),
    mul_inv_cancel₀ (pow_ne_zero _ h₀),mul_one] at hh
  exact hh

private theorem scale {a b g h β : ℂ} (hg : g ≠ 0) (hh : h ≠ 0) (hβ : β ≠ 0)
    (ha : a^3 = β*g^3/4096) (hb : b^2 = β*h^2/4096) :
    ∃ ν : ℂ, (2*ν)^12 = β ∧ ν^4*g=a ∧ ν^6*h=b := by
  let u := a/g
  let v := b/h
  have hu : u^3=β/4096 := by unfold u;rw [div_pow,ha];field_simp
  have hv : v^2=β/4096 := by unfold v;rw [div_pow,hb];field_simp
  have h₀ : u ≠ 0 := by intro he;rw [he,zero_pow (by decide)] at hu;exact div_ne_zero hβ (by norm_num) hu.symm
  obtain ⟨ν,hn⟩ := IsAlgClosed.exists_pow_nat_eq (v/u) (by decide : 0 < 2)
  have h₄ : ν^4=u := by
    rw [show ν^4=(ν^2)^2 by ring,hn,div_pow,hv,←hu]
    field_simp
  have h₆ : ν^6=v := by rw [show ν^6=ν^2*ν^4 by ring,hn,h₄,div_mul_cancel₀ _ h₀]
  refine ⟨ν,?_,by rw [h₄];exact div_mul_cancel₀ _ hg,by rw [h₆];exact div_mul_cancel₀ _ hh⟩
  rw [show (2*ν)^12=4096*(ν^4)^3 by ring,h₄,hu];ring

theorem compatible {t g h : ℂ} (ht : IsAlgebraic ℚ t)
    (hg : g^3=(4/3:ℂ)^3*(t+768)) (hh : h^2=(8/27:ℂ)^2*(t-960)) :
    ∃ A : ℕ, ∀ V : ValuationSubring ℂ, t ∉ V → ∀ (n l : ℕ) (β G H W : ℂ),
      β ≠ 0 → W/t^l ∈ V → let U := A*(1+l+n)
      t^U*(1728*G^3-(t+768)*β) ∈ V → t^U*(46656*H^2-(t-960)*β) ∈ V →
      t^U*(4*W^3-G*W-H) ∈ V →
      ∃ ν x : ℂ, (2*ν)^12=β ∧ 4*x^3=g*x+h ∧ t^n*(G-ν^4*g) ∈ V ∧ t^n*(W-ν^2*x) ∈ V := by
  obtain ⟨d,_,hd⟩ := RatioLog.clear_local ht
  let b := d*16
  refine ⟨4*b+12,?_⟩
  intro V hv n l β G H W hβ hW U h₁ h₂ h₃
  let R := V.toSubring
  have h₀ : t ≠ 0 := fun he => hv (he ▸ V.zero_mem)
  have g₀ : g ≠ 0 := by
    intro he
    rw [he] at hg
    have he' : t = -768 := by linear_combination (-27/64:ℂ)*hg
    exact hv (he'.symm ▸ R.neg_mem (natCast_mem R 768))
  have h₀' : h ≠ 0 := by
    intro he
    rw [he] at hh
    have he' : t = 960 := by linear_combination (-729/64:ℂ)*hh
    exact hv (he'.symm ▸ natCast_mem R 960)
  let m := b+3*n+l
  have hu : b+3*m ≤ U := by
    unfold U m
    nlinarith only [Nat.zero_le (b*n),Nat.zero_le (b*l),Nat.zero_le l,Nat.zero_le n]
  have div (a k : ℕ) (ha : 0 < a) (hb : a ≤ 2^16) {z : ℂ} (h : t^(b+k)*z ∈ V) :
      t^k*(z/(a:ℂ)) ∈ V := by
    have hs := R.mul_mem h (hd V hv ha hb)
    change t^(b+k)*z*(t^b*(a:ℂ))⁻¹ ∈ R at hs
    rw [pow_add,show t^b*t^k*z*(t^b*(a:ℂ))⁻¹ = t^k*(z/(a:ℂ)) by
      rw [mul_inv_rev,div_eq_mul_inv];field_simp] at hs
    exact hs
  have hg' : (t^m)^3*(G^3-β*g^3/4096) ∈ V := by
    rw [←pow_mul,mul_comm m,hg,show G^3-β*((4/3:ℂ)^3*(t+768))/4096 =
      (1728*G^3-(t+768)*β)/1728 by ring]
    exact div 1728 _ (by decide) (by norm_num) (weaken hv h₁ hu)
  have hh' : (t^m)^2*(H^2-β*h^2/4096) ∈ V := by
    rw [←pow_mul,mul_comm m,hh,show H^2-β*((8/27:ℂ)^2*(t-960))/4096 =
      (46656*H^2-(t-960)*β)/46656 by ring]
    exact div 46656 _ (by decide) (by norm_num) (weaken hv h₂ (by omega))
  obtain ⟨a,ha,hGa⟩ := near_power V (by decide : 0<3) hg'
  obtain ⟨c,hc,hHc⟩ := near_power V (by decide : 0<2) hh'
  obtain ⟨ν,hν,ha',hc'⟩ := scale g₀ h₀' hβ ha hc
  have hn : ν ≠ 0 := fun hz => hβ (by simpa [hz] using hν.symm)
  have hw : (t^n)^3*(W^3-(a/4*W+c/4)) ∈ V := by
    have he : t^(b+3*n)*((G-a)*W) ∈ V := by
      have hs := R.mul_mem hGa hW
      rw [show m = b+3*n+l from rfl,pow_add,show t^(b+3*n)*t^l*(G-a)*(W/t^l) =
        t^(b+3*n)*((G-a)*W) by field_simp] at hs
      exact hs
    have hf := weaken hv hHc (show b+3*n ≤ m by unfold m;omega)
    have hp := weaken hv h₃ (show b+3*n ≤ U by unfold m at hu;omega)
    have hq : t^(b+3*n)*(4*W^3-a*W-c) ∈ V := by
      rw [show 4*W^3-a*W-c = (4*W^3-G*W-H)+(G-a)*W+(H-c) by ring,mul_add,mul_add]
      exact R.add_mem (R.add_mem hp he) hf
    rw [←pow_mul,mul_comm n,show W^3-(a/4*W+c/4) = (4*W^3-a*W-c)/4 by ring]
    exact div 4 _ (by decide) (by norm_num) hq
  obtain ⟨y,hy,hy'⟩ := near_cubic V hw
  refine ⟨ν,y/ν^2,hν,?_,ha'.symm ▸ weaken hv hGa (by unfold m;omega),?_⟩
  · rw [←ha',←hc'] at hy
    field_simp
    linear_combination 4*hy
  rwa [mul_div_cancel₀ _ (pow_ne_zero _ hn)]

end
end ZilberPink.Schneider.Tate
