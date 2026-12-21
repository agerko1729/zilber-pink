import ZilberPink.Elliptic.Taylor
import ZilberPink.RatioLogSiegel

/-!
# Clearing all slope coefficients at once

One factorial and a power of the data denominator clear the
Taylor coefficients of a single coordinate through the chosen
order. Cubing this denominator clears every trivariate monomial.
-/

namespace ZilberPink.Schneider.Curve

open RatioLog Polynomial
noncomputable section

variable {K : Type} [Field K]

structure JetInput.Cleared (U : JetInput K) (a m : ℕ) : Prop where
  x : Sized ((a:K) * U.x) m
  y : Sized ((a:K) * U.y) m
  h : Sized ((a:K)^2 * U.h) m

namespace RayInput

structure Cleared (T : RayInput K) (a m : ℕ) : Prop where
  pos : 0 < a
  small : a ≤ 2^m
  left : T.left.Cleared a m
  right : T.right.Cleared a m
  speed₁ : Sized ((a:K) * T.a) m
  speed₂ : Sized ((a:K) * T.b) m

variable {a m L H b d : ℕ}

private theorem sized_sum {I : Type} (s : Finset I) (f : I → K)
    (hf : ∀ i ∈ s, Sized (f i) b) (hc : s.card ≤ 2^m) :
    Sized (∑ i ∈ s, f i) (m+b) := by
  classical
  rw [←Finset.sum_attach]
  exact Sized.sum (fun i : s => hf i.val i.property) (by simpa using hc)

private def Bounded (H b : ℕ) (p : K[X]) := ∀ n ≤ H, Sized (p.coeff n) b

private theorem Bounded.linear {x y : K} (hx : Sized x m) (hy : Sized y m) :
    Bounded H m (C x + C y * X) := by
  intro n _
  rcases n with _ | _ | n
  · simpa using hx
  · simpa using hy
  simpa [coeff_C,coeff_X] using Sized.nat (K:=K) (Nat.zero_le (2^m))

private theorem Bounded.mul {p q : K[X]} (hf : Bounded H b p) (hg : Bounded H d q)
    (hH : H+1 ≤ 2^m) : Bounded H (m+(b+d)) (p*q) := by
  intro n hn
  rw [coeff_mul]
  refine sized_sum _ _ ?_ (by rw [Finset.Nat.card_antidiagonal]; omega)
  intro i hi
  have he := Finset.mem_antidiagonal.mp hi
  exact (hf _ (by omega)).mul (hg _ (by omega))

private theorem Bounded.pow {p : K[X]} (hf : Bounded H b p) (hH : H+1 ≤ 2^m) (r : ℕ) :
    Bounded H ((m+b)*r) (p^r) := by
  induction r with
  | zero =>
    have h₀ : Sized (0:K) 0 := by simpa using Sized.nat (K:=K) (show 0 ≤ 2^0 by decide)
    have h₁ : Sized (1:K) 0 := by simpa using Sized.nat (K:=K) (show 1 ≤ 2^0 by decide)
    simpa using Bounded.linear (H:=H) h₁ h₀
  | succ r ih =>
    rw [pow_succ',show (m+b)*(r+1) = m+(b+(m+b)*r) by ring]
    exact hf.mul ih hH

private theorem conv_bound {p q : ℕ → K[X]} {x y : K}
    (hp : ∀ r ≤ H, Bounded H b (C x * p r)) (hq : ∀ r ≤ H, Bounded H d (C y * q r))
    (hH : H+1 ≤ 2^m) (r : ℕ) (hr : r ≤ H) :
    Bounded H (m+(m+(b+d))) (C (x*y) * conv p q r) := by
  intro n hn
  rw [conv,Finset.mul_sum,finsetSum_coeff]
  refine sized_sum _ _ ?_ (by rw [Finset.card_range]; omega)
  intro k hk
  rw [Finset.mem_range] at hk
  rw [map_mul,mul_mul_mul_comm]
  exact ((hp k (by omega)).mul (hq (r-k) (by omega)) hH) n hn

def denominator (a L H : ℕ) := H.factorial * a^(L+2*H)

theorem denominator_pos (ha : 0 < a) (L H : ℕ) : 0 < denominator a L H :=
  mul_pos (Nat.factorial_pos _) (pow_pos ha _)

private theorem denominator_bound (ha : a ≤ 2^m) (hn : L+2*H+6 ≤ 2^m) :
    denominator a L H ≤ 2^(m*H+m*(L+2*H)) := by
  rw [denominator,pow_add 2,pow_mul,pow_mul]
  exact Nat.mul_le_mul ((Nat.factorial_le_pow H).trans (Nat.pow_le_pow_left (by omega) H))
    (Nat.pow_le_pow_left ha _)

variable [CharZero K] {σ : K →+* ℂ} {D E : Curve} {u v α β : ℂ}

private def expense (L H m : ℕ) := 10*(L+H+1)*(m+1)

private theorem term_bound {U : JetInput K} (hu : U.Realizes σ D u) (hz : u ∉ D.L.lattice)
    (ha : 0 < a) (hm : a ≤ 2^m) (hU : U.Cleared a m) (hn : L+2*H+6 ≤ 2^m)
    {p : K[X]} (hp : Bounded H m (C (a:K) * p)) {i r : ℕ} (hi : i ≤ L) (hr : r ≤ H) :
    Bounded H (expense L H m) (C (denominator a L H:K) * U.term p i r) := by
  let N := L+2*H
  have ht : i+2*r ≤ N := by unfold N; omega
  let z := jetNumerator (a:K) ((a:K)^2*U.h) ((a:K)*U.x) ((a:K)*U.y) i r
  have hb : Sized z (m*N+(3*m+3)*r) :=
    jetNumerator_bound (Sized.nat hm) hU.h hU.x hU.y hn ht
  have hd : r.factorial * a^(i+2*r) ∣ denominator a L H :=
    mul_dvd_mul (Nat.factorial_dvd_factorial hr) (pow_dvd_pow a ht)
  obtain ⟨b,hb'⟩ := hd
  have hh : b ≤ denominator a L H :=
    Nat.le_of_dvd (denominator_pos ha L H) ⟨_,hb'.trans (mul_comm ..)⟩
  have hg : Sized (b:K) (m*H+m*N) := Sized.nat (hh.trans (denominator_bound hm hn))
  have he : (denominator a L H:K) * U.entry i r = ((b:K)*z) * (a:K)^r := by
    have h := hu.entry_scaled hz (Nat.cast_ne_zero.mpr ha.ne' : (a:K) ≠ 0) i r
    rw [hb',Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,show i+2*r = (i+r)+r by omega,pow_add]
    unfold z
    rw [←h]
    ring
  have hP : C (denominator a L H:K) * U.term p i r = C ((b:K)*z) * (C (a:K) * p)^r := by
    rw [JetInput.term,←mul_assoc,←map_mul,he,map_mul,map_pow,mul_pow,mul_assoc]
  intro k hk
  rw [hP,coeff_C_mul]
  have hH : H+1 ≤ 2^m := by omega
  refine ((hg.mul hb).mul ((hp.pow hH r) k hk)).mono ?_
  have h := Nat.mul_le_mul_left (5*m+3) hr
  unfold expense N
  ring_nf at h ⊢
  omega

def jetBudget (L H m : ℕ) := 40*(L+H+1)*(m+1)

theorem denominator_cube_bound (ha : a ≤ 2^m) (hn : L+2*H+6 ≤ 2^m) :
    denominator a L H ^ 3 ≤ 2^(jetBudget L H m) := by
  refine (Nat.pow_le_pow_left (denominator_bound ha hn) 3).trans ?_
  rw [←pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  unfold jetBudget
  ring_nf
  omega

variable {T : RayInput K} (h : T.Realizes σ D E u v α β)
    (hu : u ∉ D.L.lattice) (hv : v ∉ E.L.lattice) (hT : T.Cleared a m) (hn : L+2*H+6 ≤ 2^m)

include h hu hv hT hn in
/-- One denominator and one bound for every table entry and slope coefficient. -/
theorem Realizes.basis_bound {i j k r : ℕ} (hi : i ≤ L) (hj : j ≤ L) (hk : k ≤ L) (hr : r ≤ H) (n : ℕ) :
    Sized (((denominator a L H ^ 3:ℕ):K) * (T.basis i j k r).coeff n) (jetBudget L H m) := by
  by_cases he : n ≤ H
  swap
  · rw [coeff_eq_zero_of_natDegree_lt ((T.basis_degree ..).trans_lt (by omega)),mul_zero]
    simpa using Sized.nat (K:=K) (Nat.zero_le (2^(jetBudget L H m)))
  have h₀ : Sized (0:K) m := by simpa using Sized.nat (K:=K) (Nat.zero_le (2^m))
  have ha := Sized.nat (K:=K) hT.small
  have h₁ : Bounded H m (C (a:K) * 1) := by simpa using Bounded.linear (H:=H) ha h₀
  have h₂ : Bounded H m (C (a:K) * X) := by simpa using Bounded.linear (H:=H) h₀ ha
  have h₃ : Bounded H m (C (a:K) * T.speed) := by
    rw [speed,mul_add,←mul_assoc,←map_mul,←map_mul]
    exact Bounded.linear hT.speed₁ hT.speed₂
  have hf (t : ℕ) (ht : t ≤ H) := term_bound h.left hu hT.pos hT.small hT.left hn h₁ hi ht
  have hg (t : ℕ) (ht : t ≤ H) := term_bound h.left hu hT.pos hT.small hT.left hn h₂ hj ht
  have hw (t : ℕ) (ht : t ≤ H) := term_bound h.right hv hT.pos hT.small hT.right hn h₃ hk ht
  have hH : H+1 ≤ 2^m := by omega
  have hs := conv_bound (conv_bound hf hg hH) hw hH r hr n he
  rw [coeff_C_mul] at hs
  rw [Nat.cast_pow,pow_succ,pow_two,basis]
  refine hs.mono ?_
  unfold expense jetBudget
  ring_nf
  omega

omit [CharZero K] in
private theorem coeff_poly_scaled (T : RayInput K) (c : Table L) (d : K) (r n : ℕ) :
    d * (T.poly c r).coeff n = ∑ i, ∑ j, ∑ k, (c i j k:K) * (d * (T.basis i.val j.val k.val r).coeff n) := by
  simp only [poly,finsetSum_coeff,coeff_C_mul,Finset.mul_sum,mul_left_comm d]

include h hu hv hT hn in
theorem Realizes.poly_bound {c : Table L} (hc : ∀ i j k, |c i j k| ≤ 2^b)
    {r : ℕ} (hr : r ≤ H) (n : ℕ) :
    Sized (((denominator a L H ^ 3:ℕ):K) * (T.poly c r).coeff n) (3*m+b+jetBudget L H m) := by
  rw [coeff_poly_scaled,show 3*m+b+jetBudget L H m = m+(m+(m+(b+jetBudget L H m))) by omega]
  have hd : Fintype.card (Fin (L+1)) ≤ 2^m := by rw [Fintype.card_fin]; omega
  refine Sized.sum (fun i => Sized.sum (fun j => Sized.sum (fun k => ?_) hd) hd) hd
  exact (Sized.int (hc i j k)).mul
    (h.basis_bound hu hv hT hn (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt)
      (Nat.le_of_lt_succ k.isLt) hr n)

include h hu hv hT hn in
/-- Vanishing to order H simultaneously at all complex slopes.
The unknown table has rational integer coefficients. -/
theorem Realizes.exists_auxiliary [NumberField K]
    (hr : 6 * Module.finrank ℚ K * H^2 < (L+1)^3) :
    ∃ c : Table L, c ≠ 0 ∧ (∀ i j k, |c i j k| ≤ 2^(jetBudget L H m + 3)) ∧
      ∀ r < H, T.poly c r = 0 := by
  let d := denominator a L H ^ 3
  have hd : (d:K) ≠ 0 := Nat.cast_ne_zero.mpr (pow_pos (denominator_pos hT.pos L H) _).ne'
  let J := Fin (L+1) × Fin (L+1) × Fin (L+1)
  let A := fun (x : Fin H × Fin H) (y : J) => (d:K) * (T.basis y.1 y.2.1 y.2.2 x.1).coeff x.2
  have hA (x : Fin H × Fin H) (y : J) : Sized (A x y) (jetBudget L H m) :=
    h.basis_bound hu hv hT hn (Nat.le_of_lt_succ y.1.isLt) (Nat.le_of_lt_succ y.2.1.isLt)
      (Nat.le_of_lt_succ y.2.2.isLt) x.1.isLt.le x.2
  have hJ : Fintype.card J = (L+1)^3 := by simp only [J,Fintype.card_prod,Fintype.card_fin]; ring
  have hcost : Fintype.card J ≤ 2^(jetBudget L H m) := by
    rw [hJ]
    refine (Nat.pow_le_pow_left (by omega : L+1 ≤ 2^m) 3).trans ?_
    rw [←pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    unfold jetBudget
    ring_nf
    omega
  obtain ⟨c,hc,hb,he⟩ := exists_small_kernel A hA hcost
    (by simpa only [hJ,Fintype.card_prod,Fintype.card_fin,pow_two] using hr)
  let t : Table L := fun i j k => c (i,j,k)
  have ht : t ≠ 0 := by
    intro hz
    apply hc
    funext y
    exact congrFun (congrFun (congrFun hz y.1) y.2.1) y.2.2
  refine ⟨t,ht,fun i j k => hb (i,j,k),?_⟩
  intro r hr'
  ext n
  rw [coeff_zero]
  by_cases hn' : n < H
  · have hz := he (⟨r,hr'⟩,⟨n,hn'⟩)
    simp only [J,A,Fintype.sum_prod_type] at hz
    apply (mul_eq_zero.mp ?_).resolve_left hd
    rw [coeff_poly_scaled]
    exact hz
  exact coeff_eq_zero_of_natDegree_lt ((T.poly_degree t r).trans_lt (by omega))

end RayInput
end
end ZilberPink.Schneider.Curve
