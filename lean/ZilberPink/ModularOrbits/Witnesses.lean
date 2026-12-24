import ZilberPink.AndreOort.Conjugates
import ZilberPink.AndreOort.Counting
import ZilberPink.ComparisonOrbitLegendre
import ZilberPink.Elliptic.Estimate
import ZilberPink.ModularOrbits.Periods

/-!
# Polynomial bounds for the arithmetic indices of mixed Legendre tuples

Either the parameters or their modular invariants may supply the
joint degree and the coordinate heights. The discriminant is used
at CM coordinates. The bound on the least positive determinant
covers all pairs, with index zero for an unmatched pair.
-/

namespace ZilberPink.Legendre.IsogenyHeight

open Set Coordinates ConjugateCount CM
noncomputable section

theorem invariant_tuple_degree {k : ℕ} {v : Vec k} (hv : ∀ i, IsAlgebraic ℚ (v i)) :
    coordinateDegree (jInvariant ∘ v) ≤ coordinateDegree v := by
  let K := IntermediateField.adjoin ℚ (range v)
  have : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin (by
    rintro _ ⟨j,rfl⟩
    exact (hv j).isIntegral)
  refine IntermediateField.finrank_le_of_le_right (IntermediateField.adjoin_le_iff.mpr ?_ :
    IntermediateField.adjoin ℚ (range (jInvariant ∘ v)) ≤ K)
  rintro _ ⟨i,rfl⟩
  let x : K := ⟨v i,IntermediateField.subset_adjoin ℚ _ (mem_range_self i)⟩
  let y : K := 256 * (1-x+x^2)^3 / (x^2 * (1-x)^2)
  have he : K.val y = jInvariant (v i) := by
    simp only [y,map_div₀,map_mul,map_ofNat,map_pow,map_add,map_sub,map_one]
    rfl
  change jInvariant (v i) ∈ K
  exact he ▸ y.property

private theorem tuple_cost (C : ℝ) :
    ∃ M : ℕ, ∀ {k D : ℕ} {v : Vec k}, coordinateDegree v ≤ D →
      coordinateHeights v (C*D) → ∀ i, Cost (v i) ((2+D)^M) := by
  obtain ⟨L,hL⟩ := exists_nat_ge (C / Real.log 2)
  let K := max L (Module.finrank ℚ Precision.Gaussian.field)
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc : C ≤ (K:ℝ)*Real.log 2 := (div_le_iff₀ hl).mp (hL.trans (Nat.cast_le.mpr (le_max_left ..)))
  refine ⟨K+1,fun {k D} {v} hd hv i => ?_⟩
  have hh : coordinateHeights v ((↑(K*D):ℝ)*Real.log 2) := by
    have hu : C*(D:ℝ) ≤ (↑(K*D):ℝ)*Real.log 2 := by
      rw [Nat.cast_mul,mul_right_comm]
      exact mul_le_mul_of_nonneg_right hc (by positivity)
    exact fun j => ⟨(hv j).1,(hv j).2.mono hu⟩
  have hb : K*D ≤ (2+D)^(K+1) := by
    rw [pow_succ]
    exact Nat.mul_le_mul (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) _)) (by omega)
  exact (hh.arithmeticCost.restrict (fun _ : Fin 1 => i)).mono ((Nat.mul_le_mul (le_max_right ..) hd).trans hb) hb

/-- The exponent is uniform in the number of coordinates. -/
theorem polynomial_indices (C : ℝ) :
    ∃ m : ℕ, ∀ {k D : ℕ} (v : Vec k), (∀ i, v i ∉ twice) →
      ((coordinateDegree v ≤ D ∧ coordinateHeights v (C*D)) ∨
        (coordinateDegree (jInvariant ∘ v) ≤ D ∧ coordinateHeights (jInvariant ∘ v) (C*D))) →
      (∀ i, v i ∈ exceptional → discIndex (v i) ≤ (2+D)^m) ∧
      (∀ i j, matchIndex (v i) (v j) ≤ (2+D)^m) := by
  obtain ⟨M,hM⟩ := tuple_cost C
  obtain ⟨a,ha⟩ := uniform_parameter_cost
  obtain ⟨N,hN⟩ := determinantBound_iff_all.mp determinantBound
  obtain ⟨B,_,hd⟩ := discriminant_arithmeticCost
  obtain ⟨L,hL⟩ := absorb_constant B 4
  let r := (M+1)*(a+1)
  refine ⟨r*max L N,fun {k D} v hv hh => ?_⟩
  let b := 2+D
  have hb : 2 ≤ b := by omega
  let t := b^(M+1)
  have ht : 2 ≤ t := hb.trans (Nat.le_self_pow (by omega) _)
  have hu : 2 ≤ t^(a+1) := ht.trans (Nat.le_self_pow (by omega) _)
  have hc (i) : Cost (v i) (t^(a+1)) := by
    have hk : b^M ≤ t := Nat.pow_le_pow_right (by omega) (by omega)
    rcases hh with h | h
    · exact (hM h.1 h.2 i).mono (hk.trans (Nat.le_self_pow (by omega) _))
    exact (ha ht (hv i) ((hM h.1 h.2 i).mono hk)).mono (Nat.pow_le_pow_right (by omega) (by omega))
  have he : (2+D)^(r*max L N) = (t^(a+1))^(max L N) := by simp only [t,b,r,pow_mul]
  rw [he]
  constructor
  · intro i hi
    exact (hL hu (hd (i:=0) (hc i) (mem_discIndex hi))).trans (Nat.pow_le_pow_right (by omega) (le_max_left ..))
  intro i j
  exact (hN hu (hv i) (hv j) (hc i) (hc j)).trans (Nat.pow_le_pow_right (by omega) (le_max_right ..))

theorem polynomial_indices_power (m : ℕ) :
    ∃ b : ℕ, ∀ {k : ℕ} {H : ℝ}, 2 ≤ H → ∀ (v : Vec k), (∀ i, v i ∉ twice) →
      (∀ i, IsAlgebraic ℚ (v i)) → (coordinateDegree v:ℝ) ≤ H^m →
      coordinateHeights (jInvariant ∘ v) (H^m) →
      (∀ i, v i ∈ exceptional → (discIndex (v i):ℝ) ≤ H^b) ∧
      (∀ i j, (matchIndex (v i) (v j):ℝ) ≤ H^b) := by
  obtain ⟨b,hb⟩ := polynomial_indices 1
  refine ⟨(2+m)*b,fun {k H} hH v hv ha hd hh => ?_⟩
  let D := ⌈H^m⌉₊
  have hD : H^m ≤ (D:ℝ) := Nat.le_ceil _
  have hd' := (invariant_tuple_degree ha).trans (Nat.cast_le.mp (hd.trans hD))
  have ht : coordinateHeights (jInvariant ∘ v) (1*D) := by
    rw [one_mul]
    exact fun i => ⟨(hh i).1,(hh i).2.mono hD⟩
  obtain ⟨h₁,h₂⟩ := hb v hv (.inr ⟨hd',ht⟩)
  have hp : 1 ≤ H^m := one_le_pow₀ (by linarith)
  have hu : (↑((2+D)^b):ℝ) ≤ H^((2+m)*b) := by
    rw [Nat.cast_pow,pow_mul,Nat.cast_add,Nat.cast_ofNat,pow_add]
    refine pow_le_pow_left₀ (by positivity) ?_ b
    have hl : (D:ℝ) ≤ H^m + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    linarith [mul_le_mul_of_nonneg_right (show (4:ℝ) ≤ H^2 by nlinarith) (show 0 ≤ H^m by positivity)]
  exact ⟨fun i hi => (Nat.cast_le.mpr (h₁ i hi)).trans hu,fun i j => (Nat.cast_le.mpr (h₂ i j)).trans hu⟩

/-- The same determinant works in any two markings of the periods. -/
theorem boundedMatch_of_index {x y u v : ℂ} (hx : x ∉ twice) (hy : y ∉ twice) (h : PeriodMatch x y)
    (hu : 0 < u.im) (hv : 0 < v.im) (he : Delta.J u + 768 = jInvariant x)
    (hf : Delta.J v + 768 = jInvariant y) : BoundedMatch u v (matchIndex x y) := by
  obtain ⟨hn,hc⟩ := matchIndex_spec hx hy h
  rw [← he,← hf] at hc
  exact ⟨_,hn,le_rfl,(correspondence_iff_matches hn hu hv).mp hc⟩

end
end ZilberPink.Legendre.IsogenyHeight

/-!
## Small integral relations between reduced periods

On the fundamental domain the imaginary part controls the length of
the denominator of a fractional linear transformation. Both integral
rows of its matrix are then bounded in the standard marking.
-/

namespace ZilberPink.Legendre.IsogenyHeight

open CM
open scoped UpperHalfPlane
noncomputable section

/-- Every valid parameter admits a period on the standard fundamental domain. -/
theorem exists_fundamental_period {x : ℂ} (hx : x ∉ twice) :
    ∃ z : ℍ, z ∈ ModularGroup.fd ∧ Delta.J z + 768 = jInvariant x := by
  have hp := PlaneGraph.mem_pick hx
  let t : ℍ := ⟨(Patch.pick x).value x,(Patch.pick x).positive_value hp⟩
  obtain ⟨g,hg⟩ := ModularGroup.exists_smul_mem_fd t
  refine ⟨g • t,hg,?_⟩
  rw [Delta.modular_J.action g t]
  exact Delta.J_patch _ hp

/-- A CM period gives a quadratic relation with a simple root.
The four entries have the same placement as those of a Hecke match. -/
theorem reduced_cm_coefficients {x : ℂ} {u : ℍ} (hx : x ∈ exceptional)
    (hu : u ∈ ModularGroup.fd) (he : Delta.J u + 768 = jInvariant x) :
    ∃ a b c d : ℤ, |(a:ℝ)| ≤ discIndex x ∧ |(b:ℝ)| ≤ discIndex x ∧
      |(c:ℝ)| ≤ discIndex x ∧ |(d:ℝ)| ≤ discIndex x ∧
      2*(a:ℂ)*(u:ℂ)+b ≠ c ∧ ((a:ℂ)*(u:ℂ)+b)*(u:ℂ) = (c:ℂ)*(u:ℂ)+d := by
  obtain ⟨a,b,d,h,_⟩ := primitivePoints_of_jInvariant hx u.im_pos he
  obtain ⟨ha,hb,hd⟩ := h.reduced_coefficients hu
  refine ⟨a,b,0,-d,by exact_mod_cast ha,by exact_mod_cast hb,by simp,?_,?_,?_⟩
  · rw [Int.cast_neg,abs_neg]
    exact_mod_cast hd
  · intro hh
    have hi := congrArg Complex.im hh
    have hp : (0:ℝ) < a := Int.cast_pos.mpr h.pos
    have ht : 2*(a:ℝ)*u.im = 0 := by simpa [Complex.mul_im,Complex.mul_re] using hi
    exact (mul_pos (by positivity) u.im_pos).ne' ht
  push_cast
  linear_combination h.root

private theorem half_le_im {u : ℍ} (hu : u ∈ ModularGroup.fd) : (1/2:ℝ) ≤ u.im := by
  nlinarith [ModularGroup.three_le_four_mul_im_sq_of_mem_fd hu,u.im_pos]

private theorem row_entries {u : ℍ} (hu : u ∈ ModularGroup.fd) (A : MatZ) (i : Fin 2) :
    |(A i 0 : ℝ)| ≤ 2 * ‖row A u i‖ ∧ |(A i 1 : ℝ)| ≤ 2 * ‖row A u i‖ := by
  have hi : (row A u i).im = (A i 0:ℝ) * u.im := by simp [row,Complex.mul_im]
  have hr : (row A u i).re = (A i 0:ℝ) * u.re + A i 1 := by simp [row,Complex.mul_re]
  have ha : |(A i 0:ℝ)| ≤ 2 * ‖row A u i‖ := by
    have ht := Complex.abs_im_le_norm (row A u i)
    rw [hi,abs_mul,abs_of_pos u.im_pos] at ht
    linarith [mul_le_mul_of_nonneg_left (half_le_im hu) (abs_nonneg (A i 0:ℝ))]
  refine ⟨ha,?_⟩
  have ht : |(A i 0:ℝ) * u.re| ≤ ‖row A u i‖ := by
    rw [abs_mul]
    exact (mul_le_mul ha (show |u.re| ≤ 1/2 from hu.2) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  rw [show (A i 1:ℝ) = (row A u i).re - (A i 0:ℝ)*u.re by linarith]
  exact (abs_sub _ _).trans ((add_le_add (Complex.abs_re_le_norm _) ht).trans_eq (by ring))

/-- The four coefficients have size at most eight times the square
of a common upper bound for the determinant and the imaginary parts. -/
theorem BoundedMatch.reduced_coefficients {u v : ℍ} {N : ℕ} {H : ℝ}
    (hm : BoundedMatch u v N) (hu : u ∈ ModularGroup.fd) (hv : v ∈ ModularGroup.fd)
    (hH : 2 ≤ H) (hu' : u.im ≤ H) (hv' : v.im ≤ H) (hn : (N:ℝ) ≤ H) :
    ∃ a b c d : ℤ, |(a:ℝ)| ≤ 8*H^2 ∧ |(b:ℝ)| ≤ 8*H^2 ∧ |(c:ℝ)| ≤ 8*H^2 ∧ |(d:ℝ)| ≤ 8*H^2 ∧
      a*d ≠ b*c ∧ ((a:ℂ)*(u:ℂ)+b)*(v:ℂ) = (c:ℂ)*(u:ℂ)+d := by
  obtain ⟨n,hp,hb,A,hd,he⟩ := hm
  have hA : 0 < A.det := hd.symm ▸ Nat.cast_pos.mpr hp
  change row A u 0 = (v:ℂ) * row A u 1 at he
  have hne := row_ne hA u.im_pos
  have hf : frac A u = v := (div_eq_iff hne).mpr he
  have hl : ‖row A u 1‖ ≤ 2*H := by
    have ht := frac_im A u
    rw [hf,hd,Int.cast_natCast,←Complex.sq_norm] at ht
    have hh : v.im * ‖row A u 1‖^2 = (n:ℝ) * u.im := (eq_div_iff (pow_ne_zero _ (norm_ne_zero_iff.mpr hne))).mp ht
    have hf' := mul_le_mul ((Nat.cast_le.mpr hb).trans hn) hu' u.im_pos.le (by linarith)
    nlinarith only [hH,hh,hf',mul_le_mul_of_nonneg_right (half_le_im hv) (sq_nonneg ‖row A u 1‖)]
  have hr : ‖(v:ℂ)‖ ≤ 2*H := by
    have ht := Complex.norm_le_abs_re_add_abs_im (v:ℂ)
    change ‖(v:ℂ)‖ ≤ |v.re| + |v.im| at ht
    rw [abs_of_pos v.im_pos] at ht
    linarith [show |v.re| ≤ 1/2 from hv.2]
  have hl' : ‖row A u 0‖ ≤ 4*H^2 := by
    rw [he,norm_mul]
    exact (mul_le_mul hr hl (norm_nonneg _) (by positivity)).trans_eq (by ring)
  obtain ⟨ha,hb'⟩ := row_entries hu A 1
  obtain ⟨hc,hd'⟩ := row_entries hu A 0
  refine ⟨A 1 0,A 1 1,A 0 0,A 0 1,by nlinarith,by nlinarith,by linarith,by linarith,?_,?_⟩
  · rw [Matrix.det_fin_two] at hA
    nlinarith
  exact (mul_comm _ _).trans he.symm

end
end ZilberPink.Legendre.IsogenyHeight

namespace ZilberPink.Coordinates.HorizontalDimension

/-- A common rescaling puts all the integral witnesses in the unit ball. -/
theorem normalize_integers {r : ℕ} (f : Fin r → ℤ) {H : ℝ} (hH : 2 ≤ H) (hf : ∀ i, |(f i:ℝ)| ≤ H) :
    ∃ w : Vec r, ‖w‖ ≤ 1 ∧ BoundedRatios w (2*H) ∧ ∃ t : ℂ, t ≠ 0 ∧ ∀ i, w i = t * f i := by
  let d := ⌈H⌉
  have hd : H ≤ (d:ℝ) := Int.le_ceil _
  have hd' : (d:ℝ) ≤ 2*H := (Int.ceil_lt_add_one H).le.trans (by linarith)
  have hp : 0 < (d:ℝ) := by linarith
  have hn : d ≠ 0 := (Int.cast_pos.mp hp).ne'
  have hz : (d:ℂ) ≠ 0 := Int.cast_ne_zero.mpr hn
  have ht : ‖(d:ℂ)‖ = (d:ℝ) := by rw [Complex.norm_intCast,abs_of_pos hp]
  let w : Vec r := fun i => (d:ℂ)⁻¹ * f i
  refine ⟨w,?_,⟨d,hn,ht.trans_le hd',fun i => ⟨f i,?_,?_⟩⟩,(d:ℂ)⁻¹,inv_ne_zero hz,fun _ => rfl⟩
  · refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
    change ‖(d:ℂ)⁻¹ * (f i:ℂ)‖ ≤ 1
    rw [norm_mul,norm_inv,ht,Complex.norm_intCast]
    exact (inv_mul_le_iff₀ hp).mpr (by simpa using (hf i).trans hd)
  · simp [w,hz]
  rw [Complex.norm_intCast]
  exact (hf i).trans (by linarith)

end ZilberPink.Coordinates.HorizontalDimension

/-!
## Rational witnesses for CM periods and matched pairs

Rescale the integral rows by one common denominator. Both the
equations and the simplicity conditions persist under rescaling.
-/

namespace ZilberPink.Legendre.HeckeExcess

open Coordinates HorizontalDimension IsogenyHeight
open scoped UpperHalfPlane
noncomputable section

variable {k : ℕ} {S : Finset (Fin k)} {r : Fin k → Fin k} {v : Vec k} {z : Fin k → ℍ} {H : ℝ}

theorem reduced_mixed_witness (hv : ∀ i, v i ∉ twice)
    (hs : ∀ i ∈ S, r i = i ∧ v i ∈ exceptional) (hm : ∀ i ∉ S, PeriodMatch (v (r i)) (v i))
    (hz : ∀ i, z i ∈ ModularGroup.fd) (he : ∀ i, Delta.J (z i) + 768 = jInvariant (v i))
    (hH : 2 ≤ H) (hi : ∀ i, (z i).im ≤ H)
    (hd : ∀ i ∈ S, (discIndex (v i):ℝ) ≤ H) (hb : ∀ i ∉ S, (matchIndex (v (r i)) (v i):ℝ) ≤ H) :
    ∃ w : Vec (k*4), ‖w‖ ≤ 1 ∧ BoundedRatios w (16*H^2) ∧
      HeckeEquation r (fun i => z i) w ∧ HeckeSimple S (fun i => z i) w := by
  classical
  have hL : H ≤ 8*H^2 := by nlinarith
  have h (i : Fin k) : ∃ a b c d : ℤ,
      |(a:ℝ)| ≤ 8*H^2 ∧ |(b:ℝ)| ≤ 8*H^2 ∧ |(c:ℝ)| ≤ 8*H^2 ∧ |(d:ℝ)| ≤ 8*H^2 ∧
      ((a:ℂ)*(z (r i):ℂ)+b)*(z i:ℂ) = (c:ℂ)*(z (r i):ℂ)+d ∧
      (i ∉ S → a*d ≠ b*c) ∧ (i ∈ S → 2*(a:ℂ)*(z i:ℂ)+b ≠ c) := by
    by_cases hu : i ∈ S
    · obtain ⟨hr,hc⟩ := hs i hu
      obtain ⟨a,b,c,d,ha',hb',hc',hd',hp,hq⟩ := reduced_cm_coefficients hc (hz i) (he i)
      have ht := (hd i hu).trans hL
      rw [hr]
      exact ⟨a,b,c,d,ha'.trans ht,hb'.trans ht,hc'.trans ht,hd'.trans ht,hq,fun e => (e hu).elim,fun _ => hp⟩
    have hh := boundedMatch_of_index (hv _) (hv i) (hm i hu) (z (r i)).im_pos (z i).im_pos (he _) (he i)
    obtain ⟨a,b,c,d,ha',hb',hc',hd',hp,hq⟩ := hh.reduced_coefficients (hz _) (hz i) hH (hi _) (hi i) (hb i hu)
    exact ⟨a,b,c,d,ha',hb',hc',hd',hq,fun _ => hp,fun e => (hu e).elim⟩
  choose a b c d ha hb' hc hd' he' hm' hs' using h
  let p (i : Fin k) := ![a i,b i,c i,d i]
  have hp (i : Fin k) (j : Fin 4) : |(p i j:ℝ)| ≤ 8*H^2 := by
    fin_cases j
    · exact ha i
    · exact hb' i
    · exact hc i
    exact hd' i
  let A (n : Fin (k*4)) := p (finProdFinEquiv.symm n).1 (finProdFinEquiv.symm n).2
  obtain ⟨w,hw,hq,t,ht,hp'⟩ := normalize_integers A (hH.trans hL) (fun _ => hp _ _)
  have hw' (i : Fin k) (j : Fin 4) : entry w i j = t * p i j := by
    simp only [entry,hp',A,Segre.index,Equiv.symm_apply_apply]
  rw [show 2*(8*H^2) = 16*H^2 by ring] at hq
  refine ⟨w,hw,hq,fun i => ?_,fun i hi' => ?_,fun i hi' => ?_⟩
  · simp only [hw']
    change (t*(a i:ℂ)*(z (r i):ℂ) + t*b i)*(z i:ℂ) = t*(c i:ℂ)*(z (r i):ℂ) + t*d i
    linear_combination t * he' i
  · simp only [hw']
    change t*(a i:ℂ)*(t*d i) ≠ t*(b i:ℂ)*(t*c i)
    have hn : (a i:ℂ) * d i ≠ (b i:ℂ) * c i := by exact_mod_cast hm' i hi'
    intro hh
    apply hn
    apply mul_left_cancel₀ (pow_ne_zero 2 ht)
    linear_combination hh
  simp only [hw']
  change 2*(t*(a i:ℂ))*(z i:ℂ) + t*b i ≠ t*c i
  intro hh
  apply hs' i hi'
  apply mul_left_cancel₀ ht
  linear_combination hh

open ConjugateCount
open private shift_bound from ZilberPink.AndreOort.Counting

/-- The number of possible shifts per slot grows at most linearly in
the archimedean cutoff, independently of the index exponent. -/
theorem cover_indices (m : ℕ) :
    ∃ A : ℝ, 2 ≤ A ∧ ∃ b : ℕ, ∀ {k : ℕ} {S : Finset (Fin k)} {r : Fin k → Fin k} {H : ℝ}, A ≤ H →
      ∀ (v : Vec k), (∀ i, v i ∉ twice) →
        (∀ i ∈ S, r i = i ∧ v i ∈ exceptional) → (∀ i ∉ S, PeriodMatch (v (r i)) (v i)) →
        (∀ i, Real.log (max 1 ‖jInvariant (v i)‖) ≤ H) →
        (∀ i, v i ∈ exceptional → (discIndex (v i):ℝ) ≤ H^m) →
        (∀ i j, (matchIndex (v i) (v j):ℝ) ≤ H^m) →
        ∃ (n : Fin k → Fin ⌊2*H⌋₊) (z : Vec k) (w : Vec (k*4)),
          (∀ i, (1/2:ℝ) ≤ (z i).im ∧ Delta.J (z i)+768 = jInvariant (v i) ∧
            ‖z i - Complex.I * ((n i).val:ℂ)‖ ≤ 3) ∧
          ‖w‖ ≤ 1 ∧ BoundedRatios w (H^b) ∧ HeckeEquation r z w ∧ HeckeSimple S z w := by
  obtain ⟨A,hA,h⟩ := log_lower
  refine ⟨A+1,by linarith,4+(m+2)*2,?_⟩
  intro k S r H hH v hv hs hm hl hD hM
  have h₂ : 2 ≤ H := by linarith
  have h₁ : 1 ≤ H := by linarith
  choose z hz he using fun i => exists_fundamental_period (hv i)
  have hi (i) : (z i).im + 1 ≤ 2*H := by
    have ht := h (z i)
    rw [he i] at ht
    linarith [hl i]
  have hn (i) : ⌊(z i).im⌋₊ < ⌊2*H⌋₊ := by
    apply Nat.lt_of_succ_le
    apply Nat.le_floor
    rw [Nat.cast_succ]
    exact (add_le_add_left (Nat.floor_le (z i).im_pos.le) 1).trans (hi i)
  let n : Fin k → Fin ⌊2*H⌋₊ := fun i => ⟨⌊(z i).im⌋₊,hn i⟩
  have hq : 2*H ≤ H^(m+2) := (show 2*H ≤ H^2 by nlinarith).trans (pow_le_pow_right₀ h₁ (by omega))
  have hr : H^m ≤ H^(m+2) := pow_le_pow_right₀ h₁ (by omega)
  obtain ⟨w,hw,ht,he',hs'⟩ := reduced_mixed_witness hv hs hm hz he (by linarith : 2 ≤ H^(m+2))
    (fun i => (le_add_of_nonneg_right zero_le_one).trans ((hi i).trans hq))
    (fun i hi' => (hD i (hs i hi').2).trans hr) (fun i _ => (hM _ i).trans hr)
  refine ⟨n,fun i => z i,w,fun i => ?_,hw,ht.mono ?_,he',hs'⟩
  · obtain ⟨h₃,h₄,_⟩ := shift_bound _ (hz i)
    exact ⟨h₃,he i,h₄⟩
  rw [pow_add H 4,pow_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  exact (by norm_num : (16:ℝ) = 2^4).trans_le (pow_le_pow_left₀ (by positivity) h₂ 4)

end
end ZilberPink.Legendre.HeckeExcess
