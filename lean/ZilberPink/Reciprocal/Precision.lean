import ZilberPink.HeckeRatio.Valuations
import ZilberPink.Reciprocal.Equations

/-!
# Approximation by roots at finite places
-/

/-!
## Leading ratios of a reciprocal plane equation

For the coordinates `x, b⁻¹`, put `v = x*b`. At poles of x,
a fixed integer clears both v and x times the product of the
normalized leading factors, counted with multiplicity.
-/

namespace ZilberPink.Legendre.CM.Node.HeckeTarget.Reciprocal
open Polynomial DiscPart DiscPart.Plane
noncomputable section

def errors (M : Multiset Coeff) (v : ℂ) := (M.map (fun c : Coeff => (c:ℂ)*v-1)).prod

private theorem initial_zero (F : Curve) {d : ℕ} (h : PureTerms F d) :
    aeval (0:ℂ) (initial (equation F d)) ≠ 0 := by
  let e : Fin 2 →₀ ℕ := Finsupp.single 1 d
  have hi (i : Fin 2 →₀ ℕ) (hi : i ∈ F.support) (hne : i ≠ e) : d-i 1 ≠ 0 := by
    have hb := (MvPolynomial.le_totalDegree hi).trans h.degree_le
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl), Fin.sum_univ_two] at hb
    intro hh
    apply hne
    ext j
    fin_cases j <;> simp [e] <;> omega
  rw [initial_eval, equation, map_sum, Finset.sum_eq_single_of_mem e (MvPolynomial.mem_support_iff.mpr h.second)]
  · simpa [e] using h.second
  intro i hm hn
  simp only [map_mul, map_pow, ev_X, zero_pow (hi i hm hn), mul_zero]

private theorem normalize (M : Multiset Coeff) (h : 0 ∉ M) :
    ∃ (S : Multiset Coeff) (a : Coeff), ∀ v, errors S v = (a:ℂ)*(M.map (fun r : Coeff => v-(r:ℂ))).prod := by
  induction M using Multiset.induction_on with
  | empty => exact ⟨0, 1, by simp [errors]⟩
  | cons r M ih =>
    have hr : (r:ℂ) ≠ 0 := by exact_mod_cast (show r ≠ 0 from fun he => h (by simp [he]))
    obtain ⟨S, a, ha⟩ := ih (fun he => h (by simp [he]))
    refine ⟨r⁻¹ ::ₘ S, r⁻¹*a, fun v => ?_⟩
    simp only [errors, Multiset.map_cons, Multiset.prod_cons]
    change ((r:ℂ)⁻¹*v-1)*errors S v = ((r:ℂ)⁻¹*a)*_
    rw [ha, show (r:ℂ)⁻¹*v-1 = (r:ℂ)⁻¹*(v-r) by rw [mul_sub, inv_mul_cancel₀ hr]]
    ring

private theorem leading (R : Pol) (h₀ : aeval (0:ℂ) R ≠ 0) :
    ∃ (S : Multiset Coeff) (a : Coeff), ∀ v, errors S v = (a:ℂ)*aeval v R := by
  have : IsAlgClosure ℚ Coeff := algebraicClosure.isAlgClosure ℚ ℂ
  have : IsAlgClosed Coeff := IsAlgClosure.isAlgClosed ℚ
  have hR : R ≠ 0 := fun h => h₀ (by rw [h, map_zero])
  have h : 0 ∉ R.roots := by
    intro h
    have he := (mem_roots hR).mp h
    apply h₀
    rw [show (0:ℂ) = algebraMap Coeff ℂ 0 from rfl, aeval_algebraMap_apply_eq_algebraMap_eval,
      show R.eval 0 = 0 from he]
  obtain ⟨S, a, ha⟩ := normalize R.roots h
  refine ⟨S, a/R.leadingCoeff, fun v => ?_⟩
  have h := congrArg (aeval v) (IsAlgClosed.splits R).eq_prod_roots
  rw [map_mul, aeval_C, map_multiset_prod, Multiset.map_map] at h
  simp only [Function.comp_def, map_sub, aeval_X, aeval_C] at h
  have hv : (R.leadingCoeff:ℂ) ≠ 0 := by exact_mod_cast leadingCoeff_ne_zero.mpr hR
  change aeval v R = (R.leadingCoeff:ℂ) * _ at h
  change errors S v = ((a:ℂ)/R.leadingCoeff)*aeval v R
  rw [ha, h, ←mul_assoc, div_mul_cancel₀ _ hv]
  rfl

private structure Place (F : Curve) where
  V : ValuationSubring ℂ
  x : ℂ
  b : ℂ
  hx : x ≠ 0
  hb : b ≠ 0
  eqn : MvPolynomial.aeval ![x, b⁻¹] F = 0

private theorem clear_multiple {I : Type} {V : I → ValuationSubring ℂ} {x f : I → ℂ}
    (h : f ∈ bounded V x) :
    ∃ B : ℕ, 0 < B ∧ ∀ {D : ℕ}, B ∣ D → ∀ i, (D:ℂ)*x i ∉ V i → (D:ℂ)*f i ∈ V i := by
  obtain ⟨B, hB, h⟩ := h
  refine ⟨B, hB, ?_⟩
  rintro D ⟨q, rfl⟩ i hi
  have he {u : ℂ} (h : (B:ℂ)*u ∈ V i) : (↑(B*q):ℂ)*u ∈ V i := by
    rw [Nat.cast_mul, mul_right_comm]
    exact (V i).toSubring.mul_mem h (natCast_mem _ _)
  exact he (h i (mt he hi))

theorem product_bound (F : Curve) {d : ℕ} (hf : PureTerms F d) {t : ℂ} (ht : IsAlgebraic ℚ t) :
    ∃ (D : ℕ) (M : Multiset Coeff), 0 < D ∧ ∀ (V : ValuationSubring ℂ) {x b : ℂ},
      b ≠ 0 → MvPolynomial.aeval ![x, b⁻¹] F = 0 → (D:ℂ)*x ∉ V →
      (D:ℂ)*t ∈ V ∧ (D:ℂ)*(x*b) ∈ V ∧ (D:ℂ)*(x*errors M (x*b)) ∈ V := by
  let G := equation F d
  obtain ⟨M, c, hc⟩ := leading (initial G) (initial_zero F hf)
  obtain ⟨H, hH⟩ := initial_difference G
  let v := fun i : Place F => i.x*i.b
  let R := bounded (Place.V : Place F → _) Place.x
  have hv : v ∈ R := by
    obtain ⟨D, _, hD, _, h⟩ := extreme_places F 0 1 (by decide) hf.positive hf.degree_le hf.first
    refine ⟨D, hD, fun i hi => ?_⟩
    have hh := (h _ i.eqn).1 i.V
    have hb : i.b ∈ i.V := (i.V.mem_or_inv_mem i.b).resolve_right fun he =>
      hi (by simpa using hh 1 i.V.one_mem (by simpa using he))
    have hw := hh i.b hb (by simp [i.hb])
    change i.b*D*i.x ∈ i.V at hw
    rwa [show (D:ℂ)*v i = i.b*D*i.x by unfold v; ring]
  have hp : (fun i : Place F => i.x*errors M (v i)) ∈ R := by
    convert R.neg_mem (bounded_mul (bounded_const c) (bounded_ev hv H)) using 1
    funext i
    have he : ev i.x⁻¹ (v i) G = 0 := by
      unfold G
      rw [equation_eval F hf.degree_le (inv_ne_zero i.hx) (mul_ne_zero i.hx i.hb),
        inv_inv, show i.x⁻¹*v i=i.b by unfold v; rw [←mul_assoc, inv_mul_cancel₀ i.hx, one_mul], i.eqn, mul_zero]
    have h := congrArg (ev i.x⁻¹ (v i)) hH
    rw [he, map_add, ev_const, map_mul, ev_C, aeval_X] at h
    change i.x*errors M (v i) = -((c:ℂ)*ev i.x⁻¹ (v i) H)
    rw [hc]
    linear_combination -(c:ℂ)*i.x*h - (c:ℂ)*ev i.x⁻¹ (v i) H * (mul_inv_cancel₀ i.hx)
  have ha : (fun _ : Place F => t) ∈ R := bounded_const ⟨t, mem_algebraicClosure_iff.mpr ht⟩
  obtain ⟨A, hA, ha⟩ := clear_multiple ha
  obtain ⟨B, hB, hb⟩ := clear_multiple hv
  obtain ⟨C, hC, hc⟩ := clear_multiple hp
  refine ⟨A*B*C, M, by positivity, fun V {x b} h₁ h₂ h₃ => ?_⟩
  let i : Place F := ⟨V, x, b, (mul_ne_zero_iff.mp (pole_ne V h₃)).2, h₁, h₂⟩
  exact ⟨ha ((dvd_mul_right A B).trans (dvd_mul_right _ _)) i h₃,
    hb ((dvd_mul_left B A).trans (dvd_mul_right _ _)) i h₃, hc (dvd_mul_left C _) i h₃⟩

end
end ZilberPink.Legendre.CM.Node.HeckeTarget.Reciprocal

/-!
## Approximation at a finite place

A sufficiently large pole of x forces its partner to lie close
to the shift t. The same precision applies to a normalized
leading factor, with a choice from a fixed finite set.
-/

namespace ZilberPink.Legendre.CM.Node.HeckeTarget
open DiscPart ModularValuation Reciprocal
noncomputable section

private theorem choose_factor (V : ValuationSubring ℂ) (M : Multiset Coeff) (z v : ℂ)
    (h : z^M.card*errors M v ∈ V.nonunits) : ∃ c ∈ M, z*((c:ℂ)*v-1) ∈ V := by
  induction M using Multiset.induction_on with
  | empty => simp [errors, V.mem_nonunits_iff_or, V.one_mem] at h
  | cons c M ih =>
    let a := z*((c:ℂ)*v-1)
    by_cases ha : a ∈ V
    · exact ⟨c, by simp, ha⟩
    have hm : a*(z^M.card*errors M v) ∈ V.nonunits := by
      convert h using 1
      simp only [a, errors, Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ]
      ring
    have hu := mul_nonunit V ((V.mem_or_inv_mem a).resolve_left ha) hm
    rw [←mul_assoc, inv_mul_cancel₀ (pole_ne V ha), one_mul] at hu
    obtain ⟨b, hb, hv⟩ := ih hu
    exact ⟨b, by simp [hb], hv⟩

theorem reciprocal_precision (F : MvPolynomial (Fin 2) Coeff) {d : ℕ}
    (hf : PureTerms F d) {t : ℂ} (ht : IsAlgebraic ℚ t) :
    ∃ (D : ℕ) (C : Finset Coeff), 0 < D ∧ ∀ (V : ValuationSubring ℂ) {k : ℕ} {x y : ℂ},
      0 < k → y ≠ t → MvPolynomial.aeval ![x, (y-t)⁻¹] F = 0 → (x ∉ V → y ∉ V) →
      (D:ℂ)^(k+1)*x ∉ V → ∃ c ∈ C,
        let w := (c:ℂ)*x*(y-t)
        t ∉ V ∧ w ∈ V ∧ x ∉ V ∧ y ∉ V ∧ t/x ∈ V ∧ t/y ∈ V ∧
          t^k/x ∈ V ∧ t^k*(y-t) ∈ V ∧ t^k*(w-1) ∈ V := by
  classical
  obtain ⟨D, M, hD, hh⟩ := product_bound F hf ht
  refine ⟨D^(M.card+1), M.toFinset, by positivity, fun V {k x y} hk hy hf hm hd => ?_⟩
  let R := V.toSubring
  let K := (M.card+1)*k
  have h₁ : k ≤ K := Nat.le_mul_of_pos_left _ (by omega)
  have h₂ : k*M.card ≤ K := by unfold K; rw [add_mul, one_mul, mul_comm k]; omega
  have hD' : (D:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have deep {n : ℕ} (hn : n ≤ K) : (D:ℂ)^(n+1)*x ∉ V := by
    intro h
    apply hd
    have he : n+1 ≤ (M.card+1)*(k+1) := by rw [mul_add, mul_one]; unfold K at hn; omega
    rw [Nat.cast_pow, ←pow_mul, ←Nat.sub_add_cancel he, pow_add, mul_assoc]
    exact R.mul_mem (R.pow_mem (natCast_mem R D) _) h
  have hDx : (D:ℂ)*x ∉ V := by simpa using deep (Nat.zero_le _)
  have hx : x ∉ V := fun h => hDx (R.mul_mem (natCast_mem R D) h)
  have hx' := pole_ne V hx
  obtain ⟨ht, hb, he⟩ := hh V (sub_ne_zero.mpr hy) hf hDx
  have small {n : ℕ} (hn : n ≤ K) {u : ℂ} (hu : (D:ℂ)*(x*u) ∈ V) : t^n*u ∈ V.nonunits := by
    have h := mul_nonunit V (R.mul_mem (R.pow_mem ht n) hu) (inv_small V (deep hn))
    rw [mul_pow, pow_succ] at h
    convert h using 1
    field_simp
  have hi {n : ℕ} (hn : n ≤ K) : t^n/x ∈ V := by
    rw [div_eq_mul_inv]
    apply V.nonunits_subset (small hn ?_)
    rw [mul_inv_cancel₀ hx', mul_one]
    exact natCast_mem R D
  have hb' : y-t ∈ V := by simpa using V.nonunits_subset (small (Nat.zero_le _) hb)
  have hy' := hm hx
  have ht' : t ∉ V := fun h => hy' (by simpa using R.add_mem hb' h)
  have ht₁ : t/y ∈ V := by
    rw [show t/y=1-(y-t)*y⁻¹ by field_simp [pole_ne V hy']; ring]
    exact R.sub_mem R.one_mem (R.mul_mem hb' ((V.mem_or_inv_mem _).resolve_left hy'))
  have hp := small h₂ he
  rw [pow_mul] at hp
  obtain ⟨c, hc, h⟩ := choose_factor V M (t^k) (x*(y-t)) hp
  rw [←mul_assoc (c:ℂ)] at h
  have hw := R.mul_mem (R.pow_mem ((V.mem_or_inv_mem _).resolve_left ht') k) h
  rw [inv_pow, ←mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (pole_ne V ht')), one_mul] at hw
  exact ⟨c, Multiset.mem_toFinset.mpr hc, ht', by simpa using R.add_mem hw R.one_mem,
    hx, hy', by simpa using hi (show 1 ≤ K by omega), ht₁, hi h₁, V.nonunits_subset (small h₁ hb), h⟩

end
end ZilberPink.Legendre.CM.Node.HeckeTarget
