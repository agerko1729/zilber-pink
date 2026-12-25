import ZilberPink.BoundaryMatch.Expansion
import ZilberPink.BoundaryMatch.Series
import ZilberPink.CMHeckeValues
import ZilberPink.NodeHeckeRelation

/-!
# Triangular sheets at a finite place

Take a common parameter t with t^(2N) equal to the initial nome
squared. The sheets have parameter ζ_d^b times t^(2a²), ad=N.
-/

namespace ZilberPink.Legendre.CM.Tate
open Node.HeckeTarget Filter Delta
open private parameter parameter_eq from ZilberPink.CommonPole.IntegralSeries
open private triangle_eq from ZilberPink.CMHeckeProduct
noncomputable section

variable {K : Type*} [NormedField K] (φ : Coeff →+* K) {N : ℕ} (hN : 0 < N)

def phase (A : Rep N) : O :=
  ⟨A.phase, root_integral ((Nat.zero_le _).trans_lt (A.triple_prop hN).2) (HeckeLocal.phase_pow hN A)⟩

theorem phase_unit (A : Rep N) : IsUnit (phase hN A) := by
  have hd := (Nat.zero_le _).trans_lt (A.triple_prop hN).2
  have h : (phase hN A)^A.triple.2.2 = 1 := Subtype.ext (HeckeLocal.phase_pow hN A)
  exact IsUnit.of_pow_eq_one h hd.ne'

def sheet (t : K) (A : Rep N) := φ (inc (phase hN A)) * t^(2*(A.triple.1*A.triple.1))

theorem sheet_ne {t : K} (ht : t ≠ 0) (A : Rep N) : sheet φ hN t A ≠ 0 :=
  mul_ne_zero (((phase_unit hN A).map inc).map φ).ne_zero (pow_ne_zero _ ht)

theorem sheet_lt [IsUltrametricDist K] {t : K} (ht : ‖t‖ < 1) (A : Rep N) : ‖sheet φ hN t A‖ < 1 := by
  have ha : 0 < A.triple.1 := Nat.pos_of_ne_zero (left_ne_zero_of_mul ((A.triple_prop hN).1.symm ▸ hN.ne'))
  rw [sheet, norm_mul, norm_pow]
  exact (mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) (integral_bound φ _)).trans_lt
    (pow_lt_one₀ (norm_nonneg _) ht (by positivity))

theorem sheet_complex (A : Rep N) (z : ℂ) :
    parameter (frac A.mat z) = (phase hN A : ℂ) * Q N z^(2*(A.triple.1*A.triple.1)) := by
  obtain ⟨had, hbd⟩ := A.triple_prop hN
  have ha : 0 < A.triple.1 := Nat.pos_of_ne_zero (left_ne_zero_of_mul (had.symm ▸ hN.ne'))
  have hd := (Nat.zero_le _).trans_lt hbd
  rw [parameter, ← pow_one (Q 1 _), Q_pow Nat.zero_lt_one, triangle_eq hN, nome_triangle ha _ hd, had, mul_pow,
    pow_right_comm, ←pow_mul (Q N z), mul_comm _ 2]
  rfl

include hN in
theorem sheet_cusp (A : Rep N) : Tendsto (frac A.mat) cusp cusp := by
  obtain ⟨had, hbd⟩ := A.triple_prop hN
  have ha : 0 < A.triple.1 := Nat.pos_of_ne_zero (left_ne_zero_of_mul (had.symm ▸ hN.ne'))
  have hd := (Nat.zero_le _).trans_lt hbd
  apply tendsto_comap_iff.mpr
  rw [triangle_eq hN]
  simpa [Function.comp_def, triangle] using
    (im_cusp.const_mul_atTop (Nat.cast_pos.mpr ha)).atTop_div_const (Nat.cast_pos.mpr hd)

end
end ZilberPink.Legendre.CM.Tate

/-!
## The value of a substituted Laurent series at a finite place
-/

namespace ZilberPink.Legendre.CM.Tate
open Node.HeckeTarget Filter Delta
open private parameter parameter_eq from ZilberPink.CommonPole.IntegralSeries
open scoped Topology
noncomputable section

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    (φ : Coeff →+* K) {p g F : ℂ → ℂ} {u v b : K}

private def value (f : Germ) (v : K) := Series.sum (fun i => φ (expansion f i)) v

private theorem step (f : Germ) (hv : ‖v‖ < 1) :
    value φ f v = φ (inc (leading f)) + v * value φ (next f) v := by
  exact Series.step (f:=fun i => φ (expansion f i)) (fun i => integral_bound φ _) hv

private theorem pairs_germ (hu : u ≠ 0) (hv : ‖v‖ < 1) (hg : Pairs φ p u g b)
    (hF : Tendsto F cusp cusp) (hp : ∀ z, parameter (F z) = p z * g z) (he : v = u*b)
    (f : Germ) : Pairs φ p u (f.val ∘ F) (value φ f v) := by
  have hb (k : Germ) : ‖value φ k v‖ ≤ 1 := Series.norm_sum_le (fun i => integral_bound φ _) hv
  intro n
  induction n generalizing f with
  | zero => exact hb f
  | succ n ih =>
    refine ⟨hb f, leading f, (tends f).comp hF, ((ih (next f)).mul (hg n)).congr' ?_ ?_⟩
    · apply Filter.Eventually.of_forall
      intro z
      have ht : parameter (F z) ≠ 0 := pow_ne_zero _ (Q_ne 1 _)
      obtain ⟨hz, hg'⟩ := mul_ne_zero_iff.mp ((hp z) ▸ ht)
      dsimp only [next, Function.comp_apply, tail]
      rw [hp z]
      field_simp
    rw [step φ f hv, add_sub_cancel_left, he]
    field_simp

variable {N : ℕ} (hN : 0 < N) {t : K} (ht : t ≠ 0) (hT : ‖t‖ < 1)

include hN ht hT in
private theorem transfer (c : O) (hc : IsUnit c) {k : ℕ} (hk : 0 < k)
    (hF : Tendsto F cusp cusp) (hp : ∀ z, parameter (F z) = (c:ℂ)*Q N z^k) :
    Transfers φ (Q N) t (fun z => J (F z) + 768) (j φ (φ (inc c) * t^k)) := by
  let v := φ (inc c)*t^k
  have hv : ‖v‖ < 1 := by
    unfold v
    rw [norm_mul, norm_pow]
    exact (mul_le_of_le_one_left (pow_nonneg (norm_nonneg _) _) (integral_bound φ _)).trans_lt
      (pow_lt_one₀ (norm_nonneg _) hT hk.ne')
  let H := Pairs.param (φ:=φ) (Q_limit hN) (Q_ne N) ht hT
  have he (z : ℂ) : parameter (F z) = Q N z * ((c:ℂ) * Q N z^(k-1)) := by
    rw [hp, mul_left_comm, ←pow_succ', Nat.sub_add_cancel hk]
  have hv' : v = t * (φ (inc c) * t^(k-1)) := by
    rw [mul_left_comm, ←pow_succ', Nat.sub_add_cancel hk]
  have h := pairs_germ φ ht hv ((Pairs.const c).mul (H.pow (k-1))) hF he hv' initial
  obtain ⟨e, hc'⟩ := hc.exists_left_inv
  refine ⟨k, ((Pairs.const e).mul h).congr' (.of_forall fun z => ?_) ?_⟩
  · change (e:ℂ) * (parameter (F z) * (J (F z) + 768)) = _
    rw [hp, ←mul_assoc, ←mul_assoc, ←Subalgebra.coe_mul, hc', Subalgebra.coe_one, one_mul]
    rfl
  have hc'' : φ (inc e)*φ (inc c) = 1 := by rw [←map_mul, ←map_mul, hc', map_one, map_one]
  have hn : v ≠ 0 := mul_ne_zero ((hc.map inc).map φ).ne_zero (pow_ne_zero _ ht)
  change φ (inc e) * value φ initial v = t^k * (value φ initial v / v)
  rw [←mul_div_assoc, eq_div_iff hn]
  unfold v
  rw [mul_mul_mul_comm, hc'', one_mul, mul_comm]

include hN ht hT in
theorem transfers_j : Transfers φ (Q N) t (fun z => J z + 768) (j φ (t^(2*N))) := by
  simpa using transfer φ hN ht hT 1 isUnit_one (k:=2*N) (by positivity)
    (F:=id) tendsto_id (fun z => by simpa using parameter_eq hN z)

include hN ht hT in
theorem transfers_sheet (A : Rep N) : Transfers φ (Q N) t (fun z => J (frac A.mat z) + 768)
    (j φ (sheet φ hN t A)) := by
  have ha : 0 < A.triple.1 := Nat.pos_of_ne_zero (left_ne_zero_of_mul ((A.triple_prop hN).1.symm ▸ hN.ne'))
  exact transfer φ hN ht hT (phase hN A) (phase_unit hN A) (by positivity)
    (sheet_cusp hN A) (sheet_complex hN A)

end
end ZilberPink.Legendre.CM.Tate

/-!
## The Hecke product on a nonarchimedean disk

Use the polynomial in the initial J-value obtained by subtraction
of principal parts. Scaling the product clears the target's
denominator before transfer, even at a place where it has a pole.
-/

namespace ZilberPink.Legendre.CM.Tate
open Node.HeckeTarget Filter Delta Polynomial
noncomputable section

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
    (φ : Coeff →+* K) {N : ℕ} (hN : 0 < N) {t : K} (ht : t ≠ 0) (hT : ‖t‖ < 1)
    {x y : Coeff} (he : j φ (t^(2*N)) = φ x)

include hN ht hT he in
private theorem vanishing {f : ℂ → ℂ} {b : K} (hf : Modular f) (hb : Transfers φ (Q N) t f b)
    {z : ℂ} (hz : 0 < z.im) (hx : J z + 768 = x) : f z = 0 ↔ b = 0 := by
  obtain ⟨k, hk⟩ := hb
  obtain ⟨P, _, hP⟩ := (generator hN).polynomial hf (fun n => (hk n).forget)
  have hu := Pairs.param (φ:=φ) (Q_limit hN) (Q_ne N) ht hT
  have hv : Transfers φ (Q N) t J (φ (x-768)) := by
    have he' : ((768:O):ℂ) = 768 := rfl
    simpa [he, he', map_ofNat] using (transfers_j φ hN ht hT).sub (Transfers.const 768) hu
  have hp := hv.polynomial hu P
  have hh : eval₂ (φ.comp inc) (φ (x-768)) P = b := by
    apply sub_eq_zero.mp
    exact (hp.sub ⟨k, hk⟩ hu).zero ht hT (cusp_pos.mono fun w hw => sub_eq_zero.mpr (hP w hw))
  let e := algebraMap Coeff ℂ
  have hj : J z = e (x-768) := by
    rw [map_sub, map_ofNat]
    exact eq_sub_iff_add_eq.mpr hx
  have hi : e.comp inc = algebraMap O ℂ := RingHom.ext fun _ => rfl
  rw [←hP z hz, aeval_def, hj, ←hi, ←hh, ←hom_eval₂, ←hom_eval₂, map_eq_zero, map_eq_zero]

include hN ht hT he in
/-- All integral matrices of determinant N are allowed in this identity. -/
theorem product_iff : Correspondence N x y ↔ ∃ A : Rep N, j φ (sheet φ hN t A) = φ y := by
  classical
  obtain ⟨D, hD, hd⟩ := denominator y
  let c : O := ⟨D*y, hd⟩
  have hc : inc c = D*y := by ext; simp [c]
  have hdc : (D:ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
  have hdk : (D:K) ≠ 0 := by
    simpa using (map_ne_zero φ).mpr (Nat.cast_ne_zero.mpr hD.ne' : (D:Coeff) ≠ 0)
  let F := fun z => ∏ A : Rep N, ((c:ℂ) - D*(J (frac A.mat z) + 768))
  let b := ∏ A : Rep N, (φ (inc c) - D*j φ (sheet φ hN t A))
  have hm : F = fun z => (D:ℂ)^Fintype.card (Rep N) * heckeProduct N (y-768) z := by
    funext z
    unfold F heckeProduct
    have e (A : Rep N) : (c:ℂ) - D*(J (frac A.mat z) + 768) = D*((y:ℂ)-768-J (frac A.mat z)) := by
      change (D:ℂ)*y - _ = _
      ring
    simp_rw [e]
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  have hF : Modular F := by
    rw [hm]
    have H := modular_heckeProduct hN ((y:ℂ)-768)
    exact ⟨fun z hz => analyticAt_const.mul (H.analytic z hz),
      fun z hz => by rw [H.inv z hz], fun z hz => by rw [H.shift z hz]⟩
  have hB : Transfers φ (Q N) t F b := by
    have hu := Pairs.param (φ:=φ) (Q_limit hN) (Q_ne N) ht hT
    unfold F b
    apply Transfers.prod
    intro A
    simpa using (Transfers.const c).sub ((Transfers.const (D:O)).mul (transfers_sheet φ hN ht hT A)) hu
  have hv {z : ℂ} (hz : 0 < z.im) (hx : J z+768 = x) :
      heckeProduct N (y-768) z = 0 ↔ b = 0 := by
    simpa [hm, hdc] using vanishing φ hN ht hT he hF hB hz hx
  have hb : b = 0 ↔ ∃ A : Rep N, j φ (sheet φ hN t A) = φ y := by
    simp only [b, hc, map_mul, map_natCast, Finset.prod_eq_zero_iff, Finset.mem_univ, true_and,
      ←mul_sub, mul_eq_zero, hdk, false_or, sub_eq_zero, eq_comm (a:=φ y)]
  rw [←hb]
  constructor
  · rintro ⟨z, hz, hx, A, hA, hy⟩
    apply (hv hz hx).mp
    rw [←hy, add_sub_cancel_right]
    exact Node.product_vanishes hN hz A hA
  intro hs
  obtain ⟨r, hr, hr', heq⟩ := exists_jInvariant (x:ℂ)
  let z := (Patch.pick r).value r
  have hz := (Patch.pick r).positive_value (Patch.covers hr hr')
  have hx : J z+768 = x := (J_patch _ (Patch.covers hr hr')).trans heq
  have hh := (hv hz hx).mpr hs
  rw [heckeProduct, Finset.prod_eq_zero_iff] at hh
  obtain ⟨A, _, ha⟩ := hh
  exact ⟨z, hz, hx, A.mat, A.det, by linear_combination -ha⟩

end
end ZilberPink.Legendre.CM.Tate

/-!
## Hecke correspondences on the punctured ultrametric disk

The triangular representatives with diagonal entries a and d give
all the d-th roots of the a-th power of the source parameter.
Injectivity of the modular series recovers the target parameter.
-/

namespace ZilberPink.Legendre.CM.Tate
open Node.HeckeTarget
open private primitive_square from ZilberPink.CMHeckePermutation
noncomputable section
variable {K : Type*} [NormedField K] (φ : Coeff →+* K) {N : ℕ} (hN : 0 < N)

private theorem exists_phase {a d : ℕ} (had : a*d = N) {w : K} (hw : w^d = 1) :
    ∃ A : Rep N, A.triple.1 = a ∧ φ (inc (phase hN A)) = w := by
  have hd := Nat.pos_of_mul_pos_left (had.symm ▸ hN)
  letI : NeZero d := ⟨hd.ne'⟩
  let ζ := inc ⟨Q d 1 ^ 2, root_integral hd (primitive_square hd).pow_eq_one⟩
  have hz : IsPrimitiveRoot ((algebraMap Coeff ℂ) ζ) d := primitive_square hd
  have hφ := (hz.of_map_of_injective (algebraMap Coeff ℂ).injective).map_of_injective φ.injective
  obtain ⟨b, hb, he⟩ := hφ.eq_pow_of_pow_eq_one hw
  obtain ⟨A, _, hA⟩ := Finset.mem_image.mp ((mem_triangularIndices hN (a, b, d)).mpr ⟨had, hb⟩)
  have h : inc (phase hN A) = ζ^b := by
    apply Subtype.ext
    change A.phase = (Q d 1 ^ 2)^b
    rw [Rep.phase, hA]
  exact ⟨A, congrArg Prod.fst hA, by rw [h, map_pow, he]⟩

private theorem sheet_iff {t v : K} (ht : t ≠ 0) :
    (∃ A : Rep N, sheet φ hN t A = v) ↔ ∃ a d : ℕ, a*d = N ∧ (t^(2*N))^a = v^d := by
  have he {a d : ℕ} (had : a*d = N) : (t^(2*N))^a = (t^(2*(a*a)))^d := by
    rw [←pow_mul, ←pow_mul, ←had, show 2*(a*d)*a = 2*(a*a)*d by ring]
  constructor
  · rintro ⟨A, rfl⟩
    have had := (A.triple_prop hN).1
    have hp : (inc (phase hN A))^A.triple.2.2 = 1 := Subtype.ext (HeckeLocal.phase_pow hN A)
    refine ⟨_, _, had, ?_⟩
    rw [he had, sheet, mul_pow, ←map_pow, hp, map_one, one_mul]
  rintro ⟨a, d, had, h⟩
  have hw : (v / t^(2*(a*a)))^d = 1 := by
    rw [div_pow, ←h, he had, div_self (pow_ne_zero _ (pow_ne_zero _ ht))]
  obtain ⟨A, ha, hA⟩ := exists_phase φ hN had hw
  exact ⟨A, by rw [sheet, ha, hA, div_mul_cancel₀ _ (pow_ne_zero _ ht)]⟩

variable [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]

include hN in
theorem correspondence {x y : Coeff} {u v : K} (hu : u ≠ 0) (hU : ‖u‖ < 1) (hv : v ≠ 0) (hV : ‖v‖ < 1)
    (hx : j φ u = φ x) (hy : j φ v = φ y) :
    Correspondence N (x : ℂ) y ↔ ∃ a d : ℕ, a*d = N ∧ u^a = v^d := by
  have hpos : 0 < 2*N := by omega
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq u hpos
  have ht' : t ≠ 0 := fun hz => hu (by rw [←ht, hz, zero_pow hpos.ne'])
  have hT : ‖t‖ < 1 := by
    by_contra! hh
    rw [←ht, norm_pow] at hU
    exact hU.not_ge (one_le_pow₀ hh)
  rw [product_iff φ hN ht' hT (ht.symm ▸ hx), ←ht, ←sheet_iff φ hN ht']
  constructor
  · rintro ⟨A, hA⟩
    refine ⟨A, ?_⟩
    exact Series.j_inj (coeff_bound φ) (by rw [coeff_zero, map_one])
      (sheet_ne φ hN ht' A) (sheet_lt φ hN hT A) hv hV (hA.trans hy.symm)
  rintro ⟨A, hA⟩
  exact ⟨A, hA.symm ▸ hy⟩

end
end ZilberPink.Legendre.CM.Tate
