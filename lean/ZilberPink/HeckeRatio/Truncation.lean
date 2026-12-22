import ZilberPink.Elliptic.Discriminant
import ZilberPink.CommonPole.IntegralSeries

/-!
# Polynomial parts of powers of the invariant times the discriminant

The polynomial of index `k` is monic of degree `k`. Subtracting
it from `J^(k+1) Δ` leaves an integral expansion vanishing at the
cusp. The polynomials are compatible under truncation.
-/

namespace ZilberPink.Legendre.CM.DiscPart

open Filter Function Delta
open scoped Topology
noncomputable section

def remainder (k : ℕ) (P : Polynomial ℂ) (z : ℂ) :=
  J z^(k+1)*Delta.disc z - P.eval (J z)

def advance (k : ℕ) (P : Polynomial ℂ) := limUnder cusp fun z => J z * remainder k P z

def poly : ℕ → Polynomial ℂ
  | 0 => 1
  | k+1 => Polynomial.X * poly k + Polynomial.C (advance k (poly k))

theorem disc_J :
    Term (Q 1) 0 (fun z => J z * Delta.disc z) 1 := by
  have he (z : ℂ) : Q 1 z = nome z := by simpa using Q_pow Nat.zero_lt_one z
  have hp := Q_limit Nat.zero_lt_one
  have ht : Tendsto (fun z => Q 1 z ^ 2) cusp (𝓝 0) := by simpa using hp.pow 2
  have hn := Q_ne 1
  have hu := unit_series ht (.of_forall fun z => pow_ne_zero 2 (hn z)) (.of_forall hn)
    ((Expansion.parameter hp (.of_forall hn)).pow 2)
  have hj := (generator Nat.zero_lt_one).leading
  have h := hj.limit.mul (unit_limit ht)
  rw [one_mul] at h
  refine Term.of_eq (hj.series.mul hu) h ?_
  filter_upwards [cusp_pos] with z hz
  simp only [cleared,he,disc_eq hz,Nat.mul_one,pow_zero,one_mul]
  ring

theorem lower {f : ℂ → ℂ} (hp : ∀ z : ℂ, 0 < z.im → f (z+1)=f z)
    (hf : Term (Q 1) 2 f 0) : Term (Q 1) 0 f (limUnder cusp f) := by
  have hs := hf.lower (Q_ne _)
  obtain ⟨c,_,hc⟩ := hs.coeff
  have hv : Tendsto (fun z : ℂ => z+1) cusp cusp := tendsto_comap_iff.mpr (by
    simpa [comp_def] using im_cusp)
  have he : (fun z => -cleared (Q 1) 1 f z) =ᶠ[cusp] cleared (Q 1) 1 f ∘ (fun z => z+1) := by
    filter_upwards [cusp_pos] with z hz
    simp only [comp_apply,cleared,Q_one_neg,hp z hz,pow_one,neg_mul]
  have hh := tendsto_nhds_unique (hc.neg.congr' he) (hc.comp hv)
  have hz : c = 0 := by linear_combination -hh / 2
  rw [hz] at hc
  have ht := (show Term (Q 1) 1 f 0 from ⟨hs,hc⟩).lower (Q_ne _)
  obtain ⟨a,_,ha⟩ := ht.coeff
  have hu : Tendsto f cusp (𝓝 a) := ha.congr' (.of_forall fun z => by simp [cleared])
  rw [hu.limUnder_eq]
  exact ⟨ht,ha⟩

private theorem next {k : ℕ} {P : Polynomial ℂ} (h : Term (Q 1) 0 (remainder k P) 0) :
    Term (Q 1) 0 (fun z => J z * remainder k P z) (advance k P) := by
  apply lower
  · intro z hz
    simp only [remainder,disc_add_one hz,modular_J.shift z hz]
  simpa only [Nat.mul_one,Nat.add_zero,mul_zero] using (generator Nat.zero_lt_one).leading.mul h

theorem remainder_term (k : ℕ) : Term (Q 1) 0 (remainder k (poly k)) 0 := by
  induction k with
  | zero =>
    have h := disc_J.sub (Term.const O.one_mem)
    rw [sub_self] at h
    convert h using 1
    ext; simp [remainder,poly]
  | succ k ih =>
    have n := next ih
    have h := n.sub (Term.const n.integral)
    rw [sub_self] at h
    convert h using 1
    ext; simp only [remainder,poly,Polynomial.eval_add,Polynomial.eval_mul,
      Polynomial.eval_X,Polynomial.eval_C,pow_succ]
    ring

theorem advance_mem (k : ℕ) : advance k (poly k) ∈ O := (next (remainder_term k)).integral

variable {N : ℕ} (hN : 0 < N) (A : Rep N)

include hN in
theorem rep_tendsto : Tendsto (frac A.mat) cusp cusp := by
  let d := (A.mat 1 1:ℂ)
  have hd : d ≠ 0 := by
    have hp := A.det_pos hN
    intro he
    have he' : A.mat 1 1 = 0 := Int.cast_eq_zero.mp he
    simp [Matrix.det_fin_two,A.low,he'] at hp
  have hp : (0:ℝ) < A.mat.det := Int.cast_pos.mpr (A.det_pos hN)
  apply tendsto_comap_iff.mpr
  refine (im_cusp.const_mul_atTop (div_pos hp (Complex.normSq_pos.mpr hd))).congr' ?_
  exact .of_forall fun z => by simp [comp_apply,frac_im,row,A.low,d,div_mul_eq_mul_div]

theorem pull {F f : ℂ → ℂ} {c : ℂ} (S : Node.Sheet N F)
    (ht : Tendsto F cusp cusp) (h : Term (Q 1) 0 f c) :
    Term (Q N) 0 (fun z => f (F z)) c := by
  let g := fun z => S.u * Q N z ^ (S.k-1)
  have hg : Expansion cusp (Q N) g :=
    (Expansion.const S.int).mul ((Expansion.parameter (Q_limit S.pos) (.of_forall (Q_ne N))).pow _)
  have he (z : ℂ) : Q 1 (F z) = Q N z * g z ∧ Q 1 (F z) ≠ 0 := by
    refine ⟨?_,Q_ne _ _⟩
    have hn : Q 1 (F z) = nome (F z) := by simpa using Q_pow Nat.zero_lt_one _
    rw [hn,S.nome,show Q N z * g z = S.u * Q N z ^ (S.k-1+1) by unfold g;rw [pow_succ];ring,
      Nat.sub_add_cancel S.kp]
  exact Term.of_eq (h.series.comp ht hg (.of_forall he)) (h.limit.comp ht)
    (.of_forall fun z => by simp [cleared])

include hN in
theorem eval_term {n : ℕ} {f : ℂ → ℂ} {c : ℂ} (hn : 0 < n) (h : Term (Q N) n f c)
    (k : ℕ) : Term (Q N) (n*k) (fun z => (poly k).eval (f z)) (c^k) := by
  induction k with
  | zero => simpa [poly] using (Term.const (q:=Q N) O.one_mem)
  | succ k ih =>
    have ht := (h.mul ih).add ((Term.const (advance_mem k)).raise (Q_limit hN) (Q_ne N)
      (show 0 < n+n*k by omega))
    simpa only [poly,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,
      Polynomial.eval_C,pow_succ',mul_add,mul_one,add_comm (n*k),add_zero] using ht

end
end ZilberPink.Legendre.CM.DiscPart

/-!
# Truncation at a nonintegral invariant
-/

namespace ZilberPink.Legendre.CM.DiscPart

open ModularValuation
noncomputable section

def part (k : ℕ) (x : ℂ) := (poly k).eval x / x^k

variable (V : ValuationSubring ℂ) {x y z w : ℂ}

theorem integral_mem (h : x ∈ O) : x ∈ V := by
  have : IsIntegrallyClosedIn V.toSubring ℂ := inferInstanceAs (IsIntegrallyClosedIn V ℂ)
  exact Subring.isIntegrallyClosedIn_iff.mp inferInstance (show IsIntegral ℤ x from h).tower_top

theorem pole_ne (h : x ∉ V) : x ≠ 0 := fun e => h (e.symm ▸ V.zero_mem)

theorem inv_small (h : x ∉ V) : x⁻¹ ∈ V.nonunits :=
  V.mem_nonunits_iff_or.mpr (Or.inr (by rwa [inv_inv]))

theorem part_succ (k : ℕ) (hx : x ≠ 0) :
    part (k+1) x = part k x + advance k (poly k) / x^(k+1) := by
  simp only [part,poly,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,pow_succ,add_div]
  field_simp

theorem part_close {j k : ℕ} (hj : j ≤ k) (hx : x ∉ V) :
    x^(j+1)*(part k x-part j x) ∈ V := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hj
  induction i with
  | zero => simp
  | succ i ih =>
    have he := V.toSubring.mul_mem (integral_mem V (advance_mem (j+i)))
      (V.toSubring.pow_mem (V.nonunits_subset (inv_small V hx)) i)
    have hn := pole_ne V hx
    rw [←add_assoc,part_succ _ hn,show x^(j+1)*(part (j+i) x + advance (j+i) (poly (j+i))/x^(j+i+1) - part j x) =
      x^(j+1)*(part (j+i) x-part j x) + advance (j+i) (poly (j+i)) * x⁻¹^i by
        rw [show j+i+1=j+1+i by omega,pow_add _ (j+1),inv_pow];field_simp;ring]
    exact V.toSubring.add_mem (ih (by omega)) he

theorem part_unit (k : ℕ) (hx : x ∉ V) : part k x ∈ V ∧ part k x ≠ 0 ∧ (part k x)⁻¹ ∈ V := by
  have he := mul_nonunit V (part_close V (Nat.zero_le k) hx) (inv_small V hx)
  rw [show part 0 x = 1 by simp [part,poly]] at he
  have hi : part k x - 1 ∈ V.nonunits := by
    convert he using 1
    simp [mul_right_comm x,pole_ne V hx]
  have h : part k x ∈ V := by
    simpa using V.toSubring.add_mem (V.nonunits_subset hi) V.one_mem
  have h' : part k x ∉ V.nonunits := by
    intro hn
    have hh := V.nonunits.sub_mem hn hi
    simp [V.mem_nonunits_iff_or,V.one_mem] at hh
  rw [V.mem_nonunits_iff_or,not_or,not_not] at h'
  exact ⟨h,h'⟩

theorem part_scale {j k : ℕ} (hj : j ≤ k) (hx : x ∉ V) (hs : z/x ∈ V) :
    z^(j+1)*(part k x-part j x) ∈ V := by
  have h := V.toSubring.mul_mem (V.toSubring.pow_mem hs (j+1)) (part_close V hj hx)
  rwa [←mul_assoc,←mul_pow,div_mul_cancel₀ _ (pole_ne V hx)] at h

theorem ratio_close {j k : ℕ} (hj : j ≤ k) (hx : x ∉ V) (hy : y ∉ V)
    (hx' : z/x ∈ V) (hy' : z/y ∈ V) :
    z^(j+1)*(part k y/part k x - part j y/part j x) ∈ V := by
  have h₁ := part_unit V j hx
  have h₂ := part_unit V k hx
  have h₃ := part_unit V j hy
  have h := V.toSubring.sub_mem (part_scale V hj hy hy')
    (V.toSubring.mul_mem (V.toSubring.mul_mem h₃.1 h₁.2.2) (part_scale V hj hx hx'))
  have hh := V.toSubring.mul_mem h h₂.2.2
  convert hh using 1
  field_simp [h₁.2.1,h₂.2.1];ring

end
end ZilberPink.Legendre.CM.DiscPart
