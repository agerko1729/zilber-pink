import ZilberPink.BKUPathAngle
import ZilberPink.LowPolynomial
import ZilberPink.AffinePrincipalModel

/-!
# Zeros of a defining polynomial on a secant line

Control of the affine coordinates and of the reciprocal defining
polynomial at the endpoints bounds the logarithmic distance to
the nearest omitted parameter.
-/

namespace ZilberPink.Coordinates.PunctureChain

open Filter Set Metric
open scoped Topology
noncomputable section

open PrimeChart MvPolynomial

variable {d : ℕ} (p : Pol d) (x y : Vec d)

def secant (t : ℂ) : Vec d := x + t • (y - x)

@[simp] theorem secant_zero : secant x y 0 = x := by simp [secant]
@[simp] theorem secant_one : secant x y 1 = y := by simp [secant]

theorem secant_reverse (t : ℂ) : secant y x (1-t) = secant x y t := by
  ext i
  change y i + (1-t) * (x i - y i) = x i + t * (y i - x i)
  ring

def cut (x y : Vec d) : Pol d →+* Polynomial ℂ :=
  eval₂Hom Polynomial.C (fun i => Polynomial.C (x i) + Polynomial.C (y i - x i) * Polynomial.X)

theorem eval_cut (t : ℂ) : (cut x y p).eval t = eval (secant x y t) p := by
  have h : (Polynomial.evalRingHom t).comp (cut x y) = eval (secant x y t) := by
    ext <;> simp [cut,secant,mul_comm]
  exact DFunLike.congr_fun h p

theorem cut_degree : (cut x y p).natDegree ≤ p.totalDegree := by
  classical
  conv_lhs => rw [p.as_sum,map_sum]
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro m hm
  change (eval₂ Polynomial.C (fun i => Polynomial.C (x i) + Polynomial.C (y i - x i) * Polynomial.X)
    (monomial m _)).natDegree ≤ _
  rw [eval₂_monomial,Finsupp.prod]
  refine (Polynomial.natDegree_C_mul_le _ _).trans
    ((Polynomial.natDegree_prod_le _ _).trans ((Finset.sum_le_sum ?_).trans (le_totalDegree hm)))
  intro i _
  have hi : (Polynomial.C (x i) + Polynomial.C (y i - x i) * Polynomial.X).natDegree ≤ 1 :=
    (Polynomial.natDegree_add_le _ _).trans (max_le (by simp)
      ((Polynomial.natDegree_C_mul_le _ _).trans_eq Polynomial.natDegree_X))
  exact Polynomial.natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (m i) hi)

/-- An affine logarithmic budget. -/
def Budget (R : ℝ) : Prop := ‖x‖ ≤ Real.exp R ∧ Real.exp (-R) ≤ ‖eval x p‖

variable {p x y}

theorem Budget.mono {R T : ℝ} (h : Budget p x R) (ht : R ≤ T) : Budget p x T :=
  ⟨h.1.trans (Real.exp_le_exp.mpr ht),(Real.exp_le_exp.mpr (neg_le_neg ht)).trans h.2⟩

theorem Budget.nonzero {R : ℝ} (h : Budget p x R) : eval x p ≠ 0 :=
  norm_pos_iff.mp ((Real.exp_pos _).trans_le h.2)

theorem exists_budget (h : eval x p ≠ 0) : ∃ R : ℝ, 0 ≤ R ∧ Budget p x R := by
  let R := max ‖x‖ (-Real.log ‖eval x p‖)
  have hr : ‖x‖ ≤ R := le_max_left _ _
  refine ⟨R,(norm_nonneg _).trans hr,hr.trans ?_,?_⟩
  · linarith [Real.add_one_le_exp R]
  · rw [← Real.exp_log (norm_pos_iff.mpr h),Real.exp_le_exp]
    have hk : -Real.log ‖eval x p‖ ≤ R := le_max_right _ _
    linarith

variable (p)

private theorem exists_radius : ∃ R₀ : ℝ, 0 ≤ R₀ ∧ ∀ R ≥ R₀, ∀ x y, Budget p x R → Budget p y R →
    ∀ t : ℂ, eval (secant x y t) p = 0 → Real.exp (-((p.totalDegree:ℝ)+3)*R) ≤ ‖t‖ := by
  classical
  let H := ∑ i ∈ p.support, ‖p.coeff i‖
  have hH : 0 ≤ H := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hcoeff (i) : ‖p.coeff i‖ ≤ H := by
    by_cases h : i ∈ p.support
    · exact Finset.single_le_sum (fun _ _ => norm_nonneg _) h
    simpa only [notMem_support_iff.mp h,norm_zero] using hH
  let A := 2*((p.totalDegree:ℝ)+1)^d*H*4^p.totalDegree
  have hA : 0 ≤ A := by unfold A; positivity
  refine ⟨A,hA,fun R hR x y hx hy t ht => ?_⟩
  have hr := hA.trans hR
  let T := Real.exp R
  have hT : 1 ≤ T := Real.one_le_exp_iff.mpr hr
  have hAT : A ≤ T := hR.trans (by linarith [Real.add_one_le_exp R])
  by_contra! hh
  have ht' : ‖t‖ ≤ 1 := hh.le.trans (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) p.totalDegree]) hr))
  have he : ‖secant x y t - x‖ ≤ ‖t‖ * (2*T) := by
    rw [secant,add_sub_cancel_left,norm_smul]
    exact mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (by linarith [hx.1,hy.1])) (norm_nonneg _)
  have hz : ‖secant x y t‖ ≤ 4*T := by
    have hu := (norm_sub_norm_le (secant x y t) x).trans he
    nlinarith only [hu,hx.1,ht',hT]
  have hb := (Precision.polynomial_eval_bounds p (R := 4*T) (E := ‖t‖*(2*T)) (x := secant x y t) (y := x)
    (by linarith) (by positivity) hH hcoeff (fun i => (norm_le_pi_norm _ i).trans hz)
    (fun i => by linarith [norm_le_pi_norm x i,hx.1]) (fun i => (norm_le_pi_norm (secant x y t - x) i).trans he)).2
  rw [ht,zero_sub,norm_neg,Fintype.card_fin] at hb
  have hc : Real.exp (-R) ≤ ‖t‖ / Real.exp (-((p.totalDegree:ℝ)+2)*R) := calc
    _ ≤ _ := hx.2.trans hb
    _ = ‖t‖*T*T^p.totalDegree*A := by unfold A;rw [mul_pow]; ring
    _ ≤ ‖t‖*T*T^p.totalDegree*T := mul_le_mul_of_nonneg_left hAT (by positivity)
    _ = _ := by
      rw [div_eq_mul_inv,← Real.exp_neg,show -(-((p.totalDegree:ℝ)+2)*R)=R+p.totalDegree*R+R by ring,
        Real.exp_add,Real.exp_add,Real.exp_nat_mul]
      unfold T
      ring
  have h := (le_div_iff₀ (Real.exp_pos _)).mp hc
  rw [← Real.exp_add,show -R + -((p.totalDegree:ℝ)+2)*R = -((p.totalDegree:ℝ)+3)*R by ring] at h
  exact hh.not_ge h

theorem secant_punctures : ∃ R₀ : ℝ, 0 ≤ R₀ ∧ ∀ R ≥ R₀, ∀ x y, Budget p x R → Budget p y R →
    ∃ P : Finset ℂ, P.card ≤ p.totalDegree ∧ (∀ t, t ∈ P ↔ eval (secant x y t) p = 0) ∧
      ∀ t ∈ P, ∀ b : Bool, Real.exp (-(((p.totalDegree:ℝ)+3)*R)) ≤ ‖t-endpoint b‖ := by
  classical
  obtain ⟨R₀,h₀,h⟩ := exists_radius p
  refine ⟨R₀,h₀,fun R hR x y hx hy => ?_⟩
  have hn : cut x y p ≠ 0 := by
    intro he
    have hh := eval_cut p x y 0
    rw [he,Polynomial.eval_zero,secant_zero] at hh
    exact hx.nonzero hh.symm
  have he (t) : t ∈ (cut x y p).roots.toFinset ↔ eval (secant x y t) p = 0 := by
    rw [Multiset.mem_toFinset,Polynomial.mem_roots hn,Polynomial.IsRoot,eval_cut]
  refine ⟨_,(Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans (cut_degree p x y)),
    he,fun t ht b => ?_⟩
  have hz := (he t).mp ht
  rw [← neg_mul]
  cases b
  · simpa [endpoint] using h R hR x y hx hy t hz
  · rw [show endpoint true = 1 from rfl,norm_sub_rev]
    exact h R hR y x hy hx (1-t) (by rwa [secant_reverse])

end
end ZilberPink.Coordinates.PunctureChain
