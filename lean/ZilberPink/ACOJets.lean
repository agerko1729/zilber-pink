import ZilberPink.ABEJets
import ZilberPink.ABFBox

/-!
# A polynomial with high contact on finitely many graphs

There are more polynomial coefficients in the ambient space than
jet conditions on the graphs when the degree is large. The required
order can exceed the polynomial degree by any fixed amount.
-/

namespace ZilberPink.Coordinates.Radial

open Filter Module MvPolynomial
open scoped Topology

noncomputable section

variable {d : ℕ}

def value (p : MvPolynomial (Fin (d+1)) ℂ) (u : Vec d × ℂ) : ℂ :=
  eval (Fin.cons u.2 u.1) p

theorem analytic_value (p : MvPolynomial (Fin (d+1)) ℂ) (u : Vec d × ℂ) :
    AnalyticAt ℂ (value p) u := by
  apply AnalyticAt.aeval_mvPolynomial _ p
  intro i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact analyticAt_snd
  · exact analyticAt_pi_iff.mp analyticAt_fst j

private theorem many_jets {I Q : Type} [AddCommGroup Q] [Module ℂ Q] [FiniteDimensional ℂ Q]
    (F : Finset I) (L : I → Q →ₗ[ℂ] (Vec d → ℂ))
    (ha : ∀ i ∈ F, ∀ v, AnalyticAt ℂ (L i v) 0) (k : ℕ) :
    finrank ℂ Q ≤ finrank ℂ ↥(F.inf (fun i => Jets.vanishing (L i) (k+1))) + F.card * (k+1)^d := by
  classical
  induction F using Finset.induction_on with
  | empty => rw [Finset.inf_empty,finrank_top,Finset.card_empty,zero_mul,add_zero]
  | insert i F hi ih =>
    have h₁ := Jets.finrank_le_add_box (L i) (ha i (Finset.mem_insert_self ..)) k
    have h₂ := ih (fun j hj => ha j (Finset.mem_insert_of_mem hj))
    let U := Jets.vanishing (L i) (k+1)
    let V := F.inf (fun i => Jets.vanishing (L i) (k+1))
    have h₃ := Submodule.finrank_sup_add_finrank_inf_eq U V
    have h₄ := Submodule.finrank_le (U ⊔ V)
    rw [Finset.inf_insert,Finset.card_insert_of_notMem hi,add_mul,one_mul]
    change finrank ℂ Q ≤ finrank ℂ ↥(U ⊓ V) + (F.card * (k+1)^d + (k+1)^d)
    change finrank ℂ Q ≤ finrank ℂ U + (k+1)^d at h₁
    change finrank ℂ Q ≤ finrank ℂ V + F.card * (k+1)^d at h₂
    omega

private theorem box_gap (d b s : ℕ) :
    ∃ n, s * ((d+1)*n+b+2)^d < n^(d+1) := by
  let A := d+1+b+2
  let n := s*A^d + 1
  have hn : 1 ≤ n := Nat.le_add_left 1 _
  have he : (d+1)*n+b+2 ≤ A*n := by
    have hh := Nat.mul_le_mul_left (b+2) hn
    dsimp only [A]
    nlinarith only [hh]
  refine ⟨n,?_⟩
  calc
    _ ≤ s * (A*n)^d := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he d)
    _ = (s*A^d)*n^d := by rw [mul_pow,mul_assoc]
    _ < n*n^d := mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (pow_pos hn _)
    _ = _ := (pow_succ' _ _).symm

theorem exists_contact (a : Vec d) (F : Finset (Vec d → ℂ)) (hF : ∀ f ∈ F, AnalyticAt ℂ f a)
    (b : ℕ) (D : Vec d × ℂ → ℂ) (hD : ∀ u, AnalyticAt ℂ D u) :
    ∃ (p : MvPolynomial (Fin (d+1)) ℂ) (k : ℕ), p ≠ 0 ∧ p.totalDegree + b < k ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ y in 𝓝 a, ∀ f ∈ F,
        ‖value p (y,f y) * D (y,f y)‖ ≤ ε * ‖y-a‖^k := by
  classical
  obtain ⟨n,hn⟩ := box_gap d b F.card
  let k := (d+1)*n+b+1
  let W := restrictTotalDegree (Fin (d+1)) ℂ ((d+1)*n)
  let L := fun (f : Vec d → ℂ) => LinearMap.pi fun t : Vec d =>
    D (a+t,f (a+t)) • ((aeval (Fin.cons (f (a+t)) (a+t))).toLinearMap.comp W.subtype)
  have ha (f) (hf : f ∈ F) (v : W) : AnalyticAt ℂ (L f v) 0 := by
    have hg : AnalyticAt ℂ (fun t => (a+t,f (a+t))) 0 :=
      (analyticAt_const.add analyticAt_id).prod
        ((hF f hf).comp_of_eq (analyticAt_const.add analyticAt_id) (add_zero a))
    change AnalyticAt ℂ (fun t => D (a+t,f (a+t)) * value v.val (a+t,f (a+t))) 0
    exact ((hD _).comp hg).fun_mul ((analytic_value v.val _).comp hg)
  let U := F.inf (fun f => Jets.vanishing (L f) (k+1))
  have hdim : finrank ℂ W ≤ finrank ℂ U + F.card * (k+1)^d := many_jets F L ha k
  have hlow : n^(d+1) ≤ finrank ℂ W := Jets.box_le_finrank_totalDegree _ _
  have hne : U ≠ ⊥ := by
    intro he
    rw [he,finrank_bot,zero_add] at hdim
    exact hn.not_ge (hlow.trans hdim)
  obtain ⟨v,hv,hnv⟩ := U.ne_bot_iff.mp hne
  have hdeg := (mem_restrictTotalDegree _ _ _).mp v.property
  refine ⟨v.val,k,fun h => hnv (Subtype.ext h),by dsimp [k]; omega,fun ε hε => ?_⟩
  apply (eventually_all_finset F).mpr
  intro f hf
  have hle : U ≤ Jets.vanishing (L f) (k+1) := Finset.inf_le hf
  have hjet := hle hv
  obtain ⟨C,hC,hb⟩ := (Jets.mem_vanishing.mp hjet).exists_pos
  have ht : Tendsto (fun y => y-a) (𝓝 a) (𝓝 0) := by
    simpa using (show Continuous (fun y : Vec d => y-a) by fun_prop).tendsto a
  have hc : ∀ᶠ y in 𝓝 a, C * ‖y-a‖ < ε :=
    (continuousAt_const.mul (continuousAt_id.sub continuousAt_const).norm).eventually_lt
      continuousAt_const (by simpa using hε)
  filter_upwards [ht.eventually hb.bound,hc] with y hy hc
  change ‖D (a+(y-a),f (a+(y-a))) * value v.val (a+(y-a),f (a+(y-a)))‖ ≤ C * ‖‖y-a‖^(k+1)‖ at hy
  rw [add_sub_cancel,norm_pow,norm_norm,pow_succ',← mul_assoc,mul_comm (D _)] at hy
  exact hy.trans (mul_le_mul_of_nonneg_right hc.le (by positivity))

end
end ZilberPink.Coordinates.Radial
