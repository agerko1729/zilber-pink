import ZilberPink.ABFTest

/-!
# Counting jets when the evaluation is zero off a smaller germ

The analytic factorization is needed only at parameters
where the normalized discrepancy belongs to the group.
-/

namespace ZilberPink.Coordinates.Jets

open Filter Asymptotics Module MvPolynomial
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {k m r : ℕ} {Q : Type} [AddCommGroup Q] [Module ℂ Q] [FiniteDimensional ℂ Q]
    (F : Q →ₗ[ℂ] (Vec k → ℂ)) (L : Q →ₗ[ℂ] (Vec m → ℂ))
    {K : Vec k → Vec m}

theorem weight_bound_of_restriction (hK : DifferentiableAt ℂ K 0) (h₀ : K 0 = 0)
    (ha : ∀ v, AnalyticAt ℂ (L v) 0)
    (he : ∀ v, ∀ᶠ t in 𝓝 0, F v t = 0 ∨ F v t = L v (K t)) (n : ℕ) :
    n * finrank ℂ Q ≤ weight F n + n^(m+1) := by
  have ht : Tendsto K (𝓝 0) (𝓝 0) := h₀ ▸ hK.continuousAt.tendsto
  have hk : (fun t => ‖K t‖) =O[𝓝 0] fun t => ‖t‖ := by
    simpa only [h₀,sub_zero] using hK.isBigO_sub.norm_left.norm_right
  have h (j : ℕ) (hj : j ∈ Finset.range n) : finrank ℂ Q ≤ finrank ℂ (vanishing F (j+1)) + n^m := by
    have hh : vanishing L (j+1) ≤ vanishing F (j+1) := by
      intro v hv
      have h' : F v =O[𝓝 0] (L v ∘ K) := by
        apply IsBigO.of_bound'
        filter_upwards [he v] with t h
        rcases h with h | h
        · rw [h,norm_zero]; exact norm_nonneg _
        exact le_of_eq (congrArg norm h)
      exact h'.trans (((mem_vanishing.mp hv).comp_tendsto ht).trans (hk.pow (j+1)))
    exact (finrank_le_add_box L ha j).trans
      (Nat.add_le_add (Submodule.finrank_mono hh) (Nat.pow_le_pow_left (Finset.mem_range.mp hj) m))
  simpa only [weight,pow_succ',Finset.sum_add_distrib,Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_id]
    using Finset.sum_le_sum h

variable {G : Set (Mat r)} {φ : Vec k → Mat r}

/-- Holomorphic parameters recover the discrepancy wherever
it takes values in the tested group. -/
def RestrictedParameters (G : Set (Mat r)) (φ : Vec k → Mat r) (m : ℕ) : Prop :=
  ∃ (K : Vec k → Vec m) (A : Vec m → Mat r), DifferentiableAt ℂ K 0 ∧ K 0 = 0 ∧ AnalyticAt ℂ A 0 ∧
    ∀ᶠ t in 𝓝 0, (φ t)⁻¹ * φ 0 ∈ G → (φ t)⁻¹ * φ 0 = A (K t)

private theorem exists_polynomial_lift (G : Set (Mat r)) (d : ℕ) :
    ∃ B : groupPolynomials G d →ₗ[ℂ] MvPolynomial (Fin (r*r)) ℂ,
      ∀ p (T : G), eval (EndHodge.pack T.val) (B p) = p.val T := by
  let W := restrictTotalDegree (Fin (r*r)) ℂ d
  let A := (evaluateOn G).comp W.subtype
  let R := A.codRestrict (groupPolynomials G d) (fun p => ⟨p.val,p.property,rfl⟩)
  have hr : Function.Surjective R := by
    intro p
    obtain ⟨q,hq,he⟩ := p.property
    exact ⟨⟨q,hq⟩,Subtype.ext he⟩
  obtain ⟨B,hB⟩ := R.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hr)
  exact ⟨W.subtype.comp B,fun p T => congrArg (fun v : groupPolynomials G d => v.val T)
    (LinearMap.congr_fun hB p)⟩

theorem RestrictedParameters.weight_bound (h : RestrictedParameters G φ m) (d n : ℕ) :
    n * finrank ℂ (groupPolynomials G d) ≤ weight (pullback G d φ) n + n^(m+1) := by
  obtain ⟨K,A,hK,h₀,hA,he⟩ := h
  obtain ⟨B,hB⟩ := exists_polynomial_lift G d
  let L := LinearMap.pi fun w => (aeval (EndHodge.pack (A w))).toLinearMap.comp B
  apply weight_bound_of_restriction _ L hK h₀
  · have hf := ((EndHodge.unpackEquiv r).symm.toContinuousLinearEquiv.analyticAt _).comp hA
    exact fun v => AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp hf) (B v)
  intro v
  filter_upwards [he] with t ht
  by_cases h : (φ t)⁻¹ * φ 0 ∈ G
  · right
    rw [pullback_apply G d φ v t h,← hB]
    change eval (EndHodge.pack ((φ t)⁻¹ * φ 0)) (B v) = eval (EndHodge.pack (A (K t))) (B v)
    rw [ht h]
  left
  simp only [pullback,LinearMap.pi_apply,dif_neg h,LinearMap.zero_apply]

theorem exists_restricted_test (h : ℕ) (C : ℝ) :
    ∃ d n : ℕ, 0 < d ∧ 0 < n ∧ ∀ {r k m : ℕ} {G : Set (Mat r)} (hG : RationalGroup G),
      finrank ℂ (lieSpace hG) = h → ∀ φ : Vec k → Mat r, RestrictedParameters G φ m →
      LinearBound C d n G φ → h ≤ m := by
  rcases h.eq_zero_or_pos with rfl | hh
  · exact ⟨1,1,zero_lt_one,zero_lt_one,fun _ _ _ _ _ => Nat.zero_le _⟩
  obtain ⟨d,n,hd,hn,ht⟩ := exists_rank_test h C
  refine ⟨h*d,n,Nat.mul_pos hh hd,hn,?_⟩
  intro r k m G hG hdim φ hφ hb
  have hq := box_le_finrank_groupPolynomials hG d
  dsimp only at hq
  rw [hdim] at hq
  exact ht _ _ _ hq (hφ.weight_bound _ _) hb

end
end ZilberPink.Coordinates.Jets
