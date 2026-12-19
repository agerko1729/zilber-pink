import ZilberPink.QTLocalArc
import Mathlib.LinearAlgebra.Matrix.Block

/-!
# A multiplicity bound for affine-linear vector fields

A nonzero restriction of order v gives v+1 linearly
independent iterated Lie derivatives, by a triangular
evaluation matrix. For affine-linear fields these
derivatives all have degree at most the initial degree.
-/

namespace ZilberPink.Separation

open MvPolynomial Filter
open scoped Topology

variable {n : ℕ} {A : PolyField n} {γ : ℂ → Fin n → ℂ}

private noncomputable def lieLinear (A : PolyField n) :
    MvPolynomial (Fin n) ℂ →ₗ[ℂ] MvPolynomial (Fin n) ℂ where
  toFun := lieDerivative A
  map_add' p q := by simp [lieDerivative,mul_add,Finset.sum_add_distrib]
  map_smul' c p := by simp [lieDerivative,Finset.smul_sum]

private theorem lieLinear_apply (A : PolyField n) (p : MvPolynomial (Fin n) ℂ) (v : ℕ) :
    (lieLinear A ^ v) p = lieIter A p v := by
  induction v with
  | zero => simp [lieIter]
  | succ v ih => rw [pow_succ',Module.End.mul_apply,ih]; rfl

theorem lieIter_independent (p : MvPolynomial (Fin n) ℂ) (x : Fin n → ℂ) (v : ℕ)
    (hz : ∀ k < v, eval x (lieIter A p k) = 0) (he : eval x (lieIter A p v) ≠ 0) :
    LinearIndependent ℂ (fun i : Fin (v+1) => lieIter A p i.val) := by
  classical
  let L : MvPolynomial (Fin n) ℂ →ₗ[ℂ] Fin (v+1) → ℂ :=
    LinearMap.pi fun i => (aeval x).toLinearMap.comp (lieLinear A ^ (v-i.val))
  let M : Matrix (Fin (v+1)) (Fin (v+1)) ℂ := fun i j => L (lieIter A p j.val) i
  have hm (i j) : M i j = eval x (lieIter A p (v-i.val+j.val)) := by
    change eval x ((lieLinear A ^ (v-i.val)) (lieIter A p j.val)) = _
    rw [← lieLinear_apply,← Module.End.mul_apply,← pow_add,lieLinear_apply]
  have hu : M.BlockTriangular id := fun i j hij => by
    rw [hm]
    apply hz
    change j.val < i.val at hij
    omega
  have hdet : M.det ≠ 0 := by
    rw [Matrix.det_of_upperTriangular hu]
    refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
    rw [hm,Nat.sub_add_cancel (by omega)]
    exact he
  exact LinearIndependent.of_comp L (Matrix.linearIndependent_cols_of_det_ne_zero hdet)

private theorem finrank_degree (n k : ℕ) :
    Module.finrank ℂ (restrictTotalDegree (Fin n) ℂ k) ≤ (k+1)^n := by
  classical
  let W := restrictTotalDegree (Fin n) ℂ k
  let E := (HeightBox.exponents_finite (Fin n) k).toFinset
  let f : W →ₗ[ℂ] E → ℂ := LinearMap.pi fun j => (lcoeff ℂ j.val).comp W.subtype
  have hi : Function.Injective f := by
    intro p q hp
    apply Subtype.ext
    ext j
    by_cases hj : j ∈ E
    · exact congrFun hp ⟨j,hj⟩
    have hz (r : W) : r.val.coeff j = 0 := HeightBox.coeff_zero_outside
      ((mem_restrictTotalDegree _ _ _).mp r.property) (by simpa [E] using hj)
    rw [hz,hz]
  refine (LinearMap.finrank_le_finrank_of_injective hi).trans ?_
  rw [Module.finrank_pi,Fintype.card_coe,show E.card = (HeightBox.exponents (Fin n) k).ncard from
    (Set.ncard_eq_toFinset_card _ _).symm]
  simpa using HeightBox.ncard_exponents_le (Fin n) k

private theorem lieDegree_linear (ha : ∀ i, (A i).totalDegree ≤ 1)
    (p : MvPolynomial (Fin n) ℂ) : (lieDerivative A p).totalDegree ≤ p.totalDegree := by
  apply totalDegree_finsetSum_le
  intro i _
  by_cases hz : pderiv i p = 0
  · simp [hz]
  have hh (e) (he : e ∈ (pderiv i p).support) : e.degree + 1 ≤ p.totalDegree := by
    have hc := mem_support_iff.mp he
    rw [Precision.coeff_pderiv] at hc
    have hd := le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul hc))
    change (e + Finsupp.single i 1).degree ≤ p.totalDegree at hd
    rwa [map_add,Finsupp.degree_single] at hd
  obtain ⟨j,hj,hj'⟩ := Finset.exists_mem_eq_sup (pderiv i p).support
    (support_nonempty.mpr hz) (fun e => e.degree)
  change (pderiv i p).totalDegree = j.degree at hj'
  apply (totalDegree_mul _ _).trans
  have hs := ha i
  have hd := hh j hj
  omega

theorem Follows.order_affine_lt (h : Follows γ A) (hA : ∀ i, (A i).totalDegree ≤ 1)
    (p : MvPolynomial (Fin n) ℂ) (ht : analyticOrderAt (fun z => eval (γ z) p) 0 ≠ ⊤) :
    analyticOrderAt (fun z => eval (γ z) p) 0 < (↑((p.totalDegree+1)^n) : ℕ∞) := by
  classical
  obtain ⟨v,hv⟩ := ENat.ne_top_iff_exists.mp ht
  have ha : AnalyticAt ℂ (fun z => eval (γ z) p) 0 :=
    AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp h.1) p
  have hz := (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ha).mp hv.le
  have hn : iteratedDeriv v (fun z => eval (γ z) p) 0 ≠ 0 := by
    intro hder
    have he : (↑(v+1) : ℕ∞) ≤ analyticOrderAt (fun z => eval (γ z) p) 0 :=
      (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ha).mpr fun j hj => by
        rcases lt_or_eq_of_le (by omega : j ≤ v) with hj | rfl
        · exact hz j hj
        · exact hder
    have : v+1 ≤ v := by exact_mod_cast he.trans hv.ge
    omega
  have hl := lieIter_independent p (γ 0) v
    (fun k hk => (h.iterated p k).self_of_nhds.symm.trans (hz k hk))
    (fun ht => hn ((h.iterated p v).self_of_nhds.trans ht))
  have hd (j : ℕ) : (lieIter A p j).totalDegree ≤ p.totalDegree := by
    induction j with
    | zero => exact le_rfl
    | succ j ih => exact (lieDegree_linear hA _).trans ih
  let W := restrictTotalDegree (Fin n) ℂ p.totalDegree
  let b : Fin (v+1) → W := fun i => ⟨lieIter A p i.val,(mem_restrictTotalDegree _ _ _).mpr (hd _)⟩
  have hb : LinearIndependent ℂ b := LinearIndependent.of_comp W.subtype hl
  have hr := hb.fintype_card_le_finrank.trans (finrank_degree n p.totalDegree)
  rw [Fintype.card_fin] at hr
  rw [← hv]
  exact_mod_cast (Nat.lt_succ_self v).trans_le hr

theorem Follows.multiplicityBound_affine (h : Follows γ A) (hA : ∀ i, (A i).totalDegree ≤ 1) :
    MultiplicityBound γ := by
  refine ⟨1,n,fun p ht => ?_⟩
  simpa only [one_mul] using (h.order_affine_lt hA p ht).le

theorem Follows.closure_separatedOn_affine {d : ℕ} {S T : Set (Fin d → ℂ)} (h : Follows γ A)
    (hA : ∀ i j, IsAlgebraic ℚ ((A i).coeff j)) (hx : ∀ i, IsAlgebraic ℚ (γ 0 i))
    (hd : ∀ i, (A i).totalDegree ≤ 1) (e : Fin d → Fin n) (he : GermDense S (fun z => γ z ∘ e))
    (hs : ∀ᶠ z in 𝓝 0, γ z ∘ e ∈ S) (ht : ∀ᶠ z in 𝓝 0, γ z ∘ e ∈ T) :
    (γ 0 ∘ e) ∈ closure {x ∈ T | SeparatedOn S x} :=
  h.closure_separatedOn hA hx e (h.multiplicityBound_affine hd) he hs ht

end ZilberPink.Separation
