import ZilberPink.ComparableEndsFinite
import ZilberPink.EASaturation

/-! # A positive integral ray annihilating a bounded Hodge class -/

namespace ZilberPink.Coordinates.JointCusp

open Filter Set Matrix WeightDescent NormedSpace
open scoped Topology

variable {k d r : ℕ} {w p : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {H F : Vec k × Vec d → Mat r} {N : Fin k → Mat r} {v : Vec r}

private theorem integer_approximation (x : ℝ) :
    ∃ f : ℝ → ℤ, Tendsto (fun t => (f t:ℝ) / t) atTop (𝓝 x) := by
  by_cases h : 0 ≤ x
  · exact ⟨fun t => ⌊x*t⌋₊,by simpa only [Int.cast_natCast] using tendsto_nat_floor_mul_div_atTop h⟩
  refine ⟨fun t => -(⌊-x*t⌋₊:ℤ),?_⟩
  simpa only [Int.cast_neg,Int.cast_natCast,neg_div,neg_neg] using (tendsto_nat_floor_mul_div_atTop (neg_nonneg.mpr (le_of_not_ge h))).neg

theorem exists_positive_index {U : Submodule ℂ (Vec k)}
    (hU : ∀ (σ : ℂ ≃+* ℂ) v, v ∈ U → σ ∘ v ∈ U) {z : Vec k} (hz : z ∈ U) (hp : ∀ i, 0 < (z i).im) :
    ∃ m : Fin k → ℕ, (∀ i, 0 < m i) ∧ index m ∈ U := by
  obtain ⟨s,A,L,_,he⟩ := exists_integral_embedding U hU
  obtain ⟨u,hu⟩ := he.symm ▸ hz
  choose f hf using fun j => integer_approximation (u j).im
  let g := fun t => A.mulVec (fun j => f j t)
  have h' (i : Fin k) : Tendsto (fun t => (g t i:ℝ) / t) atTop (𝓝 (z i).im) := by
    have h₁ : (z i).im = ∑ j, (A i j:ℝ) * (u j).im := by
      rw [← hu]
      change Complex.imCLM (∑ j, (A i j:ℂ) * u j) = _
      rw [map_sum]
      simp [Complex.mul_im]
    rw [h₁]
    simp only [g,mulVec,dotProduct,Int.cast_sum,Int.cast_mul,Finset.sum_div,mul_div_assoc]
    exact tendsto_finsetSum _ fun j _ => (hf j).const_mul _
  obtain ⟨t,ht,hh⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (eventually_all.mpr fun i => (h' i).eventually (lt_mem_nhds (hp i)))).exists
  have hg (i : Fin k) : 0 < g t i := by
    have h := (lt_div_iff₀ ht).mp (hh i)
    rw [zero_mul] at h
    exact_mod_cast h
  let m := fun i => (g t i).toNat
  refine ⟨m,fun i => by have := hg i; unfold m; omega,?_⟩
  rw [← he]
  refine ⟨fun j => f j t,funext fun i => ?_⟩
  have h : (m i:ℤ) = g t i := Int.toNat_of_nonneg (hg i).le
  change (∑ j, (A i j:ℂ)*(f j t:ℂ)) = (m i:ℂ)
  simpa only [g,mulVec,dotProduct,Int.cast_sum,Int.cast_mul,Int.cast_natCast] using congrArg (fun i : ℤ => (i:ℂ)) h.symm

theorem Logs.rational_kernel (hn : Logs N) (hv : Integral v) (σ : ℂ ≃+* ℂ) (z : Vec k)
    (hz : z ∈ (direction N v).ker) : σ ∘ z ∈ (direction N v).ker := by
  have hi (i) : σ (v i) = v i := by obtain ⟨n,he⟩ := hv i; rw [← he,map_intCast]
  have hN (i j l) : σ (N i j l) = N i j l := congrFun (congrFun (hn.rational i σ) j) l
  change (generator N z).mulVec v = 0 at hz
  change (generator N (σ ∘ z)).mulVec v = 0
  rw [generator,sum_mulVec] at hz ⊢
  funext i
  have he := congrArg σ (congrFun hz i)
  simpa only [Finset.sum_apply,smul_mulVec,Pi.smul_apply,smul_eq_mul,Pi.zero_apply,
    mulVec,dotProduct,map_sum,map_mul,hi,hN,map_zero,Function.comp_apply] using he

theorem Pencils.finite_positive (h : Pencils w a Q H (fun i => exp (N i))) (hn : Logs N) (hF : Unwinds a H N F)
    (hw : w = 2*p) {A : ℝ} (hA : 0 ≤ A) (R K : ℝ) :
    ∃ (B ε C : ℝ) (S : Finset (Vec r)), 0 < ε ∧ ∀ (t : ℝ), B ≤ t → ∀ (z : Vec k) (y : Vec d),
      (z,y) ∈ sector k d A t → ‖y‖ < ε → ‖z+star z‖ ≤ R → ∀ v, Integral v →
        v ∈ step a (H (z,y)) p → (pairing Q v v).re ≤ K →
        v ∈ S ∧ (∃ c : Vec k, ‖c‖ ≤ C ∧ (generator N (z-c)).mulVec v = 0) ∧
          ∃ m : Fin k → ℕ, (∀ i, 0 < m i) ∧ (generator N (index m)).mulVec v = 0 := by
  obtain ⟨B,ε,C,S,hε,hss⟩ := h.finite_comparable hn hF hw hA R K
  refine ⟨max B (C+1),ε,C,S,hε,?_⟩
  intro t ht z y hz hy hr v hv hp hK
  obtain ⟨hb,hc⟩ := max_le_iff.mp ht
  obtain ⟨hs,c,hc',he⟩ := hss t hb z y hz hy hr v hv hp hK
  refine ⟨hs,⟨c,hc',he⟩,?_⟩
  have hu (i : Fin k) : 0 < ((z-c) i).im := by
    rw [Pi.sub_apply,Complex.sub_im,sub_pos]
    exact (Complex.im_le_norm _).trans_lt ((norm_le_pi_norm _ _).trans_lt (hc'.trans_lt ((lt_add_one _).trans_le (hc.trans (hz.2 i).1))))
  exact exists_positive_index (hn.rational_kernel hv) he hu

end ZilberPink.Coordinates.JointCusp
