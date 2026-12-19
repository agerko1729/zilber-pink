import ZilberPink.FrameTaylorScaled

namespace ZilberPink.FrameTaylor

open Set Function Filter
open scoped Topology
noncomputable section


open OrbitDescent.Jet

/-- The first n coefficients at the chosen scale belong to S. -/
structure Prefix (S : Subring ℂ) (D : ℂ) (n : ℕ) (f : ℂ → ℂ) : Prop where
  analytic : AnalyticAt ℂ f 0
  mem : ∀ k < n, scaled D f k ∈ S

namespace Prefix
variable {S : Subring ℂ} {D : ℂ} {n : ℕ} {f g : ℂ → ℂ}

theorem const {a : ℂ} (ha : a ∈ S) : Prefix S D n (fun _ => a) :=
  ⟨analyticAt_const,fun k _ => by rw [scaled_const];split <;> first | exact ha | exact S.zero_mem⟩

theorem linear {c : ℂ} (hc : c*D ∈ S) : Prefix S D n (fun z => c*z) := by
  refine ⟨analyticAt_const.mul analyticAt_id,fun k _ => ?_⟩
  rw [scaled_const_mul]
  unfold scaled coeff
  change c * (D^k * (iteratedDeriv k id 0 / k.factorial)) ∈ S
  rw [iteratedDeriv_id]
  by_cases he : k = 1
  · simpa [he] using hc
  simp [he]

theorem id (hD : D ∈ S) : Prefix S D n (fun z => z) := by
  simpa using linear (n := n) (c := 1) (by simpa using hD)

theorem mono (hf : Prefix S D n f) {m : ℕ} (hm : m ≤ n) : Prefix S D m f :=
  ⟨hf.analytic,fun k hk => hf.mem k (hk.trans_le hm)⟩

theorem add (hf : Prefix S D n f) (hg : Prefix S D n g) : Prefix S D n (fun z => f z+g z) :=
  ⟨hf.analytic.add hg.analytic,fun k hk => by
    rw [scaled_add D hf.analytic hg.analytic];exact S.add_mem (hf.mem k hk) (hg.mem k hk)⟩

theorem mul (hf : Prefix S D n f) (hg : Prefix S D n g) : Prefix S D n (fun z => f z*g z) := by
  refine ⟨hf.analytic.mul hg.analytic,fun k hk => ?_⟩
  rw [scaled_mul D hf.analytic hg.analytic]
  refine S.sum_mem fun i hi => ?_
  rw [Finset.mem_range] at hi
  exact S.mul_mem (hf.mem _ (by omega)) (hg.mem _ (by omega))

/-- One more coefficient is available if both constant terms vanish. -/
theorem mul_zero (hf : Prefix S D n f) (hg : Prefix S D n g) (hz : f 0 = 0) (ht : g 0 = 0) :
    Prefix S D (n+1) (fun z => f z*g z) := by
  refine ⟨hf.analytic.mul hg.analytic,fun k hk => ?_⟩
  rw [scaled_mul D hf.analytic hg.analytic]
  refine S.sum_mem fun i hi => ?_
  rw [Finset.mem_range] at hi
  by_cases he : i = 0
  · simp [he,hz]
  by_cases hh : i = k
  · simp [hh,ht]
  exact S.mul_mem (hf.mem _ (by omega)) (hg.mem _ (by omega))

theorem mul_next (hf : Prefix S D (n+1) f) (hg : Prefix S D n g) (hz : f 0 = 0) :
    Prefix S D (n+1) (fun z => f z*g z) := by
  refine ⟨hf.analytic.mul hg.analytic,fun k hk => ?_⟩
  rw [scaled_mul D hf.analytic hg.analytic]
  refine S.sum_mem fun i hi => ?_
  rw [Finset.mem_range] at hi
  by_cases he : i = 0
  · simp [he,hz]
  exact S.mul_mem (hf.mem _ (by omega)) (hg.mem _ (by omega))

theorem pow (hf : Prefix S D n f) (m : ℕ) : Prefix S D n (fun z => (f z)^m) := by
  induction m with
  | zero => simpa using const (D := D) (n := n) S.one_mem
  | succ m ih => simpa only [pow_succ] using ih.mul hf

theorem sum {I : Type*} (s : Finset I) {u : I → ℂ → ℂ} (hu : ∀ i ∈ s, Prefix S D n (u i)) :
    Prefix S D n (fun z => ∑ i ∈ s, u i z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const (D := D) (n := n) S.zero_mem
  | insert i s hi ih =>
    simpa only [Finset.sum_insert hi] using (hu i (Finset.mem_insert_self _ _)).add
      (ih (fun j hj => hu j (Finset.mem_insert_of_mem hj)))

end Prefix
end
end ZilberPink.FrameTaylor
