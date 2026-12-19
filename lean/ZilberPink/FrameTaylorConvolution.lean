import ZilberPink.FrameTaylorTruncation
import ZilberPink.FrameTaylorScaled

namespace ZilberPink.FrameTaylor

open Set Function Filter
open scoped Topology
noncomputable section


open OrbitDescent.Jet

variable {I : Type} {d : ℕ} {f g : ℂ → ℂ}

theorem coeff_sum {J : Type*} (s : Finset J) (u : J → ℂ → ℂ)
    (hu : ∀ i ∈ s, AnalyticAt ℂ (u i) 0) (n : ℕ) :
    coeff (fun z => ∑ i ∈ s, u i z) n = ∑ i ∈ s, coeff (u i) n := by
  unfold coeff
  rw [iteratedDeriv_fun_sum (fun i hi => (hu i hi).contDiffAt),Finset.sum_div]

theorem coeff_mul_fin (hf : AnalyticAt ℂ f 0) (hg : AnalyticAt ℂ g 0) (k : Fin d) :
    coeff (fun t => f t * g t) k =
      ∑ j : Fin d, if j ≤ k then coeff f (k.val-j.val) * coeff g j else 0 := by
  have h := scaled_mul 1 hg hf k.val
  simp only [scaled,one_pow,one_mul] at h
  rw [show (fun t => f t*g t) = fun t => g t*f t from funext (fun _ => mul_comm _ _),h]
  let v := fun i : ℕ => if i ≤ k.val then coeff f (k.val-i) * coeff g i else 0
  change _ = ∑ j : Fin d, v j.val
  rw [Fin.sum_univ_eq_sum_range v d]
  rw [← Finset.sum_subset (f := v) (Finset.range_mono (show k.val+1 ≤ d from k.isLt)) (fun i _ hi => by
    rw [Finset.mem_range] at hi
    exact if_neg (by omega))]
  refine Finset.sum_congr rfl fun j hj => ?_
  unfold v
  rw [if_pos (by rw [Finset.mem_range] at hj;omega),mul_comm]

def read (d : ℕ) (u : ℂ → I → ℂ) (p : Modes I d) := coeff (fun t => u t p.2) p.1

def polynomial (v : Modes I d → ℂ) (t : ℂ) (i : I) := ∑ k : Fin d, t^k.val * v (k,i)

/-- Taylor multiplication as a convolution on the truncated jet. -/
theorem series_read [Fintype I] (A : ℂ → Matrix I I ℂ) (u : ℂ → I → ℂ)
    (ha : ∀ i j, AnalyticAt ℂ (fun t => A t i j) 0) (hu : ∀ i, AnalyticAt ℂ (fun t => u t i) 0)
    (d : ℕ) :
    (series (fun k i j => coeff (fun t => A t i j) k) d).mulVec (read d u) =
      read d (fun t => (A t).mulVec (u t)) := by
  funext p
  unfold Matrix.mulVec dotProduct read
  change (∑ j : Fin d × I, _) = coeff (fun t => ∑ i, A t p.2 i * u t i) p.1
  rw [Fintype.sum_prod_type,Finset.sum_comm,coeff_sum Finset.univ (fun i t => A t p.2 i * u t i)
    (fun i _ => (ha p.2 i).mul (hu i))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [coeff_mul_fin (ha _ i) (hu i) p.1]
  simp only [series,ite_mul,zero_mul]

end
end ZilberPink.FrameTaylor
