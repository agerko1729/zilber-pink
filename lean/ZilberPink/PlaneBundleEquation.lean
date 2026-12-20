import ZilberPink.PlaneBundleSystem

/-!
# The finite system acts on local functions by the scalar derivative
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

open scoped Matrix.Norms.Elementwise

namespace PlaneBundle

open RiemannCover CauchySystem Metric
open scoped ContDiff
variable {r : ℕ} {A : Atlas r}

namespace Cutoffs

variable (P : Cutoffs A)

variable {a : A.ι} {z : ℂ} (k : Fin r) (i : P.Index)

theorem family_deriv (ha : z ∈ A.U a) :
    CauchySystem.smooth (P.family a k i) z ∧
      D (P.family a k i) z = D (P.g i.1) z * A.tr a (P.idx i.1) z k i.2 := by
  by_cases hi : z ∈ A.U (P.idx i.1)
  · have he := A.entry _ _ ha hi k i.2
    have hg : CauchySystem.smooth (P.g i.1) z := P.smooth i.1 z
    exact ⟨hg.mul (smooth_analytic he),(D_mul hg (smooth_analytic he)).trans (by rw [D_zero he,mul_zero,add_zero])⟩
  have he := notMem_tsupport_iff_eventuallyEq.mp (fun ht => hi (P.supported i.1 ht))
  have hv : P.family a k i =ᶠ[𝓝 z] fun _ => 0 := he.mono fun _ ht => mul_eq_zero_of_left ht _
  have hd : D (P.g i.1) z = 0 := W_local plus he
  exact ⟨contDiffAt_const.congr_of_eventuallyEq hv,by rw [hd,zero_mul];exact W_local plus hv⟩

theorem contract (j : P.ι) :
    (∑ l, P.coefficient i (j,l) z * P.family a k (j,l) z) =
      (P.dual j z * P.g j z) * (D (P.g i.1) z * A.tr a (P.idx i.1) z k i.2) := by
  by_cases hj : z ∈ A.U (P.idx j)
  swap
  · have hg := (P.dual_zero hj).self_of_nhds
    simp [coefficient,hg]

  rw [← A.product a (P.idx j) _ hj,Matrix.mul_apply,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  unfold coefficient family
  ring

theorem solves (ha : z ∈ A.U a) : Solves P.system (P.family a k) z := by
  intro i
  obtain ⟨hs,he⟩ := P.family_deriv k i ha
  refine ⟨hs,he.trans ?_⟩
  change _ = ∑ j : P.ι × Fin r, P.coefficient i j z * P.family a k j z
  rw [Fintype.sum_prod_type]
  simp only [P.contract,← Finset.sum_mul,P.partition,one_mul]

theorem solves_near (ha : z ∈ A.U a) : ∀ᶠ y in 𝓝 z, Solves P.system (P.family a k) y :=
  Filter.Eventually.mono ((A.opened a).mem_nhds ha) fun _ h => P.solves k h

end Cutoffs

end PlaneBundle
end
end ZilberPink.Coordinates
