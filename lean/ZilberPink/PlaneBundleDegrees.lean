import ZilberPink.PlaneBundleColumns

/-!
# Orders of a frame at infinity

In the inverse coordinate t, the j-th frame column is
t raised to its integer degree times a holomorphic column.
The normalized columns may initially be dependent at zero.
-/

namespace ZilberPink.Coordinates.PlaneBundle

open Function Set Filter
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {r : ℕ}

theorem min_nonzero (a : Fin r → ℤ) {v : Vec r} (hv : v ≠ 0) :
    ∃ j, v j ≠ 0 ∧ ∀ k, v k ≠ 0 → a j ≤ a k := by
  classical
  let S := Finset.univ.filter (fun j => v j ≠ 0)
  obtain ⟨j,hj⟩ := Function.ne_iff.mp hv
  have he (u) : u ∈ S ↔ v u ≠ 0 := by simp only [S,Finset.mem_filter,Finset.mem_univ,true_and]
  obtain ⟨k,hk,hm⟩ := S.exists_min_image a ⟨j,(he j).mpr hj⟩
  exact ⟨k,(he k).mp hk,fun u hu => hm u ((he u).mpr hu)⟩

theorem mero_matrix {F : ℂ → Mat r} {z : ℂ} (h : ∀ i j, MeromorphicAt (fun t => F t i j) z) :
    MeromorphicAt F z := by
  classical
  choose k hk using h
  let m := Finset.univ.sup (fun i => Finset.univ.sup (k i))
  refine ⟨m,analyticAt_pi_iff.mpr fun i => analyticAt_pi_iff.mpr fun j => ?_⟩
  have hi : k i j ≤ m := (Finset.le_sup (f := k i) (Finset.mem_univ j)).trans
    (Finset.le_sup (f := fun u => Finset.univ.sup (k u)) (Finset.mem_univ i))
  have ha : AnalyticAt ℂ (fun t => (t-z)^(m-k i j)) z := (analyticAt_id.sub analyticAt_const).pow _
  apply (ha.fun_smul (hk i j)).congr
  exact .of_forall (fun t => by
    change (t-z)^(m-k i j) • ((t-z)^k i j • F t i j) = (t-z)^m • F t i j
    rw [smul_smul,← pow_add,Nat.sub_add_cancel hi])

namespace Atlas

variable {A : Atlas r} (E : A.Frame)

theorem Frame.regular : A.RegularMatrix E.F := by
  intro j
  exact ⟨fun i z hz => analyticAt_pi_iff.mpr fun k =>
    analyticAt_pi_iff.mp (analyticAt_pi_iff.mp (E.analytic i z hz) k) j,fun i => E.mero i j⟩

def Frame.degrees (a : Fin r → ℤ) (K : ℂ → Mat r) : Prop :=
  AnalyticAt ℂ K 0 ∧ ∀ᶠ t : ℂ in 𝓝[≠] 0, ∀ i j,
    ((A.B A.last t⁻¹)⁻¹ * E.F t⁻¹) i j = t ^ (a j) * K t i j

theorem Frame.exists_degrees :
    ∃ (a : Fin r → ℤ) (K : ℂ → Mat r), E.degrees a K ∧ ∀ᶠ t in 𝓝[≠] (0:ℂ), (K t).det ≠ 0 := by
  obtain ⟨n,hn⟩ := mero_matrix E.mero
  let K : ℂ → Mat r := fun t => t^n • ((A.B A.last t⁻¹)⁻¹ * E.F t⁻¹)
  have hK : AnalyticAt ℂ K 0 := by simpa only [sub_zero] using hn
  refine ⟨fun _ => -(n:ℤ),K,⟨hK,?_⟩,?_⟩
  · filter_upwards [self_mem_nhdsWithin] with t ht i j
    simp only [K,zpow_neg,zpow_natCast,Matrix.smul_apply,smul_eq_mul]
    exact (inv_mul_cancel_left₀ (pow_ne_zero n ht) _).symm
  filter_upwards [A.exterior_inv,self_mem_nhdsWithin] with t ht hn
  unfold K
  rw [Matrix.det_smul]
  exact mul_ne_zero (pow_ne_zero _ (pow_ne_zero _ hn)) ((A.localDet_ne_iff _ ht).mpr (E.basis _))

/-- Diagonal transition powers after a holomorphic change of frame near infinity. -/
structure Splitting (A : Atlas r) where
  frame : A.Frame
  degree : Fin r → ℤ
  K : ℂ → Mat r
  regular : frame.degrees degree K
  invertible : (K 0).det ≠ 0

end Atlas
end
end ZilberPink.Coordinates.PlaneBundle
