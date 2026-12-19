import ZilberPink.YXCore

/-!
# Small metric disks along a projected path

An upper bound for the conformal density in terms
of reciprocal distance gives uniform radii for the
log-energy oscillation estimate.
-/

namespace ZilberPink.Energy

open Set MeasureTheory Metric

noncomputable section

variable {F : Set ℂ} {ρ : ℂ → ℝ} {C δ : ℝ}

theorem Disk.avoiding_small (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (hC : 2*δ*C ≤ Real.log 2/8)
    (hb : ∀ w ∉ F, 0 ≤ ρ w ∧ ρ w * infDist w F ≤ C) {z : ℂ} (hz : 0 < infDist z F) :
    ∀ w ∈ (Disk.avoiding F δ z).region, ρ w * (Disk.avoiding F δ z).radius ≤ Real.log 2/8 := by
  intro w hw
  have ⟨hs,ht⟩ := hb w (Disk.avoiding_region ⟨hδ,by linarith⟩ hz hw)
  have hd : dist w z ≤ (Disk.avoiding F δ z).radius := hw
  rw [Disk.avoiding_radius hδ hz] at hd ⊢
  have hi := (lipschitz_infDist_pt F).dist_le_mul z w
  rw [Real.dist_eq,NNReal.coe_one,one_mul,dist_comm z w] at hi
  have hv : infDist z F ≤ 2*infDist w F := by
    linarith [le_abs_self (infDist z F - infDist w F),mul_le_mul_of_nonneg_right hδ' hz.le]
  calc
    _ ≤ ρ w * (δ * (2*infDist w F)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hv hδ.le) hs
    _ = 2*δ*(ρ w * infDist w F) := by ring
    _ ≤ 2*δ*C := mul_le_mul_of_nonneg_left ht (by positivity)
    _ ≤ _ := hC

theorem PathDisks.exists_small_avoiding {P : Finset ℂ} {γ : ℝ → ℂ} {s t R ε : ℝ} {speed : ℝ → ℝ}
    (hδ : 0 < δ) (hδ' : δ ≤ 1/2) (hC : 2*δ*C ≤ Real.log 2/8)
    (hb : ∀ w ∉ P, 0 ≤ ρ w ∧ ρ w * infDist w P ≤ C) (hP : P.Nonempty) (hr : ∀ p ∈ P, ‖p‖ ≤ R)
    (he : 0 < ε) (hg : ∀ a ∈ Icc s t, ‖γ a‖ ≤ 2*R ∧ ∀ p ∈ P, ε ≤ dist (γ a) p)
    (hst : s ≤ t) (hc : ContinuousOn γ (Icc s t))
    (hi : IntervalIntegrable speed volume s t) (hp : ∀ x ∈ Icc s t, 0 ≤ speed x)
    (hs : ∀ u v, s ≤ u → u ≤ v → v ≤ t → dist (γ v) (γ u) ≤ ∫ x in u..v, speed x) :
    ∃ A : PathDisks s t, (∀ a, (A.D a).center = γ a) ∧
      (∀ a ∈ Icc s t, (A.D a).region ⊆ Cut.core P R ε) ∧
      (∀ a ∈ Icc s t, ∀ z ∈ (A.D a).region, ρ z * (A.D a).radius ≤ Real.log 2/8) ∧
      A.cost t = δ⁻¹ * ∫ x in s..t, speed x / infDist (γ x) P := by
  have hn (a : ℝ) (ha : a ∈ Icc s t) := he.trans_le (Cut.infDist_lower hP (hg a ha).2)
  have hγ : MapsTo γ (Icc s t) (P : Set ℂ)ᶜ := fun a ha =>
    (P.finite_toSet.isClosed.notMem_iff_infDist_pos hP).mpr (hn a ha)
  obtain ⟨A,hA,_,_,ht⟩ := exists_avoiding hst hc P.finite_toSet.isClosed hP hγ ⟨hδ,by linarith⟩ hi hp hs
  refine ⟨A,fun _ => by rw [hA]; rfl,fun a ha => ?_,fun a ha => ?_,ht⟩
  · rw [hA]
    exact Cut.disk_core hP hr he (hg a ha).1 (hg a ha).2 hδ hδ'
  · rw [hA]
    exact Disk.avoiding_small hδ hδ' hC hb (hn a ha)

end
end ZilberPink.Energy
