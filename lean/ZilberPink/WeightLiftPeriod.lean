import ZilberPink.HodgeProductRecovery
import ZilberPink.WeightLiftParabolic
import ZilberPink.AffinePowerFlag

/-!
# Period rank after tensoring with a constant variation

Adjoining the constant factor leaves the flag derivative kernel
on every plot unchanged, even on singular subvarieties.
-/

namespace ZilberPink.Coordinates

noncomputable section
open HodgeSum HodgeProduct Filter
open scoped Topology
variable {r s d : ℕ}

namespace HodgeProduct

private theorem kernel_test {F : Vec d → Mat r} (hF : (F 0).det ≠ 0) (a : Fin r → ℤ) (v : Vec d) :
    v ∈ flagKernel a F ↔ ∀ i j, a i < a j → ((F 0)⁻¹ * tangent F v) i j = 0 := by
  have hu := isUnit_iff_ne_zero.mpr hF
  exact ⟨fun h i j hij => (mem_step_iff a _ hu _ _).mp (h j) i hij.not_ge,
    fun h j => (mem_step_iff a _ hu _ _).mpr fun i hi => h i j (lt_of_not_ge hi)⟩

theorem pair_kernel (a : Fin r → ℤ) (b : Fin s → ℤ) (hs : 0 < s)
    {F : Vec d → Mat r} {G : Vec d → Mat s}
    (hf : ∀ i j, AnalyticAt ℂ (fun t => F t i j) 0) (hg : ∀ i j, AnalyticAt ℂ (fun t => G t i j) 0)
    (hF : (F 0).det ≠ 0) (hG : (G 0).det ≠ 0) :
    flagKernel (Fin.append (label a b) b) (fun t => block (box (F t) (G t)) (G t)) =
      flagKernel a F ∩ flagKernel b G := by
  rw [flagKernel_block]
  ext v
  by_cases h : v ∈ flagKernel b G
  · simp only [Set.mem_inter_iff,h,and_true]
    rw [kernel_test (F:=fun t => box (F t) (G t)) (box_det_ne hF hG),kernel_test hF,
      tangent_box hf hg,box_inv hF hG,mul_add,box_mul,box_mul,
      (F 0).nonsing_inv_mul (isUnit_iff_ne_zero.mpr hF),(G 0).nonsing_inv_mul (isUnit_iff_ne_zero.mpr hG)]
    exact box_upper a b hs _ _ ((kernel_test hG b v).mp h)
  · simp [h]

end HodgeProduct

namespace Variation

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
  (V : Variation M r) (hw : V.weight = 0) {w : ℤ} {b : Fin s → ℤ}
  {Q : Matrix (Fin s) (Fin s) ℚ} {B : Mat s} (hB : Polarized w b Q B) (hs : 0 < s)

include hs in
theorem pairedTensor_constant_test (Z : Set X) (d : ℕ) :
    (V.pairedTensor (constantVariation M w b Q B hB) hw).periodTest Z d ↔ V.periodTest Z d := by
  let W := constantVariation M w b Q B hB
  let U := V.pairedTensor W hw
  let G := fun _ : Vec d => B
  have hk : flagKernel b G = Set.univ := by
    apply Set.eq_univ_of_forall
    intro v j
    have he : (fun i => tangent G v i j) = 0 := by ext i; simp [tangent,G]
    rw [he]
    exact zero_in_columnSpace _ _
  have aux (i : X) (f : Vec d → X) (hi : ∀ᶠ t in 𝓝 0, f t ∈ V.patch i)
      (F : Vec d → Mat r) (hf : HorizontalFrame V.label (V.H i ∘ f) F) :
      ∃ K, HorizontalFrame U.label (U.H i ∘ f) K ∧ flagKernel U.label K = flagKernel V.label F := by
    have hg : HorizontalFrame b (W.H i ∘ f) G := by
      refine ⟨fun _ _ => analyticAt_const,Eventually.of_forall (fun _ => ⟨hB.basis,fun _ => rfl⟩),?_⟩
      intro v j
      have he : (fun k => tangent G v k j) = 0 := by ext k; simp [tangent,G]
      rw [he]
      exact zero_in_columnSpace _ _
    have hfg := HodgeProduct.horizontalFrame hf hg (hi.mono fun _ h => (V.polarized i _ h).basis)
      (Eventually.of_forall fun _ => hB.basis)
    refine ⟨fun t => block (box (F t) (G t)) (G t),hfg.block hg,?_⟩
    exact (pair_kernel V.label b hs hf.analytic hg.analytic hf.flags.self_of_nhds.1 hB.basis).trans
      (by rw [hk,Set.inter_univ])
  change U.periodTest Z d ↔ _
  constructor
  · rintro ⟨i,f,C,hf,hi,hc,hk'⟩
    have hi' : ∀ᶠ t in 𝓝 0, f t ∈ V.patch i := hi.mono fun _ h => h.1.1.1
    obtain ⟨F,hF⟩ := V.transversality i d f hf hi'
    obtain ⟨K,hK,he⟩ := aux i f hi' F hF
    change flagKernel U.label C ⊆ {0} at hk'
    rw [hc.flagKernel_eq hK,he] at hk'
    exact ⟨i,f,F,hf,hi.mono (fun _ h => ⟨h.1.1.1,h.2⟩),hF,hk'⟩
  · rintro ⟨i,f,F,hf,hi,hF,hk'⟩
    obtain ⟨K,hK,he⟩ := aux i f (hi.mono fun _ h => h.1) F hF
    change flagKernel V.label F ⊆ {0} at hk'
    rw [← he] at hk'
    exact ⟨i,f,K,hf,hi.mono (fun _ h => ⟨⟨⟨h.1,Set.mem_univ _⟩,Set.mem_univ _⟩,h.2⟩),hK,hk'⟩

variable [IrreducibleSpace X]

private theorem test_le (Y : Subvariety X) (h : V.periodTest (Y : Set X) d) : (d : ℤ) ≤ V.data.p Y := by
  obtain ⟨i,f,B,hf,hi,hb,hk⟩ := h
  have ht := V.flagRank_le_period hf (hi.mono fun _ hy => hy.2) hi.self_of_nhds.1 hb
  rwa [flagRank_eq_dim hb.flags.self_of_nhds.1 hk] at ht

include hs in
theorem pairedTensor_constant_period (Y : Subvariety X) :
    (V.pairedTensor (constantVariation M w b Q B hB) hw).data.p Y = V.data.p Y := by
  classical
  let U := V.pairedTensor (constantVariation M w b Q B hB) hw
  apply le_antisymm
  · apply V.test_le Y
    apply (V.pairedTensor_constant_test hw hB hs (Y : Set X) _).mp
    exact Nat.findGreatest_spec (Nat.zero_le _) (U.periodTest_zero Y.isIrreducible.1)
  · apply U.test_le Y
    apply (V.pairedTensor_constant_test hw hB hs (Y : Set X) _).mpr
    exact Nat.findGreatest_spec (Nat.zero_le _) (V.periodTest_zero Y.isIrreducible.1)

end Variation
end
end ZilberPink.Coordinates
