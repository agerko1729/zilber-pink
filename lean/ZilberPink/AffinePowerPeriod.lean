import ZilberPink.AffinePowerTest

/-!
# Additivity of period dimension on product subvarieties
-/

namespace ZilberPink.Coordinates.Variation

open Set Filter HodgeSum
open scoped Topology
noncomputable section

variable {X T : Type} [TopologicalSpace X] [TopologicalSpace T] [IrreducibleSpace X] [IrreducibleSpace T]
    {n m r s d : ℕ} {M : ProjectiveModel X n} {N : ProjectiveModel T m}
    (V : Variation M r) (W : Variation N s) (hw : W.weight = V.weight)
    (Y : Subvariety X) (Z : Subvariety T)

private theorem attained_test : ∃ k, V.periodTest (Y : Set X) k ∧ (k:ℤ) = V.data.p Y := by
  classical
  exact ⟨_,Nat.findGreatest_spec (Nat.zero_le (r*r)) (V.periodTest_zero Y.isIrreducible.1),rfl⟩

private theorem le_period_of_test (h : V.periodTest (Y : Set X) d) : (d:ℤ) ≤ V.data.p Y := by
  obtain ⟨i,f,A,hf,hg,hA,hk⟩ := h
  rw [← flagRank_eq_dim hA.flags.self_of_nhds.1 hk]
  exact V.flagRank_le_period hf (hg.mono fun _ ht => ht.2) hg.self_of_nhds.1 hA

theorem productSum_period_product :
    (V.productSum W hw).data.p (M.productVariety N Y Z) = V.data.p Y + W.data.p Z := by
  let J := V.productSum W hw
  let S := M.productVariety N Y Z
  apply le_antisymm
  · obtain ⟨d,⟨i,f,C,hf,hg,hC,hk⟩,he⟩ := attained_test J S
    have hl := (M.regular_fst N).preservesPlots hf
    have hr := (M.regular_snd N).preservesPlots hf
    obtain ⟨A,hA⟩ := V.transversality i.fst _ _ hl (hg.mono fun _ h => h.1.2)
    obtain ⟨B,hB⟩ := W.transversality i.snd _ _ hr (hg.mono fun _ h => h.1.1)
    have hh : HorizontalFrame J.label (J.H i ∘ f) (fun t => block (B t) (A t)) := hB.block hA
    have hi : flagKernel J.label (fun t => block (B t) (A t)) ⊆ {0} := by
      rw [hh.flagKernel_eq hC]
      exact hk
    have hd := dim_le_flagRanks W.label V.label B A hB.flags.self_of_nhds.1 hA.flags.self_of_nhds.1 hi
    have ha := V.flagRank_le_period (Z := Y) hl (hg.mono fun _ h => h.2.1) hg.self_of_nhds.1.2 hA
    have hb := W.flagRank_le_period (Z := Z) hr (hg.mono fun _ h => h.2.2) hg.self_of_nhds.1.1 hB
    change J.data.p S ≤ _
    omega
  obtain ⟨k,hk,he⟩ := attained_test V Y
  obtain ⟨l,hl,he'⟩ := attained_test W Z
  rw [← he,← he',← Nat.cast_add]
  exact le_period_of_test J S (V.productSum_periodTest W hw hk hl)

theorem productSum_period :
    (V.productSum W hw).data.p (whole (M.Product N)) = V.data.p (whole X) + W.data.p (whole T) := by
  rw [← M.productVariety_whole N,productSum_period_product]

end
end ZilberPink.Coordinates.Variation
