import ZilberPink.ENVariation
import ZilberPink.PeriodRank

/-!
# Equality of period dimensions under passage to endomorphisms

The commutator on matrix units detects every lowering entry of
the original flag derivative. Thus the two variations give the
same injectivity test on every plot, including singular inputs.
-/

namespace ZilberPink.Coordinates

open Filter
open scoped Topology

variable {r d : ℕ}

namespace EndHodge

variable {B : Vec d → Mat r} {a : Fin r → ℤ}

private theorem kernel_iff (h0 : (B 0).det ≠ 0) (v : Vec d) :
    v ∈ flagKernel a B ↔ ∀ i j, a i < a j + 0 → ((B 0)⁻¹ * tangent B v) i j = 0 := by
  have hu := isUnit_iff_ne_zero.mpr h0
  constructor
  · intro h i j hij
    exact (mem_step_iff a _ hu _ _).mp (h j) i (by omega)
  · intro h j
    exact (mem_step_iff a _ hu _ _).mpr fun i hi => h i j (by omega)

theorem flagKernel_action (a : Fin r → ℤ) (hb : ∀ i j, AnalyticAt ℂ (fun t => B t i j) 0)
    (h0 : (B 0).det ≠ 0) :
    flagKernel (label a) (fun t => action (B t)) = flagKernel a B := by
  ext v
  rw [kernel_iff (B := fun t => action (B t)) (action_det_ne h0), kernel_iff h0,
    tangent_action_frame hb h0 v]
  exact ad_lower_iff a _ 0 le_rfl

end EndHodge

namespace Variation

variable {X : Type*} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n} (V : Variation M r)

theorem endomorphisms_periodTest (Z : Set X) (d : ℕ) :
    V.endomorphisms.periodTest Z d ↔ V.periodTest Z d := by
  have aux (i : X) (f : Vec d → X) (hi : ∀ᶠ t in 𝓝 0, f t ∈ V.patch i)
      (B : Vec d → Mat r) (hb : HorizontalFrame V.label (V.H i ∘ f) B) :
      HorizontalFrame V.endomorphisms.label (V.endomorphisms.H i ∘ f) (fun t => EndHodge.action (B t)) ∧
        flagKernel V.endomorphisms.label (fun t => EndHodge.action (B t)) = flagKernel V.label B :=
    ⟨EndHodge.horizontalFrame hb (hi.mono fun _ h => (V.polarized i _ h).basis),
      EndHodge.flagKernel_action V.label hb.analytic hb.flags.self_of_nhds.1⟩
  constructor
  · rintro ⟨i,f,C,hf,hi,hc,hk⟩
    have hi' : ∀ᶠ t in 𝓝 0, f t ∈ V.patch i := hi.mono fun _ h => h.1
    obtain ⟨B,hb⟩ := V.transversality i d f hf hi'
    obtain ⟨ha,he⟩ := aux i f hi' B hb
    change flagKernel V.endomorphisms.label C ⊆ {0} at hk
    rw [hc.flagKernel_eq ha, he] at hk
    exact ⟨i,f,B,hf,hi,hb,hk⟩
  · rintro ⟨i,f,B,hf,hi,hb,hk⟩
    obtain ⟨ha,he⟩ := aux i f (hi.mono fun _ h => h.1) B hb
    change flagKernel V.label B ⊆ {0} at hk
    rw [← he] at hk
    exact ⟨i,f,_,hf,hi,ha,hk⟩

variable [IrreducibleSpace X]

private theorem periodTest_le_data_p (Y : Subvariety X) (h : V.periodTest (Y : Set X) d) :
    (d : ℤ) ≤ V.data.p Y := by
  obtain ⟨i,f,B,hf,hi,hb,hk⟩ := h
  have ht := V.flagRank_le_period hf (hi.mono fun _ hy => hy.2) hi.self_of_nhds.1 hb
  rwa [flagRank_eq_dim hb.flags.self_of_nhds.1 hk] at ht

theorem endomorphisms_period (Y : Subvariety X) : V.endomorphisms.data.p Y = V.data.p Y := by
  classical
  apply le_antisymm
  · apply V.periodTest_le_data_p Y
    apply (V.endomorphisms_periodTest (Y : Set X) _).mp
    exact Nat.findGreatest_spec (Nat.zero_le _) (V.endomorphisms.periodTest_zero Y.isIrreducible.1)
  · apply V.endomorphisms.periodTest_le_data_p Y
    apply (V.endomorphisms_periodTest (Y : Set X) _).mpr
    exact Nat.findGreatest_spec (Nat.zero_le _) (V.periodTest_zero Y.isIrreducible.1)

end Variation
end ZilberPink.Coordinates
