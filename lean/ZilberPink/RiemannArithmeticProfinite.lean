import ZilberPink.RiemannArithmeticAction
import ZilberPink.RiemannArithmeticField
import ZilberPink.RiemannMomentExistence

namespace ZilberPink.RiemannCover

open PathCover Function Set Filter
open scoped Topology
noncomputable section

variable {P Q R : Finset ℂ} {n m : ℕ}

theorem enough (P : Finset ℂ) : Enough P := by
  intro Ω _ _ _ π S
  exact S.exists_conjugates

theorem arithmetic_presentations (h : ∀ a ∈ P, IsAlgebraic ℚ a) :
    Presentations P (fun M => M.IsArithmetic ∧ ConnectedSpace M.Ω) := by
  intro Ω _ _ _ π S
  obtain ⟨n,F,hF,_⟩ := S.exists_arithmetic_coordinates h
  exact ⟨n,F,hF,show ConnectedSpace Ω from inferInstance⟩

variable (z : punctured P)

def profiniteAction : baseAut z →* MulAut (Completed z) := Substitution.action (enough P) z

theorem matches_profiniteAction (σ : baseAut z) (a : Completed z) :
    Substitution.Matches σ a (profiniteAction z σ a) := Substitution.matches_action _ _ _ _

theorem continuous_profiniteAction (σ : baseAut z) : Continuous (profiniteAction z σ) :=
  Substitution.continuous_action _ _ _

variable {z}

theorem Model.IsArithmetic.turn_fixed {M : Model P n} [ConnectedSpace M.Ω] (h : M.IsArithmetic)
    (hz : IsAlgebraic ℚ z.val) : ∃ D : Finset ℂ, (∀ a ∈ D, IsAlgebraic ℚ a) ∧
      ∀ (σ : baseAut z), (∀ a ∈ D, σ.val a = a) → ∀ b, M.turn z (profiniteAction z σ b) = M.turn z b := by
  obtain ⟨D,hD,he⟩ := h.finite_definition hz
  refine ⟨D,hD,fun σ hs b => ?_⟩
  obtain ⟨e,h₀⟩ := he σ.val σ.property.2 hs
  have hv (x : M.layer z) : e.lift σ.property.1 x = x := Subtype.ext (h₀ x)
  apply Equiv.ext
  intro x
  simpa only [hv] using (matches_profiniteAction z σ b n M M e x).symm

variable (hP : ∀ a ∈ P, IsAlgebraic ℚ a) (hz : IsAlgebraic ℚ z.val)
include hP hz

theorem profiniteAction_one {σ : baseAut z} (h : ∀ a, IsAlgebraic ℚ a → σ.val a = a) :
    profiniteAction z σ = 1 := by
  apply MulEquiv.ext
  intro b
  refine Presentations.separates (P := P) (good := fun M => M.IsArithmetic ∧ ConnectedSpace M.Ω)
    (arithmetic_presentations hP) z fun n M hM x => ?_
  letI := hM.2
  obtain ⟨D,hD,he⟩ := hM.1.turn_fixed hz
  rw [he σ (fun t ht => h t (hD t ht))]
  rfl

theorem profiniteAction_congr {σ τ : baseAut z} (h : ∀ a, IsAlgebraic ℚ a → σ.val a = τ.val a) :
    profiniteAction z σ = profiniteAction z τ := by
  have he : profiniteAction z (τ⁻¹*σ) = 1 := by
    refine profiniteAction_one hP hz fun a ha => ?_
    change τ.val.symm (σ.val a) = a
    rw [h a ha,τ.val.symm_apply_apply]
  rw [map_mul,map_inv,inv_mul_eq_one] at he
  exact he.symm

theorem continuous_substitution {X : Type*} [TopologicalSpace X] (f : X → baseAut z)
    (hf : ∀ a, IsAlgebraic ℚ a → ∀ t, ∀ᶠ s in 𝓝 t, (f s).val a = (f t).val a) :
    Continuous (fun p : X × Completed z => profiniteAction z (f p.1) p.2) := by
  refine Presentations.continuous_of_turn (P := P) (good := fun M => M.IsArithmetic ∧ ConnectedSpace M.Ω)
    (arithmetic_presentations hP) fun n M hM u => ?_
  letI := hM.2
  obtain ⟨D,hD,he⟩ := hM.1.turn_fixed hz
  refine continuous_iff_continuousAt.mpr fun p => ?_
  let σ := f p.1
  have hs : ∀ᶠ s in 𝓝 p.1, ∀ a ∈ D, (f s * σ⁻¹).val a = a := by
    refine (eventually_all_finite D.finite_toSet).mpr fun a ha => ?_
    have ht : IsAlgebraic ℚ (σ.val.symm a) := IsAlgebraic.algHom σ.val.symm.toRingHom.toRatAlgHom (hD a ha)
    filter_upwards [hf _ ht p.1] with s h'
    change (f s).val (σ.val.symm a) = a
    exact h'.trans (σ.val.apply_symm_apply _)
  have hc : Continuous (fun t : X × Completed z => M.turn z (profiniteAction z σ t.2) u) :=
    (M.continuous_turn z u).comp ((continuous_profiniteAction z σ).comp continuous_snd)
  refine hc.continuousAt.congr_of_eventuallyEq ?_
  filter_upwards [continuous_fst.continuousAt.eventually hs] with y hy
  have hv := he _ hy (profiniteAction z σ y.2)
  change M.turn z ((profiniteAction z (f y.1 * σ⁻¹) * profiniteAction z σ) y.2) = _ at hv
  rw [← map_mul,inv_mul_cancel_right] at hv
  exact congrArg (fun e : Equiv.Perm (M.layer z) => e u) hv

end
end ZilberPink.RiemannCover
