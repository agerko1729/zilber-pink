import ZilberPink.HiggsGermArc
import ZilberPink.HiggsGermFrame

/-!
# Flatness at an energy maximum for a graded section
-/

namespace ZilberPink.Coordinates.HiggsGerm

open Set Matrix Filter SplitAnalytic FixedPart FiniteMonodromy PuncturedLine
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {r : ℕ} {w p : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {H : ℂ → Mat r} {v : ℂ → Vec r}

private theorem columns_diff {B : Mat r} {S : Set (Fin r)} {x y : Vec r}
    (hx : x ∈ columnSpace B S) (hy : y ∈ columnSpace B S) : x-y ∈ columnSpace B S := by
  obtain ⟨u,hu,rfl⟩ := hx
  obtain ⟨v,hv,rfl⟩ := hy
  exact ⟨u-v,fun i h => by simp [hu i h,hv i h],mulVec_sub ..⟩

theorem step_incl {B : Mat r} {q : ℤ} (h : p ≤ q) : step a B q ⊆ step a B p := by
  rintro _ ⟨u,hu,rfl⟩
  exact ⟨u,fun i hi => hu i (fun hv => hi (h.trans hv)),rfl⟩

theorem component_sub {B : Mat r} {x y : Vec r} (hd : B.det ≠ 0) (hy : y ∈ step a B (p+1)) :
    hodgeComponent a B (x-y) p = hodgeComponent a B x p := by
  rw [component_eq,component_eq,mulVec_sub,mulVec_sub,projector_fixes _ _ hd _ hy,
    projector_fixes _ _ hd _ (step_incl (show p ≤ p+1 by omega) hy)]
  abel

theorem maximum_zero (h : ∀ᶠ t in 𝓝 0, HorizontalAt w a Q H t) (hv : AnalyticAt ℂ v 0)
    (hs : ∀ᶠ t in 𝓝 0, v t ∈ step a (H t) p ∧ deriv v t ∈ step a (H t) p)
    (hm : IsLocalMax (fun t => energy w p Q (hodgeComponent a (H t) (v t) p)) 0) :
    ∀ᶠ t in 𝓝 0, hodgeComponent a (H t) (v t) p = hodgeComponent a (H 0) (v 0) p := by
  have hp := h.mono fun _ ht => ht.1
  have hb := hp.self_of_nhds
  obtain ⟨F,hF,h₀,he⟩ := exists_frame h
  obtain ⟨u,hu,hu₀,hU⟩ := exists_cut (p+1) h hv
  let f := v-u
  have hf₀ : f 0 = hodgeComponent a (H 0) (v 0) p := by
    rw [component_of_step hb.basis hs.self_of_nhds.1,← hu₀]
    rfl
  have hm₀ : -star (f 0) ∈ step a (H 0) (w-p) := by
    rw [hf₀]
    exact (stepSpace _ _ _).neg_mem (piece_le_step le_rfl (hb.realForm _ _ (hodgeComponent_mem ..)))
  obtain ⟨k,hk,hk₀,hK⟩ := exists_cut (w-p) h (analyticAt_const (v := -star (f 0)))
  rw [projector_fixes _ _ hb.basis _ hm₀] at hk₀
  have hL : ∀ᶠ t in 𝓝 0, hodgeComponent a (H t) (f t) p = hodgeComponent a (H t) (v t) p := by
    filter_upwards [hp,hU] with t hb hu
    exact component_sub hb.basis hu.1
  have hq : w+1-(p+1) = w-p := by omega
  have heq : ∀ᶠ t in 𝓝 0, f t = f 0 ∧ k t = k 0 := by
    apply arc_constant (p := p+1) hF.continuousAt h₀ he hp (hv.sub hu) hk hk₀
    · rw [add_sub_cancel_right]
      filter_upwards [hs,hU] with t ht hu
      exact ⟨(stepSpace _ _ _).sub_mem ht.1 (step_incl (show p ≤ p+1 by omega) hu.1),
        columns_diff hu.2.1 hU.self_of_nhds.2.1⟩
    · rw [hq]
      filter_upwards [hK] with t ht
      refine ⟨ht.1,?_⟩
      have hh := columns_smul ht.2.1 (-1:ℂ)
      rwa [neg_one_smul,neg_sub,← hk₀] at hh
    · rw [add_sub_cancel_right]
      filter_upwards [hs,hU,he,hv.eventually_analyticAt,hu.eventually_analyticAt] with t hs hu he hv ha
      rw [he.2,deriv_sub hv.differentiableAt ha.differentiableAt]
      rw [add_sub_cancel_right] at hu
      exact (stepSpace _ _ _).sub_mem hs.2 hu.2.2
    · rw [hq]
      filter_upwards [hK,he] with t ht he
      rw [he.2]
      exact ht.2.2
    rw [add_sub_cancel_right]
    filter_upwards [hm,hL] with t hm hL
    change energy w p Q (hodgeComponent a (H t) (f t) p) ≤ energy w p Q (f 0)
    rw [hL,hf₀]
    exact hm
  filter_upwards [heq,hL,hK,hp,hs,hU] with t he hL hk hb hs hu
  have hf : f t ∈ step a (H t) p := (stepSpace _ _ _).sub_mem hs.1 (step_incl (show p ≤ p+1 by omega) hu.1)
  have hh : star (f t) ∈ step a (H t) (w+1-(p+1)) := by
    rw [hq,he.1,← neg_neg (star (f 0)),← hk₀,← he.2]
    exact (stepSpace _ _ _).neg_mem hk.1
  have hk' := projector_kills _ _ hb _ hh
  rw [star_star] at hk'
  rw [← hL,component_of_step hb.basis hf,hk',sub_zero,he.1,hf₀]

end
end ZilberPink.Coordinates.HiggsGerm
