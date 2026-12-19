import ZilberPink.ResolutionLocal

/-!
# Analytic dimension drop for nongeneric approaching ultrafilters
-/

namespace ZilberPink.ComplexGerms.Resolution

open Set Function Filter Coordinates
open scoped Topology
noncomputable section


variable {n : ℕ} {F : Ultrafilter (Vec n)}

private theorem hyperplane {d : ℕ} {G : Ultrafilter (Vec (d+1))}
    (hg : (G : Filter (Vec (d+1))) ≤ 𝓝 0) (j : Fin (d+1))
    (hj : ∀ᶠ t in (G : Filter (Vec (d+1))), t j = 0) : Nonempty (Chart d (G : Filter (Vec (d+1))) 0) := by
  let g : Vec d → Vec (d+1) := fun v => j.insertNth 0 v
  let r : Vec (d+1) → Vec d := fun v => v ∘ j.succAbove
  have h₁ (v) : g v j = 0 := Fin.insertNth_apply_same _ _ _
  have h₂ (v) (i) : g v (j.succAbove i) = v i := Fin.insertNth_apply_succAbove _ _ _ _
  have ha : AnalyticAt ℂ g 0 := by
    apply analyticAt_pi_iff.mpr
    rw [Fin.forall_iff_succAbove j]
    exact ⟨analyticAt_const.congr (.of_forall fun t => (h₁ t).symm),
      fun i => (analyticAt_pi_iff.mp analyticAt_id i).congr (.of_forall fun t => (h₂ t i).symm)⟩
  have h (v) (hv : v j = 0) : g (r v) = v := by
    apply funext
    rw [Fin.forall_iff_succAbove j]
    exact ⟨(h₁ _).trans hv.symm,h₂ _⟩
  have hc : Continuous r := continuous_pi fun _ => continuous_apply _
  exact ⟨⟨g,ha,h 0 rfl,le_map_of_section ((hc.tendsto 0).mono_left hg) (hj.mono h)⟩⟩

theorem dimension_drop (hF : (F : Filter (Vec n)) ≤ 𝓝 0) (hn : ¬ (F : Filter (Vec n)) ≤ generic 0) :
    ∃ d < n, Nonempty (Chart d (F : Filter (Vec n)) 0) := by
  classical
  have hh : ∃ f : Vec n → ℂ, AnalyticAt ℂ f 0 ∧ (∃ᶠ t in 𝓝 0, f t ≠ 0) ∧
      ∀ᶠ t in (F : Filter (Vec n)), f t = 0 := by
    by_contra hz
    apply hn
    rintro S ⟨f,hf,h,hS⟩
    have hu := Ultrafilter.eventually_or.mp (Eventually.of_forall (f := (F : Filter (Vec n)))
      fun t => em (f t = 0))
    exact (hu.resolve_left (fun he => hz ⟨f,hf,h,he⟩)).mp (hS.filter_mono hF)
  obtain ⟨f,hf,hn,hz⟩ := hh
  obtain ⟨C,a,ha⟩ := resolves n F hF f hf hn
  obtain ⟨G,hG,he⟩ := lift_ultra C.lifts
  have hv : ∀ᶠ t in (G : Filter (Vec n)), f (C.g t) = 0 := by
    change ∀ᶠ t in map C.g (G : Filter (Vec n)), f t = 0
    rwa [he]
  have ht : ∀ᶠ t in (G : Filter (Vec n)), ∃ i, t i = 0 := by
    filter_upwards [hv,hG ha.near_ne] with t hv ht
    by_contra! hh
    exact ht.mpr (fun i _ => hh i) hv
  obtain ⟨j,hj⟩ := Ultrafilter.eventually_exists_iff.mp ht
  cases n with
  | zero => exact Fin.elim0 j
  | succ d =>
    obtain ⟨D⟩ := hyperplane hG j hj
    exact ⟨d,Nat.lt_succ_self _,⟨D.comp C.g C.analytic C.center he.ge⟩⟩


end
end ZilberPink.ComplexGerms.Resolution
