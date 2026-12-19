import ZilberPink.ResolutionLift
import ZilberPink.ResolutionCompare

/-!
# Selecting a coordinate face along an ultrafilter
-/

namespace ZilberPink.ComplexGerms.Resolution

open Set Function Filter Coordinates
open scoped Topology
noncomputable section

variable {n : ℕ}

def toric (k : ℕ) : Set (Vec k) := {t | ∀ i, t i ≠ 0}

theorem Simple.pull {k : ℕ} {f : Vec n → ℂ} (h : Simple f) (g : Vec k → Vec n)
    (hg : AnalyticAt ℂ g 0) (h₀ : g 0 = 0) (hc : ∀ i, Simple (fun x => g x i)) :
    Simple (f ∘ g) := by
  have ht : Tendsto g (𝓝 0) (𝓝 0) := by simpa only [h₀] using hg.continuousAt.tendsto
  rcases h with h|⟨a,u,hu,hu',he⟩
  · exact .inl (ht.eventually h)
  by_cases hz : ∃ i, a i ≠ 0 ∧ ∀ᶠ x in 𝓝 0, g x i = 0
  · obtain ⟨i,hi,hz⟩ := hz
    left
    filter_upwards [ht.eventually he,hz] with t he hz
    have hm : mon a (g t) = 0 := by_contra fun h => (mon_ne_iff _ _).mp h i hi hz
    rw [comp_apply,he,hm,zero_mul]
  right
  have hp : Normal (mon a ∘ g) := by
    refine Normal.prod (Finset.univ : Finset (Fin n)) (g := fun i t => g t i ^ a i) fun i _ => ?_
    by_cases hi : a i = 0
    · simp only [hi,pow_zero]
      exact Normal.unit analyticAt_const one_ne_zero
    exact ((hc i).resolve_left fun h => hz ⟨i,hi,h⟩).pow _
  exact (hp.mul (Normal.unit (hu.comp_of_eq hg h₀) (by simpa [h₀] using hu'))).congr
    (EventuallyEq.symm (ht.eventually he))

theorem face (F : Ultrafilter (Vec n)) (hF : (F : Filter (Vec n)) ≤ 𝓝 0) :
    ∃ (k : ℕ) (g : Vec k → Vec n), k ≤ n ∧ AnalyticAt ℂ g 0 ∧ g 0 = 0 ∧
      (F : Filter (Vec n)) ≤ map g (𝓝[toric k] 0) ∧ ∀ i, Simple (fun t => g t i) := by
  classical
  let S := {i : Fin n | ∀ᶠ x in (F : Filter (Vec n)), x i ≠ 0}
  let k := Fintype.card S
  let e := Fintype.equivFin S
  let g := fun (x : Vec k) (i : Fin n) => if h : i ∈ S then x (e ⟨i,h⟩) else 0
  let r := fun (x : Vec n) (i : Fin k) => x (e.symm i).val
  have hr : Continuous r := continuous_pi fun _ => continuous_apply _
  have h₀ : g 0 = 0 := funext fun i => by simp [g]
  have ht : ∀ᶠ x in (F : Filter (Vec n)), ∀ i, x i ≠ 0 ↔ i ∈ S := by
    apply eventually_all.mpr
    intro i
    rcases Ultrafilter.eventually_or.mp (Eventually.of_forall (f := (F : Filter (Vec n)))
      fun x => em (x i ≠ 0)) with h|h
    · exact h.mono fun _ hx => iff_of_true hx h
    exact h.mono fun _ hx => iff_of_false hx (fun hi => by
      obtain ⟨_,ha,hb⟩ := (h.and hi).exists
      exact ha hb)
  have he : Tendsto r (F : Filter (Vec n)) (𝓝[toric k] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨(hr.tendsto 0).mono_left hF,ht.mono fun x hx i => (hx _).mpr (e.symm i).property⟩
  have hh : ∀ᶠ x in (F : Filter (Vec n)), g (r x) = x := by
    filter_upwards [ht] with x hx
    funext i
    by_cases h : i ∈ S
    · simp [g,r,h]
    simp [g,h,not_ne_iff.mp (mt (hx i).mp h)]
  have hk : k ≤ n := by simpa only [Fintype.card_fin] using Fintype.card_le_of_injective (Subtype.val : S → Fin n) Subtype.val_injective
  refine ⟨k,g,hk,analyticAt_pi_iff.mpr fun i => ?_,h₀,le_map_of_section he hh,fun i => ?_⟩
  · by_cases h : i ∈ S
    · simp only [dif_pos h]; exact analyticAt_pi_iff.mp analyticAt_id _
    simp only [dif_neg h]; exact analyticAt_const
  by_cases h : i ∈ S
  · simp only [g,dif_pos h]; exact .inr (Normal.coordinate _)
  exact .inl (Eventually.of_forall fun _ => dif_neg h)

end
end ZilberPink.ComplexGerms.Resolution
