import ZilberPink.LiftBranchDimension
import ZilberPink.ResolutionFace

/-!
# Generic punctured parameters for any approaching ultrafilter
-/

namespace ZilberPink.ComplexGerms.Resolution

open Set Function Filter Coordinates
open scoped Topology
noncomputable section


variable {n : ℕ} {F : Ultrafilter (Vec n)}

theorem generic_le_toric : generic (0 : Vec n) ≤ 𝓝[toric n] 0 :=
  le_inf generic_le_nhds (le_principal_iff.mpr generic_all)

theorem exists_generic_lift (hF : (F : Filter (Vec n)) ≤ 𝓝[toric n] 0) :
    ∃ (k : ℕ) (g : Vec k → Vec n) (G : Ultrafilter (Vec k)), k ≤ n ∧
      AnalyticAt ℂ g 0 ∧ g 0 = 0 ∧ Tendsto g (𝓝[toric k] 0) (𝓝[toric n] 0) ∧
      (G : Filter (Vec k)) ≤ generic 0 ∧ map g (G : Filter (Vec k)) = (F : Filter (Vec n)) := by
  classical
  have hn : ∃ d, Nonempty (Chart d (F : Filter (Vec n)) 0) :=
    ⟨n,⟨⟨id,analyticAt_id,rfl,by rw [map_id]; exact hF.trans nhdsWithin_le_nhds⟩⟩⟩
  let d := Nat.find hn
  have hd : d ≤ n := Nat.find_min' hn ⟨⟨id,analyticAt_id,rfl,by rw [map_id]; exact hF.trans nhdsWithin_le_nhds⟩⟩
  obtain ⟨C⟩ := Nat.find_spec hn
  obtain ⟨J,hJ,hJF⟩ := lift_ultra C.lifts
  obtain ⟨k,v,hk,hv,hv₀,hvJ,hs⟩ := exists_simple_lift hJ (fun i t => C.g t i) (analyticAt_pi_iff.mp C.analytic)
  obtain ⟨G,hG,hGJ⟩ := lift_ultra hvJ
  let g := C.g ∘ v
  have ha : AnalyticAt ℂ g 0 := C.analytic.comp_of_eq hv hv₀
  have h₀ : g 0 = 0 := (congrArg C.g hv₀).trans C.center
  have he : map g (G : Filter (Vec k)) = (F : Filter (Vec n)) := by
    rw [show g = C.g ∘ v from rfl,← map_map,hGJ,hJF]
  have hc : (G : Filter (Vec k)) ≤ generic 0 := by
    by_contra h
    obtain ⟨j,hj,⟨B⟩⟩ := dimension_drop (hG.trans nhdsWithin_le_nhds) h
    exact Nat.find_min hn (hj.trans_le hk) ⟨B.comp g ha h₀ he.ge⟩
  have hh : ∀ᶠ t in (G : Filter (Vec k)), g t ∈ toric n := by
    change toric n ∈ map g (G : Filter (Vec k))
    rw [he]
    exact hF self_mem_nhdsWithin
  have ht : ∀ᶠ t in 𝓝[toric k] 0, g t ∈ toric n := by
    apply eventually_all.mpr
    intro i
    rcases hs i with h|⟨a,h⟩
    · obtain ⟨_,h,h'⟩ := (hh.and (h.filter_mono (hG.trans nhdsWithin_le_nhds))).exists
      exact (h i h').elim
    filter_upwards [self_mem_nhdsWithin,nhdsWithin_le_nhds h.near_ne] with t ht he
    exact he.mpr fun j _ => ht j
  have hl : Tendsto g (𝓝 0) (𝓝 0) := by simpa only [h₀] using ha.continuousAt.tendsto
  exact ⟨k,g,G,hk.trans hd,ha,h₀,tendsto_nhdsWithin_iff.mpr ⟨hl.mono_left nhdsWithin_le_nhds,ht⟩,hc,he⟩


end
end ZilberPink.ComplexGerms.Resolution
