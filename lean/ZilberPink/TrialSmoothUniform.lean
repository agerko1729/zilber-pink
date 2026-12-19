import ZilberPink.TrialSmoothGerms

/-!
# Uniform smoothness on all sheets over a compact set
-/

namespace ZilberPink.Energy.TrialSmooth

open Function Set Filter
open scoped Topology
noncomputable section

open Metric MeasureTheory
open scoped ContDiff

open Hermitian Matrix
open scoped Matrix.Norms.Frobenius ComplexOrder
variable {r : ℕ}
open Dirichlet
variable {F Ω : Type} [Group F] [TopologicalSpace Ω]
    {X : FlatCover F Ω} {ρ : F →* Mat r} (H : FlatMetric X ρ)

def SmoothAbove (n : ℕ) (z : ℂ) : Prop := ∀ L : Sheet X, z ∈ L.region → Smooth (mean H n ∘ L.lift) z

theorem smooth_above {n : ℕ} {z : ℂ} (L : Sheet X) (hL : z ∈ L.region)
    (hm : Smooth (mean H n ∘ L.lift) z) : SmoothAbove H n z := by
  intro T hT
  have he := T.proj z hT
  obtain ⟨a,ha⟩ := L.exists_label (p := T.lift z) (he.symm ▸ hL)
  let B : Mat r →L[ℝ] Mat r := LinearMap.toContinuousLinearMap (pull (ρ a)).toLinearMap
  apply (hm.clm B).congr
  filter_upwards [((T.cont _ hT).continuousAt (T.open_region.mem_nhds hT)).eventually ha.nearby,
    T.open_region.eventually_mem hT] with y hy ht
  have h := hy.2
  rw [T.proj y ht] at h
  change mean H n (T.lift y) = (ρ a)ᴴ * mean H n (L.lift y) * ρ a
  rw [← h,mean_equivariant]

theorem uniform_on {Y : Type} [TopologicalSpace Y] {K : Set Y} (hc : IsCompact K)
    {P : ℕ → Y → Prop} (h : ∀ y ∈ K, ∀ᶠ p in atTop ×ˢ 𝓝 y, P p.1 p.2) :
    ∀ᶠ n in atTop, ∀ y ∈ K, P n y := by
  obtain ⟨S,hS,U,hU,h⟩ := mem_prod_iff.mp (hc.mem_prod_nhdsSet_of_forall h)
  filter_upwards [hS] with n hn y hy
  exact h (show (n,y) ∈ S ×ˢ U from ⟨hn,subset_of_mem_nhdsSet hU hy⟩)

theorem uniform_smooth {K : Set ℂ} (hc : IsCompact K) (hk : K ⊆ X.base) :
    ∀ᶠ n in atTop, ∀ z ∈ K, SmoothAbove H n z := by
  apply uniform_on hc
  intro z hz
  obtain ⟨p,hp⟩ := X.onto ⟨z,hk hz⟩
  obtain ⟨L,hL,_⟩ := exists_sheet_at (X := X) p
  have hl : z ∈ L.region := (show X.z p = z from congrArg Subtype.val hp) ▸ hL
  filter_upwards [mean_smooth H L hl,tendsto_snd.eventually (L.open_region.eventually_mem hl)] with u hu hv
  exact smooth_above H L hv hu

end
end ZilberPink.Energy.TrialSmooth
