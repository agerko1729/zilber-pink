import ZilberPink.FrickeCharacters
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Scott's dimension equality for a sum of linear maps
-/

namespace ZilberPink.Scott

open Function Module

theorem solve_changes {K W I : Type} [Field K] [AddCommGroup W] [Module K W]
    [FiniteDimensional K W] [Fintype I] (D : I → W →ₗ[K] W)
    (hz : ∀ x, ∑ i, D i x = 0) (hk : ∀ x, (∀ i, D i x = 0) → x = 0)
    (hd : ∀ f : W →ₗ[K] K, (∀ i x, f (D i x) = 0) → f = 0)
    (hr : ∑ i, finrank K (D i).range ≤ 2 * finrank K W)
    (v : I → W) (hv : ∀ i, v i ∈ (D i).range) (h₀ : ∑ i, v i = 0) :
    ∃ x, ∀ i, D i x = v i := by
  classical
  let E := fun i => (D i).range
  let L : W →ₗ[K] ∀ i, E i := LinearMap.pi fun i => (D i).rangeRestrict
  let S : (∀ i, E i) →ₗ[K] W := {
    toFun := fun y => ∑ i, (y i).val
    map_add' := fun y z => Finset.sum_add_distrib
    map_smul' := fun a y => (Finset.smul_sum ..).symm }
  have hl : Injective L := (injective_iff_map_eq_zero L).mpr fun x hx =>
    hk x fun i => congrArg (fun f : ∀ i, E i => (f i).val) hx
  have he : L.range ≤ S.ker := by
    rintro _ ⟨x,rfl⟩
    exact hz x
  have hs : Surjective S := by
    apply LinearMap.dualMap_injective_iff.mp
    apply (injective_iff_map_eq_zero S.dualMap).mpr
    intro f hf
    apply hd f
    intro i x
    let y : ∀ j, E j := Pi.single i (L x i)
    have hy : S y = D i x := by
      change ∑ j, (y j).val = _
      rw [Finset.sum_eq_single i (fun j _ hj => by simp [y,hj]) (by simp)]
      simp only [y,Pi.single_eq_same]
      rfl
    rw [← hy]
    exact LinearMap.congr_fun hf y
  have h₂ := S.finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hs,finrank_top,Module.finrank_pi_fintype] at h₂
  change _ + _ = ∑ i, finrank K (D i).range at h₂
  have hu : L.range = S.ker := Submodule.eq_of_le_of_finrank_le he (by
    rw [LinearMap.finrank_range_of_inj hl]
    omega)
  let y : ∀ i, E i := fun i => ⟨v i,hv i⟩
  have hy : y ∈ L.range := hu.symm ▸ (show y ∈ S.ker from h₀)
  obtain ⟨x,hx⟩ := hy
  exact ⟨x,fun i => congrArg (fun w : ∀ j, E j => (w i).val) hx⟩

end ZilberPink.Scott
