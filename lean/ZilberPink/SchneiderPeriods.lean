import Mathlib.Analysis.SpecialFunctions.Elliptic.Weierstrass
import ZilberPink.UpperChartsQuadratic

/-!
# Discrete period translations in a non-CM lattice
-/

namespace ZilberPink.Schneider

open Function Filter Set
open scoped Topology
noncomputable section

theorem countable_lattice (L : PeriodPair) : (L.lattice : Set ℂ).Countable := by
  apply (countable_range (fun i : ℤ × ℤ => (i.1:ℂ)*L.ω₁+i.2*L.ω₂)).mono
  rintro z hz
  obtain ⟨a,b,h⟩ := PeriodPair.mem_lattice.mp hz
  exact ⟨(a,b),h⟩

theorem reduced (L : PeriodPair) : ∃ K : Set ℂ, IsCompact K ∧ ∀ z : ℂ, ∃ t ∈ L.lattice, z-t ∈ K := by
  let b := L.latticeBasis
  refine ⟨(b.ofZLatticeBasis ℝ).parallelepiped,(b.ofZLatticeBasis ℝ).parallelepiped.isCompact,fun x => ?_⟩
  let t := b.repr.symm (Finsupp.equivFunOnFinite.symm fun i => ⌊(b.ofZLatticeBasis ℝ).repr x i⌋)
  refine ⟨t,t.property,?_⟩
  simp [parallelepiped_basis_eq,t]
  exact ⟨(Int.fract_lt_one _).le,(Int.fract_lt_one _).le⟩

theorem discrete_mod_periods (L : PeriodPair) (v : ℂ)
    (h : ∀ᶠ w in 𝓝 (0:ℂ), ∀ n : ℕ, ∀ t ∈ L.lattice, w = n*v-t → w = 0) :
    ∃ n : ℕ, 0 < n ∧ (n:ℂ)*v ∈ L.lattice := by
  obtain ⟨K,hK,hr⟩ := reduced L
  choose t ht hu using fun n : ℕ => hr (n*v)
  let f := fun n : ℕ => (n:ℂ)*v - t n
  obtain ⟨z,_,a,ha,hf⟩ := hK.tendsto_subseq (x:=f) hu
  have hd : Tendsto (fun n => f (a (n+1)) - f (a n)) atTop (𝓝 0) := by
    simpa only [comp_def,sub_self] using (hf.comp (tendsto_add_atTop_nat 1)).sub hf
  obtain ⟨k,hk⟩ := (hd.eventually h).exists
  have he := ha (show k < k+1 by omega)
  have hh : f (a (k+1)) - f (a k) = ((a (k+1)-a k : ℕ):ℂ)*v - (t (a (k+1)) - t (a k)) := by
    unfold f
    rw [Nat.cast_sub he.le]
    ring
  have hv := L.lattice.sub_mem (ht (a (k+1))) (ht (a k))
  have hz := hk _ _ hv hh
  rw [hh,sub_eq_zero] at hz
  exact ⟨_,Nat.sub_pos_of_lt he,hz.symm ▸ hv⟩

private theorem phase_rational (L : PeriodPair) (hL : L.ω₁ = 1) (v : ℂ)
    (h : ∃ n : ℕ, 0 < n ∧ (n:ℂ)*v ∈ L.lattice) : ∃ a b : ℚ, v = (a:ℂ) + b*L.ω₂ := by
  obtain ⟨n,hn,hv⟩ := h
  obtain ⟨a,b,he⟩ := PeriodPair.mem_lattice.mp hv
  rw [hL,mul_one] at he
  refine ⟨(a:ℚ)/n,(b:ℚ)/n,?_⟩
  push_cast
  field_simp [hn.ne']
  linear_combination -he

theorem quadratic_of_commensurable (L : PeriodPair) (hL : L.ω₁ = 1) (v : ℂ) (hv : v.im ≠ 0)
    (h : ∀ u ∈ L.lattice, ∃ n : ℕ, 0 < n ∧ (n:ℂ)*(v*u) ∈ L.lattice) :
    Coordinates.UpperCharts.QuadraticSlope L.ω₂ := by
  obtain ⟨a,b,he⟩ := phase_rational L hL v (by simpa [hL] using h _ L.ω₁_mem_lattice)
  obtain ⟨c,d,hf⟩ := phase_rational L hL _ (h _ L.ω₂_mem_lattice)
  have hb : b ≠ 0 := by intro hz; simp [he,hz] at hv
  refine ⟨(d-a)/b,c/b,?_⟩
  rw [he] at hf
  push_cast
  field_simp [hb]
  linear_combination hf

end
end ZilberPink.Schneider
