import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

namespace ZilberPink.Thermal

open Set Function Filter
open scoped Topology
noncomputable section

/-- Costs per copy after subtracting the horizontal hub growth. The index
can include the power and all its nonzero flag-count sectors. -/
structure Spectrum (I : Type*) where
  gamma : ℝ → I → ℝ
  hub : ∀ {a b}, 0 < a → a ≤ b → ∀ i, gamma b i ≤ gamma a i
  upper : ∀ a, 0 < a → BddAbove (range (gamma a))
  floor : ℝ
  lower : ∀ a, 0 < a → ∀ ε > 0, ∃ i, floor - ε < gamma a i

namespace Spectrum
variable {I : Type*} (S : Spectrum I)

def height (h : ℝ) := sSup (range (S.gamma h))
def center := sInf (S.height '' Ioi 0)

theorem le_height {h : ℝ} (hh : 0 < h) (i : I) : S.gamma h i ≤ S.height h :=
  le_csSup (S.upper _ hh) (mem_range_self i)

theorem height_le {h a : ℝ} (hh : 0 < h) (ha : ∀ i, S.gamma h i ≤ a) : S.height h ≤ a := by
  obtain ⟨i,_⟩ := S.lower h hh 1 zero_lt_one
  exact csSup_le ⟨_,mem_range_self i⟩ (by rintro _ ⟨j,rfl⟩;exact ha j)

theorem approx {h ε : ℝ} (hh : 0 < h) (he : 0 < ε) : ∃ i, S.height h - ε < S.gamma h i := by
  by_contra! hn
  linarith [S.height_le hh hn]

theorem mono {h g : ℝ} (hh : 0 < h) (hg : h ≤ g) : S.height g ≤ S.height h :=
  S.height_le (hh.trans_le hg) fun i => (S.hub hh hg i).trans (S.le_height hh i)

theorem floor_le_height {h : ℝ} (hh : 0 < h) : S.floor ≤ S.height h := by
  by_contra! hn
  obtain ⟨i,hi⟩ := S.lower h hh _ (sub_pos.mpr hn)
  linarith [S.le_height hh i]

theorem floor_le : S.floor ≤ S.center :=
  le_csInf ⟨_,1,show (0:ℝ)<1 from zero_lt_one,rfl⟩ (by rintro _ ⟨h,hh,rfl⟩;exact S.floor_le_height hh)

theorem center_le {h : ℝ} (hh : 0 < h) : S.center ≤ S.height h :=
  csInf_le ⟨S.floor,by rintro _ ⟨k,hk,rfl⟩;exact S.floor_le_height hk⟩ ⟨h,hh,rfl⟩

theorem tendsto_center : Tendsto S.height atTop (𝓝 S.center) := by
  refine tendsto_order.mpr ⟨fun a ha => ?_,fun b hb => ?_⟩
  · exact (eventually_gt_atTop 0).mono fun _ hh => ha.trans_le (S.center_le hh)
  obtain ⟨_,⟨t,ht,rfl⟩,ht'⟩ := exists_lt_of_csInf_lt (show (S.height '' Ioi 0).Nonempty from ⟨_,1,show (0:ℝ)<1 from zero_lt_one,rfl⟩) hb
  exact (eventually_ge_atTop t).mono fun _ hh => (S.mono ht hh).trans_lt ht'

end Spectrum

theorem log_sector_cost (a : ℝ) :
    Tendsto (fun p : ℕ => a * Real.log (p+1) / (p:ℝ)) atTop (𝓝 0) := by
  have ht : Tendsto (fun k : ℝ => Real.log k / k) atTop (𝓝 0) := by
    simpa only [Real.rpow_one] using (isLittleO_log_rpow_atTop (r := 1) zero_lt_one).tendsto_div_nhds_zero
  have he := ((ht.comp (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1:ℝ))))).const_mul a).mul
    ((tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add 1)
  simp only [mul_zero,zero_mul] at he
  refine he.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with p hp
  have hh : 0 < (p:ℝ) := Nat.cast_pos.mpr hp
  dsimp
  field_simp

end
end ZilberPink.Thermal
