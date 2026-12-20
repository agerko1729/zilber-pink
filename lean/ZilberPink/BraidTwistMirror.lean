import ZilberPink.BraidTwistCrossings

/-! The reflected loop has the same monodromy as the small loop and stays outside the unit disk. -/

namespace ZilberPink.BraidTwist

open Set Function Matrix Coordinates Module
noncomputable section

open AffineLine PathCover Energy.Characters Legendre Filter unitInterval
open scoped Topology

def bridgeAt (t : I) : ℝ := 1+t.val/2

theorem bridge_range (t : I) : 1 ≤ bridgeAt t ∧ bridgeAt t ≤ 3/2 := by
  unfold bridgeAt
  constructor <;> linarith only [t.property.1,t.property.2]

theorem bridge_right (t : I) : 1 < (param (bridgeAt t)).re := by
  have hp := mul_nonneg (sub_nonneg.mpr (bridge_range t).1) (sub_nonneg.mpr (bridge_range t).2)
  norm_num [param,Complex.mul_re,Complex.div_re,Complex.normSq_apply]
  nlinarith only [hp]

def bridge : Path base (mirror base) where
  toFun t := ⟨bridgeAt t,(off _).mpr (by
    have hh := bridge_right t
    simp only [twice,Finset.mem_insert,Finset.mem_singleton,not_or]
    exact ⟨fun h => by rw [h] at hh; norm_num at hh,fun h => by rw [h] at hh; norm_num at hh⟩)⟩
  continuous_toFun := (show Continuous (fun t => (bridgeAt t:ℂ)) by unfold bridgeAt;fun_prop).subtype_mk _
  source' := Subtype.ext (by norm_num [bridgeAt,base])
  target' := Subtype.ext (by change (bridgeAt 1:ℂ) = 5/2-1;norm_num [bridgeAt])

def outer := (bridge.trans ((circle true).map mirror.continuous)).trans bridge.symm

theorem travel_bridge (x y : Surface) (γ : Path x y) (hγ : ∀ t, 1 < (param (γ t).val).re) : travel γ = 1 := by
  have hx := hγ 0
  have hy := hγ 1
  rw [γ.source] at hx
  rw [γ.target] at hy
  have ht (z : Surface) (hz : 1 < (param z.val).re) : tag z = .right := by
    rw [tag,Patch.pick,if_neg (not_lt_of_ge (zero_lt_one.trans hz).le),if_pos hz]
  have hk : ∀ t, param (γ t).val ∈ (tag x).region := by
    rw [ht x hx]
    exact fun t => .inl (hγ t)
  rw [travel_segment γ x hk]
  simp only [change,ht x hx,ht y hy,Patch.transition,mul_inv_cancel,inv_one,one_mul,map_one]

theorem travel_outer : travel outer = up h := by
  rw [outer,travel_trans,travel_trans,travel_bridge _ _ bridge bridge_right,
    travel_bridge _ _ bridge.symm (fun _ => bridge_right _),travel_mirror,one_mul,mul_one]

theorem outer_far (t : I) : 1 ≤ ‖(outer t).val‖ := by
  have h₁ (s : I) : 1 ≤ ‖(bridge s).val‖ := by
    change 1 ≤ ‖(bridgeAt s:ℂ)‖
    exact (bridge_range s).1.trans (by simpa only [Complex.ofReal_re] using Complex.re_le_norm (bridgeAt s:ℂ))
  have h₂ (s : I) : 1 ≤ ‖(mirror (circle true s)).val‖ := by
    change 1 ≤ ‖5/2 - arc true s.val‖
    have hh := norm_sub_norm_le (5/2:ℂ) (arc true s.val)
    norm_num at hh
    linarith only [hh,arc_norm true s.val]
  have he := mem_range_self (f:=outer) t
  change outer t ∈ range ((bridge.trans ((circle true).map mirror.continuous)).trans bridge.symm) at he
  rw [Path.trans_range,Path.trans_range] at he
  rcases he with (⟨s,hs⟩|⟨s,hs⟩)|⟨s,hs⟩
  · rw [←hs]; exact h₁ s
  · rw [←hs]; exact h₂ s
  rw [←hs]; exact h₁ _

end
end ZilberPink.BraidTwist
