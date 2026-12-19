import ZilberPink.ScottPowers
import ZilberPink.ScottAction
import ZilberPink.InertiaProfinite

/-!
# Limits of conjugated powers in compact groups
-/

namespace ZilberPink.Scott

open Set

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [CompactSpace G] {a b : G}

theorem conj_of_closure (h : b ∈ closure {u : G | ∃ (k : ℕ) (v : G), u = v*a^k*v⁻¹}) :
    ∃ v w : G, w ∈ closure (range fun k : ℕ => a^k) ∧ b = v*w*v⁻¹ := by
  let C := closure (range fun k : ℕ => a^k)
  let f := fun t : G × G => t.1*t.2*t.1⁻¹
  have hc : IsClosed (f '' (univ ×ˢ C)) :=
    ((isCompact_univ.prod isClosed_closure.isCompact).image
      ((continuous_fst.mul continuous_snd).mul continuous_fst.inv)).isClosed
  have hb : b ∈ f '' (univ ×ˢ C) := by
    refine closure_minimal ?_ hc h
    rintro _ ⟨k,v,rfl⟩
    exact ⟨(v,a^k),⟨mem_univ _,subset_closure (mem_range_self k)⟩,rfl⟩
  obtain ⟨⟨v,w⟩,⟨_,hw⟩,he⟩ := hb
  exact ⟨v,w,hw,he.symm⟩

variable {K : Type} [Field K] [TopologicalSpace K] [IsTopologicalRing K] [T2Space K] {r m : ℕ}

theorem power_and_codim (ρ : G →* Mat K r) (hρ : Continuous ρ)
    (h : b ∈ closure {u : G | ∃ (k : ℕ) (v : G), u = v*a^k*v⁻¹})
    (ha : (ρ a ^ m-1)^r = 0) :
    (ρ b ^ m-1)^r = 0 ∧ codim (ρ b) ≤ codim (ρ a) := by
  obtain ⟨v,w,hw,rfl⟩ := conj_of_closure h
  constructor
  · apply conjugation ρ
    refine closure_minimal ?_ (isClosed_eq (((hρ.pow m).sub continuous_const).pow r) continuous_const) hw
    rintro _ ⟨k,rfl⟩
    change (ρ (a^k) ^ m-1)^r = 0
    rw [map_pow]
    exact powers ha k
  refine (codim_conj ρ v w).trans (codim_mono fun X hX => ?_)
  refine closure_minimal ?_ (isClosed_eq (hρ.matrix_mul continuous_const) (continuous_const.matrix_mul hρ)) hw
  rintro _ ⟨k,rfl⟩
  change ρ (a^k) * X = X * ρ (a^k)
  rw [map_pow]
  exact (Commute.pow_left hX k).eq

end ZilberPink.Scott
