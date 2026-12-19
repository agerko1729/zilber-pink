import ZilberPink.TransvectionLoops
import ZilberPink.TransvectionCurve
import ZilberPink.EALow
import ZilberPink.PeriodOrderRepresentation

/-!
# Positive period dimension forced by a unipotent loop
-/

namespace ZilberPink.Coordinates.Variation

open Function Set
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r s : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {W : Variation M s} {x : X}

theorem HasUnipotentLoop.positive_period (h : V.HasUnipotentLoop W x) (hs : M.Smooth) :
    0 < V.data.p (whole X) := by
  have hp : 0 ≤ V.data.p (whole X) := Int.natCast_nonneg _
  refine lt_of_le_of_ne hp fun he => ?_
  obtain ⟨g,_,hg,hN⟩ := h
  let ρ := V.piMatrices (M.point x)
  let N := ρ g - 1
  have hn : N ≠ 0 := sub_ne_zero.mpr hg
  have hi : Injective (fun k : ℕ => ρ (g^k)) := by
    intro a b hab
    change ρ (g^a) = ρ (g^b) at hab
    rw [map_pow,map_pow,show ρ g = 1+N by simp [N],squareZero_pow hN,squareZero_pow hN] at hab
    exact Nat.cast_injective ((smul_left_injective ℂ hn) (add_left_cancel hab))
  apply infinite_range_of_injective hi
  apply ((V.finite_monodromy_of_period_zero hs he.symm x).image RationalChange.l).subset
  rintro _ ⟨k,rfl⟩
  obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective (g^k).toPath
  change FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ) = g^k at hγ
  refine ⟨V.transportChange γ,⟨γ,rfl⟩,?_⟩
  change (V.transportChange γ).l = ρ (g^k)
  rw [← hγ]
  rfl

theorem HasUnipotentLoop.one_domain (h : V.HasUnipotentLoop W x) (hs : M.Smooth) (hr : r ≤ 3) :
    V.data.a (whole X) = 1 := by
  have hp := (h.positive_period hs).trans_le (V.period_le_domain _)
  have ha := V.domain_le_one_low_rank hr (whole X)
  omega

theorem HasUnipotentLoop.curve_period (h : V.HasUnipotentLoop W x) (hw : V.weight = W.weight)
    (hs : M.Smooth) (hd : sdim (whole X) ≤ 1) : (V.directSum W hw).data.p (whole X) = 1 := by
  have hp := (h.positive_period hs).trans_le ((V.directSum_quotient_left W hw).representation.period_le hs _)
  have hu := ((V.directSum W hw).period_le_sdim _).trans hd
  omega

end
end ZilberPink.Coordinates.Variation
