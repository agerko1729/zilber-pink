import ZilberPink.PeriodCodeImage

/-!
# Algebraic recovery of every period dimension from a single piecewise regular map
-/

namespace ZilberPink.Coordinates

open Function Set Filter
open scoped Topology
noncomputable section

namespace Variation.PeriodCode

variable {A : ModelObj} {r : ℕ} {V : Variation A.M r} {z : A.X} {Γ : Subgroup (RationalChange r)}
  {hg : V.monodromyGroup z ≤ Γ} (D : V.PeriodCode hg) (hl : V.DomainLevel A.smooth z Γ)
  (Y : Subvariety A.X)

def dimensions : Set ℤ := sdim '' inside (closure (D.code '' (Y : Set A.X)))

include hl in
theorem greatest : IsGreatest (D.dimensions Y) (V.data.p Y) := by
  classical
  refine ⟨⟨D.target Y,D.target_subset Y,D.target_dim hl Y⟩,?_⟩
  rintro _ ⟨B,hB,rfl⟩
  obtain ⟨S,hS,hle,he⟩ := D.finite_cover Y
  let f := fun Z => (D.target Z : Set (Ambient.Space D.d))
  have hf := hS.image f
  have hsub : (B : Set _) ⊆ ⋃₀ (hf.toFinset : Set (Set (Ambient.Space D.d))) := by
    rw [hf.coe_toFinset,sUnion_image,← he]
    exact hB
  have hc (C) (hC : C ∈ hf.toFinset) : IsClosed C := by
    obtain ⟨Z,_,rfl⟩ := hf.mem_toFinset.mp hC
    exact (D.target Z).isClosed
  obtain ⟨C,hC,hBC⟩ := isIrreducible_iff_sUnion_isClosed.mp B.isIrreducible hf.toFinset hc hsub
  obtain ⟨Z,hZ,rfl⟩ := hf.mem_toFinset.mp hC
  have h₁ := Order.height_mono (show B ≤ D.target Z from hBC)
  have h₂ := ((Ambient.model D.d).height_lt_top (D.target Z)).ne
  have h₃ := ((Ambient.model D.d).height_lt_top B).ne
  have hdim : sdim B ≤ sdim (D.target Z) := by
    apply Int.ofNat_le.mpr
    apply Nat.cast_le (α := ℕ∞) |>.mp
    rwa [ENat.coe_toNat h₂,ENat.coe_toNat h₃]
  rw [D.target_dim hl Z] at hdim
  exact hdim.trans (V.period_mono (hle _ hZ))

end Variation.PeriodCode
end
end ZilberPink.Coordinates
