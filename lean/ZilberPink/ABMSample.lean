import ZilberPink.ABMGeneric
import ZilberPink.ABMDepth
import ZilberPink.ABNSector

/-!
# Height and rank at a separated sector sample

The transported frame of the sample need not be generic.
A reference frame of the correct orbit dimension has
polynomial height in the original scale.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Set Tensor
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n r : ℕ} {M : ProjectiveModel X n} (V : Variation M r) (hs : M.Smooth)
    {K : Type*} [TopologicalSpace K] [CompactSpace K] {k : ℕ} {x : X}

include hs

theorem sector_sample_of_depth (S : HolomorphicSector M x K k) (c : ℕ) :
    ∃ d : ℕ, 0 < d ∧ ∀ᶠ u : ℕ in atTop, ∀ (Z : Subvariety X) (y : X) (γ : Path (M.point y) (M.point x))
      (p : K) (z : Vec k), S.lift (p,z) = ⟨M.point y,.mk γ.symm⟩ → (∀ i, 1 ≤ (z i).im) →
      1+‖z‖ ≤ (u:ℝ)^c → y ∈ (Z : Set X) → V.intrinsicHeight Z ≤ u →
      ∃ (H : Mat r) (hH : Polarized V.weight V.label (V.Q x) H),
        pointBasisHeight V.weight V.label H ≤ u^d ∧
        Filtered.rank (parabolicSpace V.label H)
          (lieSpace (rational_pointGroup V.weight V.label H hH.basis)) = V.data.a Z ∧
        (V.transportedFrame γ).val ∈ orbitFrames V.label (realIdentityGroup (pointGroup V.weight V.label H)) H := by
  obtain ⟨C,N,h⟩ := V.sector_intrinsicHeight hs S
  refine ⟨c*N+2,by omega,?_⟩
  filter_upwards [eventually_ge_atTop C] with u hC Z y γ p z he hz hm hy hi
  obtain ⟨H,hH,hr,ho,v,hv,hg,e,he',hp,hle,_,hb⟩ := V.exists_transported_reference hs hy γ
  refine ⟨H,hH,?_,hr,ho⟩
  rw [hb]
  have hl := (h p z hz y γ he Z v hv hg e he' hp hle).1
  have hu' : (C:ℝ) * (1+‖z‖)^N * V.intrinsicHeight Z ≤ (u:ℝ)^(c*N+2) := by
    calc
      _ ≤ (u:ℝ) * ((u:ℝ)^c)^N * (u:ℝ) := by gcongr
      _ = _ := by rw [pow_add,pow_mul,pow_two]; ring
  exact_mod_cast hl.trans hu'

theorem sector_sample (S : HolomorphicSector M x K k) {R δ : ℝ} (hR : 0 ≤ R) (hd : 0 < δ) (c : ℕ) :
    ∃ d : ℕ, 0 < d ∧ ∀ᶠ u : ℕ in atTop, ∀ (Z : Subvariety X) (y : X) (γ : Path (M.point y) (M.point x))
      (p : K) (z : Vec k), S.lift (p,z) = ⟨M.point y,.mk γ.symm⟩ → (∀ i, 1 ≤ (z i).im) →
      M.SectorDecay u R δ y z → M.SeparatedTests Z u ((u:ℝ)^c) y → V.intrinsicHeight Z ≤ u →
      ∃ (H : Mat r) (hH : Polarized V.weight V.label (V.Q x) H),
        pointBasisHeight V.weight V.label H ≤ u^d ∧
        Filtered.rank (parabolicSpace V.label H)
          (lieSpace (rational_pointGroup V.weight V.label H hH.basis)) = V.data.a Z ∧
        (V.transportedFrame γ).val ∈ orbitFrames V.label (realIdentityGroup (pointGroup V.weight V.label H)) H := by
  obtain ⟨d,hd',h⟩ := V.sector_sample_of_depth hs S (c+1)
  obtain ⟨B,hB⟩ := exists_nat_ge ((1+R)*(1+1/δ))
  refine ⟨d,hd',?_⟩
  filter_upwards [h,eventually_ge_atTop B] with u hu hb Z y γ p z he hz ht hy hi
  exact hu _ _ γ _ _ he hz (hy.sector_power hR hd hz ht (hB.trans (Nat.cast_le.mpr hb))) hy.1 hi

end
end ZilberPink.Coordinates.Variation
