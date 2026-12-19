import ZilberPink.ABMSample
import ZilberPink.LogarithmicJetScale

/-!
# Hodge bit lengths in sectors of polynomial depth

Transported reference vectors may exceed the whole
precision scale. Their logarithmic sizes still suffice
for the polynomial tests.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Precision Separation Tensor MvPolynomial Module
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r)


variable {K : Type} [TopologicalSpace K] [CompactSpace K] {j : ℕ} {x : X}

theorem sector_sample_in_bits (hs : M.Smooth) (S : HolomorphicSector M x K j) (m : ℕ) :
    ∃ d : ℕ, ∀ᶠ u : ℕ in atTop, ∀ (Z : Subvariety X) (y : X) (γ : Path (M.point y) (M.point x))
      (p : K) (z : Vec j), S.lift (p,z) = ⟨M.point y,.mk γ.symm⟩ → (∀ i, 1 ≤ (z i).im) →
      1+‖z‖ ≤ (u:ℝ)^m → y ∈ (Z : Set X) → V.bandScale Z ≤ u →
      ∃ (H : Mat r) (hH : Polarized V.weight V.label (V.Q x) H),
        pointBasisHeight V.weight V.label H ≤ 2^(bandBits u * d) ∧
        Filtered.rank (parabolicSpace V.label H)
          (lieSpace (rational_pointGroup V.weight V.label H hH.basis)) = V.data.a Z ∧
        (V.transportedFrame γ).val ∈ orbitFrames V.label (realIdentityGroup (pointGroup V.weight V.label H)) H := by
  obtain ⟨C,N,h⟩ := V.sector_intrinsicHeight hs S
  refine ⟨m*N+1,?_⟩
  filter_upwards [eventually_ge_atTop C] with u hC Z y γ p z he hz hm hy hi
  obtain ⟨H,hH,hr,ho,v,hv,hg,e,he',hp,hle,_,hb⟩ := V.exists_transported_reference hs hy γ
  refine ⟨H,hH,?_,hr,ho⟩
  rw [hb]
  have hl := (h p z hz y γ he Z v hv hg e he' hp hle).1
  have hh : C*V.intrinsicHeight Z ≤ 2^bandBits u := mul_le_bandBits hi hC
  have hu : u ≤ 2^bandBits u := by
    have h' : u*V.intrinsicHeight Z ≤ 2^bandBits u := mul_le_bandBits hi le_rfl
    exact (Nat.le_mul_of_pos_right _ (Nat.zero_lt_two.trans_le (V.two_le_intrinsicHeight Z))).trans h'
  have hh' : (C:ℝ)*V.intrinsicHeight Z ≤ (2:ℝ)^bandBits u := by exact_mod_cast hh
  have hu' : (u:ℝ) ≤ (2:ℝ)^bandBits u := by exact_mod_cast hu
  have ht : (C:ℝ)*(1+‖z‖)^N*V.intrinsicHeight Z ≤ (2:ℝ)^(bandBits u * (m*N+1)) := by
    rw [pow_mul,pow_succ,pow_mul,mul_comm (C:ℝ),mul_assoc]
    apply mul_le_mul _ hh' (by positivity) (by positivity)
    exact pow_le_pow_left₀ (by positivity) (hm.trans (pow_le_pow_left₀ (by positivity) hu' _)) _
  exact_mod_cast hl.trans ht

end
end ZilberPink.Coordinates.Variation
