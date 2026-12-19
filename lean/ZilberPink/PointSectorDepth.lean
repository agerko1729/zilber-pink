import ZilberPink.SectorJetDepth

/-!
# Transporting a separate bit bound through a sector

The depth of the sector and the size of the
generic Hodge basis can be controlled separately.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Precision Separation Tensor MvPolynomial Module
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r)


variable {K : Type} [TopologicalSpace K] [CompactSpace K] {j : ℕ} {x : X}

theorem sector_sample_of_bits (hs : M.Smooth) (S : HolomorphicSector M x K j) (m : ℕ) :
    ∃ C d : ℕ, ∀ (u b : ℕ), ∀ (Z : Subvariety X) (y : X) (γ : Path (M.point y) (M.point x))
      (p : K) (z : Vec j), S.lift (p,z) = ⟨M.point y,.mk γ.symm⟩ → (∀ i, 1 ≤ (z i).im) →
      1+‖z‖ ≤ (u:ℝ)^m → y ∈ (Z : Set X) → C * V.intrinsicHeight Z ≤ 2^b →
      ∃ (H : Mat r) (hH : Polarized V.weight V.label (V.Q x) H),
        pointBasisHeight V.weight V.label H ≤ 2^(bandBits u * d + b) ∧
        Filtered.rank (parabolicSpace V.label H)
          (lieSpace (rational_pointGroup V.weight V.label H hH.basis)) = V.data.a Z ∧
        (V.transportedFrame γ).val ∈ orbitFrames V.label (realIdentityGroup (pointGroup V.weight V.label H)) H := by
  obtain ⟨C,N,h⟩ := V.sector_intrinsicHeight hs S
  refine ⟨C,m*N,?_⟩
  intro u b Z y γ p z he hz hm hy hh
  obtain ⟨H,hH,hr,ho,v,hv,hg,e,he',hp,hle,_,hb⟩ := V.exists_transported_reference hs hy γ
  refine ⟨H,hH,?_,hr,ho⟩
  rw [hb]
  have hl := (h p z hz y γ he Z v hv hg e he' hp hle).1
  have hu : u ≤ 2^bandBits u :=
    (Nat.lt_pow_succ_log_self one_lt_two u).le.trans (Nat.pow_le_pow_right (by decide) (by unfold bandBits; omega))
  have hh' : (C:ℝ)*V.intrinsicHeight Z ≤ (2:ℝ)^b := by exact_mod_cast hh
  have hu' : (u:ℝ) ≤ (2:ℝ)^bandBits u := by exact_mod_cast hu
  have ht : (C:ℝ)*(1+‖z‖)^N*V.intrinsicHeight Z ≤ (2:ℝ)^(bandBits u * (m*N)+b) := by
    rw [pow_add,pow_mul,pow_mul,mul_comm (C:ℝ),mul_assoc]
    apply mul_le_mul _ hh' (by positivity) (by positivity)
    exact pow_le_pow_left₀ (by positivity) (hm.trans (pow_le_pow_left₀ (by positivity) hu' _)) _
  exact_mod_cast hl.trans ht

end
end ZilberPink.Coordinates.Variation
