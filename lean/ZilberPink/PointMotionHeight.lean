import ZilberPink.SectorJetDepth

/-!
# Height of a reference at a point with a controlled Weil metric
-/

namespace ZilberPink.Coordinates.Variation

open Filter Precision Separation Tensor MvPolynomial Module
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r)


theorem metric_sample_of_bits (hs : M.Smooth) (x : X) (m : ℕ) :
    ∃ C d : ℕ, ∀ (u b : ℕ), ∀ (Z : Subvariety X) (y : X) (γ : Path (M.point y) (M.point x)),
      1 ≤ u → (∀ i, (weilForm V.weight V.label (V.Q x) (V.transportedFrame γ).val i i).re ≤ (u:ℝ)^m) →
      y ∈ (Z : Set X) → C * V.intrinsicHeight Z ≤ 2^b →
      ∃ (H : Mat r) (hH : Polarized V.weight V.label (V.Q x) H),
        pointBasisHeight V.weight V.label H ≤ 2^(bandBits u * d + b) ∧
        Filtered.rank (parabolicSpace V.label H)
          (lieSpace (rational_pointGroup V.weight V.label H hH.basis)) = V.data.a Z ∧
        (V.transportedFrame γ).val ∈ orbitFrames V.label (realIdentityGroup (pointGroup V.weight V.label H)) H := by
  obtain ⟨C,N,h⟩ := V.polynomial_intrinsicHeight_real hs x
  refine ⟨C,m*N,?_⟩
  intro u b Z y γ hu hm hy hh
  obtain ⟨H,hH,hr,ho,v,hv,hg,e,he',hp,hle,_,hb⟩ := V.exists_transported_reference hs hy γ
  refine ⟨H,hH,?_,hr,ho⟩
  rw [hb]
  have hu' : 1 ≤ (u:ℝ)^m := one_le_pow₀ (by exact_mod_cast hu)
  have hl := (h _ _ (V.polarized_transportedFrame γ) hu' hm Z v hv hg e he' hp hle).1
  have hu : u ≤ 2^bandBits u :=
    (Nat.lt_pow_succ_log_self one_lt_two u).le.trans (Nat.pow_le_pow_right (by decide) (by unfold bandBits; omega))
  have hh' : (C:ℝ)*V.intrinsicHeight Z ≤ (2:ℝ)^b := by exact_mod_cast hh
  have hu' : (u:ℝ) ≤ (2:ℝ)^bandBits u := by exact_mod_cast hu
  have ht : (C:ℝ)*((u:ℝ)^m)^N*V.intrinsicHeight Z ≤ (2:ℝ)^(bandBits u * (m*N)+b) := by
    rw [pow_add,pow_mul,pow_mul,mul_comm (C:ℝ),mul_assoc]
    apply mul_le_mul _ hh' (by positivity) (by positivity)
    exact pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) hu' _) _
  exact_mod_cast hl.trans ht

end
end ZilberPink.Coordinates.Variation

namespace ZilberPink.Precision

open Filter

theorem moderate_scale_power {l : Filter ℕ} {u : ℕ → ℕ} {g : ℝ} (hu : 0 ≤ g ∧ Tendsto u l atTop) (m : ℕ) :
    Moderate l u g (fun a => (↑((u a:ℝ)^m):ℂ)) := by
  have h : Moderate l u g (fun a => (u a:ℂ)) := by
    apply ((moderate_const hu 2).pow_subpower hu (subpower_bandBits hu.2)).of_norm_le
    refine .of_forall fun a => ?_
    have he : u a ≤ 2^bandBits (u a) :=
      (Nat.lt_pow_succ_log_self one_lt_two _).le.trans (Nat.pow_le_pow_right (by decide) (by unfold bandBits; omega))
    rw [Complex.norm_natCast,norm_pow,show ‖(2:ℂ)‖ = 2 by norm_num,Function.comp_apply]
    exact_mod_cast he
  simpa only [Complex.ofReal_pow,Complex.ofReal_natCast] using h.pow hu m

end ZilberPink.Precision
