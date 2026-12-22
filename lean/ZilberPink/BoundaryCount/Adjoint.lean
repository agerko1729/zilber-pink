import ZilberPink.ACUTransverse
import ZilberPink.EAParabolic
import ZilberPink.HiggsGermMarking

/-!
# Simultaneous logarithmic lifts in the endomorphism spaces

Taking endomorphisms carries the nilpotent logarithm to the
commutator operator, on the same ramified disk and with the
same sign convention.
-/

namespace ZilberPink.Coordinates.EndHodge

open Matrix NormedSpace HodgeMinors
open scoped Matrix.Norms.Frobenius
noncomputable section
variable {r : ℕ} {N : Mat r}

private theorem pair_pow (A B : Mat r) (n : ℕ) :
    pair A B ^ n = pair (A ^ n) (B ^ n) := by
  induction n with
  | zero => simp [pair_one]
  | succ n h => rw [pow_succ,h,pair_mul,pow_succ A,pow_succ' B]

private theorem commute_pair (A B : Mat r) : Commute (pair A 1) (pair 1 B) := by
  change pair A 1 * pair 1 B = pair 1 B * pair A 1
  simp only [pair_mul,mul_one,one_mul]

private theorem ad_add (N : Mat r) : ad N = pair N 1 + pair 1 (-N) := by
  have h : pair 1 (-N) = -pair 1 N := map_neg (pairLinear 1) N
  rw [ad,sub_eq_add_neg,h]

theorem nilpotent_ad (hN : IsNilpotent N) : IsNilpotent (ad N) := by
  rw [ad_add]
  apply (commute_pair _ _).isNilpotent_add
  · obtain ⟨n,hn⟩ := hN
    refine ⟨n,?_⟩
    rw [pair_pow,hn,one_pow]
    exact map_zero (pairLinear.flip 1)
  · obtain ⟨n,hn⟩ := hN.neg
    refine ⟨n,?_⟩
    rw [pair_pow,hn,one_pow]
    exact map_zero (pairLinear 1)

private theorem phase_sum {n : ℕ} (h : N^n = 0) (z : ℂ) :
    phase N z = ∑ i ∈ Finset.range n, (i.factorial:ℂ)⁻¹ • (z^i • N^i) := by
  rw [phase,exp_eq_tsum ℂ]
  simp only [smul_pow]
  apply tsum_eq_sum
  intro i hi
  rw [pow_eq_zero_of_le (le_of_not_gt (mt Finset.mem_range.mpr hi)) h,smul_zero,smul_zero]

private theorem phase_linear {s : ℕ} (hN : IsNilpotent N) (L : Mat r →ₗ[ℂ] Mat s)
    (hL : ∀ n, (L N)^n = L (N^n)) (z : ℂ) : phase (L N) z = L (phase N z) := by
  obtain ⟨n,hn⟩ := hN
  have h : (L N)^n = 0 := by rw [hL,hn,map_zero]
  simp only [phase_sum h,phase_sum hn,map_sum,map_smul,hL]

theorem phase_ad (hN : IsNilpotent N) (z : ℂ) :
    phase (ad N) z = action (phase N z) := by
  have h₁ : phase (pair N 1) z = pair (phase N z) 1 :=
    phase_linear hN (pairLinear.flip 1) (fun n => by change pair N 1 ^ n = pair (N^n) 1;rw [pair_pow,one_pow]) z
  have h₂ : phase (pair 1 (-N)) z = pair 1 (phase (-N) z) :=
    phase_linear hN.neg (pairLinear 1) (fun n => by change pair 1 (-N) ^ n = pair 1 ((-N)^n);rw [pair_pow,one_pow]) z
  have hi : (phase N z)⁻¹ = phase (-N) z := by
    apply Matrix.inv_eq_left_inv
    rw [show phase (-N) z = phase N (-z) by simp [phase],phase_neg_mul]
  have he : phase (ad N) z = phase (pair N 1) z * phase (pair 1 (-N)) z := by
    unfold phase
    rw [ad_add,smul_add,Matrix.exp_add_of_commute _ _ (((commute_pair N (-N)).smul_left z).smul_right z)]
  rw [he,h₁,h₂,pair_mul,mul_one,mul_one,action,hi]

theorem rational_ad (h : ∀ σ : ℂ ≃+* ℂ, σ.mapMatrix N = N) :
    ∀ σ : ℂ ≃+* ℂ, σ.mapMatrix (ad N) = ad N := by
  intro σ
  rw [ad,map_sub]
  have h₁ : (1 : Mat r).map σ.toRingHom = 1 := map_one σ.mapMatrix
  have hN : N.map σ.toRingHom = N := h σ
  change (pair N 1).map σ.toRingHom - (pair 1 N).map σ.toRingHom = _
  rw [pair_map,pair_map,h₁,hN]

end
end ZilberPink.Coordinates.EndHodge

namespace ZilberPink.Coordinates.WeightEstimate

open Matrix NormedSpace HodgeMinors Filter Set EndHodge
open scoped Topology Matrix.Norms.Elementwise
noncomputable section
variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}
    {H F : ℂ → Mat r} {N : Mat r}

structure FramedShift (w : ℤ) (a : Fin r → ℤ) (Q : Matrix (Fin r) (Fin r) ℚ)
    (H : ℂ → Mat r) (N : Mat r) (F : ℂ → Mat r) : Prop where
  shift : Shift w a Q H (exp N)
  nilp : IsNilpotent N
  rational : ∀ σ : ℂ ≃+* ℂ, σ.mapMatrix N = N
  analytic : AnalyticAt ℂ F 0
  det : (F 0).det ≠ 0
  branches : ∀ᶠ t in 𝓝[≠] (0:ℂ), ∀ z, Complex.exp (turn*z) = t →
    ∀ j, step a (phase N z * F t) j = step a (H z) j
  lowers : ∀ j, MapsTo N.mulVec (step a (F 0) j) (step a (F 0) (j-1))

theorem FramedShift.endomorphisms (h : FramedShift w a Q H N F) :
    FramedShift 0 (EndHodge.label a) (form Q) (action ∘ H) (ad N) (action ∘ F) := by
  have he : exp (ad N) = action (exp N) := by simpa [phase] using phase_ad h.nilp 1
  have hQ := (h.shift.horizontal Complex.I (by simp)).1.nondegenerate
  have hn : (exp N).det ≠ 0 := by simpa [phase] using phase_det N 1
  have hs : Shift 0 (EndHodge.label a) (form Q) (action ∘ H) (exp (ad N)) := by
    rw [he]
    refine ⟨HiggsGerm.horizontal_end h.shift.horizontal,?_,?_,pairing_transport hQ hQ h.shift.isometry⟩
    · intro z hz
      simp only [Function.comp_apply,h.shift.shift z hz,action_mul]
    rw [←action_map_hom _ hn,h.shift.real]
  refine ⟨hs,nilpotent_ad h.nilp,rational_ad h.rational,(analytic_action_at h.det).comp h.analytic,
    action_det_ne h.det,?_,?_⟩
  · have hd : ∀ᶠ t in 𝓝 0, (F t).det ≠ 0 :=
      h.analytic.continuousAt.eventually (continuous_id.matrix_det.continuousAt.eventually_ne h.det)
    filter_upwards [h.branches,hd.filter_mono nhdsWithin_le_nhds,eventually_disk] with t ht hd hv z hz j
    have hu : 0 < z.im := by
      have hh := hv.2
      rw [←hz,Complex.norm_exp,Real.exp_lt_one_iff] at hh
      simp [turn,Complex.mul_re,Complex.mul_im] at hh
      nlinarith only [hh,Real.pi_pos]
    simp only [Function.comp_apply,phase_ad h.nilp,←action_mul]
    exact step_eq (by rw [det_mul];exact mul_ne_zero (phase_det _ _) hd)
      (h.shift.horizontal z hu).1.basis (ht z hz) j
  have hl : N ∈ endFiltration a (F 0) (-1) := h.lowers
  exact (ad_mem_endFiltration_iff h.det (-1) (by decide) N).mpr hl

end
end ZilberPink.Coordinates.WeightEstimate

namespace ZilberPink.Coordinates.Variation.LogDisk

variable {X : Type} [TopologicalSpace X] {n d : ℕ} {M : ProjectiveModel X n} {V : Variation M d}
    {p : ℂ} {r : ℝ} {f : ℂ → X} {x : X} {T : RationalChange d} {D : V.LogDisk p r f x T}
    {H : ℂ → Mat d}

theorem Lift.framed (h : D.Lift H) : WeightEstimate.FramedShift V.weight V.label (V.Q x) H D.N D.A :=
  ⟨h.shift,D.nilp,D.rational,D.analytic,D.det,h.branches,h.lowers⟩

end ZilberPink.Coordinates.Variation.LogDisk
