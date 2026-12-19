import ZilberPink.DirichletExhaustInfimum

/-!
# Metrics defined over a compact truncation

All laws concern points over the truncation. Local representatives
extend C¹ to neighborhoods of boundary points. The extensions
need only agree with the section on the truncation.
-/

namespace ZilberPink.Energy.Dirichlet

open Filter Matrix Hermitian Set MeasureTheory
open scoped Topology ComplexOrder Matrix.Norms.Frobenius
noncomputable section

variable {F Ω : Type*} [Group F] [TopologicalSpace Ω] {r : ℕ}
    (X : FlatCover F Ω) (ρ : F →* Mat r) (D : Set ℂ)

structure Trial where
  value : Ω → Mat r
  pos : ∀ p, X.z p ∈ D → (value p).PosDef
  localForm : Ω → ℂ → Mat r
  smooth : ∀ p, X.z p ∈ D → ContDiffAt ℝ 1 (localForm p) (X.z p)
  agrees : ∀ p, X.z p ∈ D → ∀ᶠ q in 𝓝 p, X.z q ∈ D → value q = localForm p (X.z q)
  equivariant : ∀ a p, X.z p ∈ D → value (X.deck a p) = (ρ a)ᴴ * value p * ρ a

variable {X ρ}

def restrict (K : FlatMetric X ρ) : Trial X ρ D where
  value := K.value
  pos p _ := K.pos p
  localForm := K.localForm
  smooth p _ := local_smooth K p
  agrees p _ := (K.agrees p).mono fun _ h _ => h
  equivariant a p _ := K.equivariant a p

namespace Trial

variable {D} (H : Trial X ρ D) (K : FlatMetric X ρ)

def Boundary : Prop := ∀ p, X.z p ∈ frontier D → H.value p = K.value p

def baseDensity (z : ℂ) : ℝ := by
  classical
  exact if h : ∃ p, X.z p = z then Hermitian.density (H.localForm h.choose) z else 0

def energy := ∫ z in D, H.baseDensity z

theorem local_eq (p : Ω) (hp : X.z p ∈ D) : H.localForm p (X.z p) = H.value p :=
  ((H.agrees p hp).self_of_nhds hp).symm

theorem local_pos (p : Ω) (hp : X.z p ∈ D) : (H.localForm p (X.z p)).PosDef :=
  (H.local_eq p hp).symm ▸ H.pos p hp

theorem baseDensity_nonneg (z : ℂ) (hz : z ∈ D) : 0 ≤ H.baseDensity z := by
  classical
  unfold baseDensity
  split
  · rename_i h
    apply Hermitian.density_nonneg
    simpa only [h.choose_spec] using H.local_pos h.choose (h.choose_spec.symm ▸ hz)
  · exact le_rfl

variable {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f) (ha : ∀ z, f z ∈ Icc 0 1) (ht : tsupport f ⊆ interior D)

private theorem near_zero {z : ℂ} (ht : tsupport f ⊆ interior D) (hz : z ∉ interior D) :
    f =ᶠ[𝓝 z] 0 := notMem_tsupport_iff_eventuallyEq.mp fun h => hz (ht h)

def extend (hf : ContDiff ℝ 1 f) (ha : ∀ z, f z ∈ Icc 0 1) (ht : tsupport f ⊆ interior D) : FlatMetric X ρ where
  value p := blend (f (X.z p)) (H.value p) (K.value p)
  pos p := by
    by_cases hp : X.z p ∈ interior D
    · exact blend_pos (H.pos p (interior_subset hp)) (K.pos p) (ha _)
    simpa [blend,(near_zero ht hp).eq_of_nhds] using K.pos p
  localForm p := blendField f (H.localForm p) (K.localForm p)
  smooth p := by
    apply (flatSmooth_iff _ _).mpr
    by_cases hp : X.z p ∈ interior D
    · exact smoothBlend (H.smooth p (interior_subset hp)) (local_smooth K p) hf.contDiffAt
    apply (local_smooth K p).congr_of_eventuallyEq
    filter_upwards [near_zero ht hp] with w hw
    simp [blendField,blend,hw]
  agrees p := by
    have hcont : Continuous X.z := continuous_subtype_val.comp X.cover.continuous
    by_cases hp : X.z p ∈ interior D
    · filter_upwards [H.agrees p (interior_subset hp),K.agrees p,
        hcont.continuousAt.eventually (mem_interior_iff_mem_nhds.mp hp)] with q hh hk hq
      exact congrArg₂ (blend (f (X.z q))) (hh hq) hk
    filter_upwards [K.agrees p,hcont.continuousAt.eventually (near_zero ht hp)] with q hk hq
    simpa [blendField,blend,hq] using hk
  equivariant a p := by
    rw [show X.z (X.deck a p) = X.z p from congrArg Subtype.val (X.preserves a p)]
    by_cases hp : X.z p ∈ interior D
    · rw [H.equivariant a p (interior_subset hp),K.equivariant,blend_change]
    simpa [blend,(near_zero ht hp).eq_of_nhds] using K.equivariant a p

theorem extend_outside : AgreesOutside (H.extend K hf ha ht) K (tsupport f) := by
  intro p hp
  change blend (f (X.z p)) _ _ = _
  simp [blend,image_eq_zero_of_notMem_tsupport hp]

theorem extend_density {z : ℂ} (hz : z ∈ X.base) (he : f =ᶠ[𝓝 z] fun _ => 1) :
    (H.extend K hf ha ht).baseDensity z = H.baseDensity z := by
  classical
  have h : ∃ p, X.z p = z := by
    obtain ⟨p,hp⟩ := X.onto ⟨z,hz⟩
    exact ⟨p,congrArg Subtype.val hp⟩
  rw [FlatMetric.baseDensity,baseDensity,dif_pos h,dif_pos h]
  apply Hermitian.density_congr
  filter_upwards [he] with w hw
  change blend (f w) _ _ = _
  simp [blend,hw]

end Trial

theorem energy_restrict (K : FlatMetric X ρ) : (restrict D K).energy = K.total D := rfl

end
end ZilberPink.Energy.Dirichlet
