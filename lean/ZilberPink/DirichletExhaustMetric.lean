import ZilberPink.DirichletExhaustDensity
import ZilberPink.YXCompact

/-!
# Equivariant interpolation of Hermitian metrics
-/

namespace ZilberPink.Energy.Dirichlet

open Filter Matrix Hermitian Set
open scoped Topology ComplexOrder MatrixOrder

noncomputable section

variable {r : ℕ} {A : Mat r}

private theorem map_smooth {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (L : E →L[ℝ] F) {g : ℂ → E} {z : ℂ}
    (h : ContDiffAt ℝ 1 g z) : ContDiffAt ℝ 1 (L ∘ g) z := L.contDiff.contDiffAt.comp z h

open scoped Matrix.Norms.Elementwise in
def FlatSmooth (g : ℂ → Mat r) (z : ℂ) : Prop := ContDiffAt ℝ 1 g z

open scoped Matrix.Norms.Frobenius in
theorem flatSmooth_iff (g : ℂ → Mat r) (z : ℂ) : FlatSmooth g z ↔ ContDiffAt ℝ 1 g z :=
  ⟨@map_smooth _ _ Matrix.normedAddCommGroup Matrix.normedSpace
      Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace (ContinuousLinearMap.id ℝ (Mat r)) g z,
    @map_smooth _ _ Matrix.frobeniusNormedAddCommGroup Matrix.frobeniusNormedSpace
      Matrix.normedAddCommGroup Matrix.normedSpace (ContinuousLinearMap.id ℝ (Mat r)) g z⟩

theorem clip_change (ha : IsUnit A.det) (s : ℝ) (H K : Mat r) :
    clip s (Aᴴ * H * A) (Aᴴ * K * A) = Aᴴ * clip s H K * A := by
  have ht : IsUnit Aᴴ.det := by simpa [det_conjTranspose] using ha
  have he : (Aᴴ * H * A)⁻¹ + s • (Aᴴ * K * A)⁻¹ =
      A⁻¹ * (H⁻¹ + s • K⁻¹) * Aᴴ⁻¹ := by
    simp only [Matrix.mul_inv_rev,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,mul_assoc]
  rw [clip,he,clip,Matrix.mul_inv_rev,Matrix.mul_inv_rev,nonsing_inv_nonsing_inv _ ha,
    nonsing_inv_nonsing_inv _ ht]
  simp only [mul_add,add_mul,mul_smul_comm,smul_mul_assoc,mul_assoc]

theorem blend_change (A : Mat r) (s : ℝ) (H K : Mat r) :
    blend s (Aᴴ * H * A) (Aᴴ * K * A) = Aᴴ * blend s H K * A := by
  simp only [blend,mul_add,add_mul,mul_smul_comm,smul_mul_assoc]

variable {F Ω : Type*} [Group F] [TopologicalSpace Ω]
    {X : FlatCover F Ω} {ρ : F →* Mat r} (H K : FlatMetric X ρ) {s : ℝ}

open scoped Matrix.Norms.Frobenius in
theorem local_smooth (p : Ω) : ContDiffAt ℝ 1 (H.localForm p) (X.z p) :=
  (flatSmooth_iff _ _).mp (H.smooth p)

def clipped (hs : 0 < s) : FlatMetric X ρ where
  value p := clip s (H.value p) (K.value p)
  pos p := clip_pos (H.pos p) (K.pos p) hs
  localForm p := clipField s (H.localForm p) (K.localForm p)
  smooth p := (flatSmooth_iff _ _).mpr
    (smoothClip (local_smooth H p) (local_smooth K p) (H.local_pos p) (K.local_pos p) hs)
  agrees p := by
    filter_upwards [H.agrees p,K.agrees p] with q h k
    exact congrArg₂ (clip s) h k
  equivariant a p := by rw [H.equivariant,K.equivariant,clip_change (unit_rep ρ a)]

def blended {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f) (ha : ∀ z, f z ∈ Icc 0 1) : FlatMetric X ρ where
  value p := blend (f (X.z p)) (H.value p) (K.value p)
  pos p := blend_pos (H.pos p) (K.pos p) (ha _)
  localForm p := blendField f (H.localForm p) (K.localForm p)
  smooth p := (flatSmooth_iff _ _).mpr (smoothBlend (local_smooth H p) (local_smooth K p) hf.contDiffAt)
  agrees p := by
    filter_upwards [H.agrees p,K.agrees p] with q h k
    exact congrArg₂ (blend (f (X.z q))) h k
  equivariant a p := by
    rw [show X.z (X.deck a p) = X.z p from congrArg Subtype.val (X.preserves a p)]
    rw [H.equivariant,K.equivariant,blend_change]

theorem density_eq_of_near {z : ℂ} (hz : z ∈ X.base)
    (he : ∀ᶠ w in 𝓝 z, ∀ p, X.z p = w → H.value p = K.value p) :
    H.baseDensity z = K.baseDensity z := by
  obtain ⟨p,hp⟩ := X.onto ⟨z,hz⟩
  have heq : X.z p = z := congrArg Subtype.val hp
  subst z
  rw [H.baseDensity_eq,K.baseDensity_eq]
  apply density_congr
  filter_upwards [X.open_z.image_mem_nhds ((H.agrees p).and (K.agrees p)),he] with t ht hw
  obtain ⟨q,⟨hh,hk⟩,rfl⟩ := ht
  exact hh.symm.trans ((hw _ rfl).trans hk)

theorem clipped_le (hs : 0 < s) {z : ℂ} (hz : z ∈ X.base) :
    (clipped H K hs).baseDensity z ≤ 4 * H.baseDensity z + 6 * K.baseDensity z := by
  obtain ⟨p,hp⟩ := X.onto ⟨z,hz⟩
  have heq : X.z p = z := congrArg Subtype.val hp
  subst z
  rw [FlatMetric.baseDensity_eq,H.baseDensity_eq,K.baseDensity_eq]
  exact density_clip_le (local_smooth H p) (local_smooth K p) (H.local_pos p) (K.local_pos p) hs

theorem clipped_tendsto {s : ℕ → ℝ} (hs : ∀ n, 0 < s n) (ht : Tendsto s atTop (𝓝 0))
    {z : ℂ} (hz : z ∈ X.base) :
    Tendsto (fun n => (clipped H K (hs n)).baseDensity z) atTop (𝓝 (H.baseDensity z)) := by
  obtain ⟨p,hp⟩ := X.onto ⟨z,hz⟩
  have heq : X.z p = z := congrArg Subtype.val hp
  subst z
  simp only [FlatMetric.baseDensity_eq]
  exact density_clip_tendsto (local_smooth H p) (local_smooth K p) (H.local_pos p) (K.local_pos p) hs ht

theorem blended_le {f : ℂ → ℝ} (hf : ContDiff ℝ 1 f) (ha : ∀ z, f z ∈ Icc 0 1)
    {d b : ℝ} (hd : d ∈ Ioc 0 1) (hb : 0 ≤ b)
    (hl : ∀ p, d • K.value p ≤ H.value p) (hu : ∀ p, H.value p ≤ b • K.value p)
    {z : ℂ} (hz : z ∈ X.base) :
    (blended H K hf ha).baseDensity z ≤ 4 * (H.baseDensity z + K.baseDensity z) +
      2 * blendCost r d b * ‖fderiv ℝ f z‖^2 := by
  obtain ⟨p,hp⟩ := X.onto ⟨z,hz⟩
  have heq : X.z p = z := congrArg Subtype.val hp
  subst z
  rw [FlatMetric.baseDensity_eq,H.baseDensity_eq,K.baseDensity_eq]
  apply density_blend_le (local_smooth H p) (local_smooth K p) (H.local_pos p) (K.local_pos p)
    hf.contDiffAt (ha _) hd hb
  · rw [H.local_eq,K.local_eq]
    exact hl p
  · rw [H.local_eq,K.local_eq]
    exact hu p

end
end ZilberPink.Energy.Dirichlet
