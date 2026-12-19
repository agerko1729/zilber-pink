import ZilberPink.ACAWitness

/-!
# A norm bound from anisotropy of the limiting kernel

Linear equations on the marked tensors may be rescaled before
taking their limit. If there is no real isotropic direction in
the limiting kernel, the fixed self-pairing controls the norm.
-/

namespace ZilberPink.Coordinates

open Filter Set Tensor
open scoped Topology

variable {r m k : ℕ} {J : Type} [Fintype J]

namespace Tensor

def AnisotropicKernel (Q : Matrix (Fin r) (Fin r) ℚ) (B : Matrix J (Word r m k) ℂ) : Prop :=
  ∀ u : Word r m k → ℂ, star u = u → B.mulVec u = 0 → pair m k Q u u = 0 → u = 0

theorem AnisotropicKernel.lower {Q : Matrix (Fin r) (Fin r) ℚ} {B : Matrix J (Word r m k) ℂ}
    (h : AnisotropicKernel Q B) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ A in 𝓝 B, ∀ u, star u = u → A.mulVec u = 0 → ‖u‖^2 * ε ≤ ‖pair m k Q u u‖ := by
  let U := Metric.sphere (0 : Word r m k → ℂ) 1 ∩ {u | star u = u}
  have hu : IsCompact U := (isCompact_sphere _ _).inter_right (isClosed_eq continuous_id.star continuous_id)
  let q := fun (A : Matrix J (Word r m k) ℂ) u => ‖pair m k Q u u‖ + ‖A.mulVec u‖
  have hc : Continuous (Function.uncurry q) :=
    (continuous_snd.dotProduct (continuous_const.matrix_mulVec continuous_snd)).norm.add
      (continuous_fst.matrix_mulVec continuous_snd).norm
  have hB : Continuous (q B) := hc.comp (continuous_const.prodMk continuous_id)
  have hp (u : Word r m k → ℂ) (hv : u ∈ U) : 0 < q B u := by
    by_cases he : B.mulVec u = 0
    · have hn : pair m k Q u u ≠ 0 := by
        intro hz
        rw [h u hv.2 he hz] at hv
        simpa [U] using hv.1
      exact add_pos_of_pos_of_nonneg (norm_pos_iff.mpr hn) (norm_nonneg _)
    exact add_pos_of_nonneg_of_pos (norm_nonneg _) (norm_pos_iff.mpr he)
  obtain ⟨a,ha,hlo⟩ := hu.exists_forall_le' hB.continuousOn hp
  obtain ⟨ε,hε,he⟩ := exists_between ha
  have hb : ∀ᶠ A in 𝓝 B, ∀ v ∈ U, ε < q A v := by
    apply hu.eventually_forall_of_forall_eventually
    intro v hv
    exact hc.continuousAt.eventually (lt_mem_nhds (he.trans_le (hlo v hv)))
  refine ⟨ε,hε,?_⟩
  filter_upwards [hb] with A hA u hr hm
  by_cases hz : u = 0
  · simp [hz]
  have hn : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hz
  have hn' : (‖u‖ : ℂ) ≠ 0 := by exact_mod_cast hn
  let v := (‖u‖ : ℂ)⁻¹ • u
  have hv : v ∈ U := by simp [U,v,norm_smul,hn,star_smul,hr]
  have he : (‖u‖ : ℂ) • v = u := by simp [v,smul_smul,hn']
  have hh := (hA v hv).le
  have hz' : A.mulVec v = 0 := by simp [v,Matrix.mulVec_smul,hm]
  simp only [q,hz',norm_zero,add_zero] at hh
  calc
    ‖u‖^2 * ε ≤ ‖u‖^2 * ‖pair m k Q v v‖ := mul_le_mul_of_nonneg_left hh (sq_nonneg _)
    _ = ‖pair m k Q ((‖u‖ : ℂ) • v) ((‖u‖ : ℂ) • v)‖ := by
      simp [pair,Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,pow_two,mul_assoc]
    _ = _ := by rw [he]

end Tensor

namespace Variation.LogFrameAt

variable {X : Type} [TopologicalSpace X] {n : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {l : Filter X} (D : V.LogFrameAt l) {i : X} {v : Word r m k → ℂ}

theorem boundedWitness_of_anisotropic (hv : IntegralVec v)
    {A : X → Matrix J (Word r m k) ℂ} {B : Matrix J (Word r m k) ℂ}
    (ht : Tendsto A l (𝓝 B)) (hB : AnisotropicKernel D.Q B)
    (he : ∃ᶠ x in l, ∃ u ∈ copies (V.Q i) D.Q v, D.Passes x u ∧ (A x).mulVec u = 0) :
    D.BoundedWitness i v := by
  obtain ⟨ε,hε,hlo⟩ := hB.lower
  refine ⟨1 + ‖pair m k (V.Q i) v v‖ / ε, (he.and_eventually (ht.eventually hlo)).mono ?_⟩
  rintro x ⟨⟨u,hu,hp,he⟩,hb⟩
  have h := hb u (integral_of_copy hv hu).real he
  rw [pair_of_copy hu] at h
  have hs := (le_div_iff₀ hε).mpr h
  exact ⟨u,hu,hp,by nlinarith only [hs,sq_nonneg (‖u‖ - 1)]⟩

end Variation.LogFrameAt
end ZilberPink.Coordinates
