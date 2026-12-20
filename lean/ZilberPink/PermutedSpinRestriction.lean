import ZilberPink.PermutedSpinLive
import ZilberPink.GaugeLineSteps
import ZilberPink.SpinJetCompare

/-! Restriction of partial filtered comparisons to a ternary summand. -/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted

open Matrix Coordinates Set Function Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

open AffineLine PlaneVariation
variable {r : ℕ} {P : Finset ℂ} {W : Variation (model P) r} {i : Space P}
variable {a : Fin 3 → ℤ} {H : ℂ → Mat 3} {v : ℂ → Vec 3} {s t : ℂ}

namespace Block
variable (L : Block r)

theorem l_extend (T : Mat 3) : L.proj.l (L.extend T) = T := by
  unfold extend
  rw [MTQuotient.l_apply,← Matrix.mul_assoc L.proj.q,← Matrix.mul_assoc L.proj.q,L.proj.right_inv,
    Matrix.one_mul,Matrix.mul_assoc,L.proj.right_inv,Matrix.mul_one]

theorem l_deltaAction (D : ℂ → Mat r) (T : Mat 3) (s t : ℂ) :
    L.proj.l (deltaAction D (L.extend T) s t) = deltaAction (L.proj.l ∘ D) T s t := by
  unfold deltaAction extend
  simp only [map_sub,Function.comp_apply,MTQuotient.l_apply,Matrix.mul_assoc,L.proj.right_inv,Matrix.mul_one]
  rw [←Matrix.mul_assoc L.proj.q L.proj.sectionMap,L.proj.right_inv,Matrix.one_mul]

def Good (W : Variation (model P) r) (i : Space P) (a : Fin 3 → ℤ) (H : ℂ → Mat 3) (v : ℂ → Vec 3)
    (t : ℂ) : Prop :=
  t ∉ P ∧ line P t ∈ W.patch i ∧ L.atFrame W i a (H t) t ∧ MovingRay a L.Q (H t) v t

variable {L}

theorem good_near (hm : MovingRay a L.Q (H s) v s)
    (h : ∀ᶠ t in 𝓝 s, L.atFrame W i a (H t) t ∧ v t ≠ 0 ∧ v t ∈ piece a (H t) 1)
    (hi : ∀ᶠ t in 𝓝 s, t ∉ P ∧ line P t ∈ W.patch i) : ∀ᶠ t in 𝓝 s, L.Good W i a H v t := by
  filter_upwards [hi,h,hm.analytic.eventually_analyticAt,moving_near hm,hm.null.eventually_nhds]
    with t hi ht ha hk hn
  obtain ⟨hb,hv,hp⟩ := ht
  exact ⟨hi.1,hi.2,hb,hb.1,hm.shape,ha,hv,hp,hk,hn⟩

theorem Good.match_tori (ht : L.Good W i a H v t) (hs : L.Good W i a H v s)
    {R : RationalChange 3} (hR : Isom L.Q R) (hm : rayMatch v R.l t s) :
    WeightZeroMap (L.extend R.l) W.label (W.H i (line P t)) W.label (W.H i (line P s)) :=
  atFrame.intertwines hR ht.2.2.1 hs.2.2.1 ht.2.2.2.shape ht.2.2.2.nonzero ht.2.2.2.highest hs.2.2.2.highest hm

theorem Good.restricts (ht : L.Good W i a H v t) (hs : L.Good W i a H v s) {T : Mat r}
    (h : MapsTo T.mulVec (step W.label (W.H i (line P t)) 1) (step W.label (W.H i (line P s)) 1)) :
    rayMatch v (L.proj.l T) t s := by
  have hu := ht.2.2.1.2.2.maps_piece ht.2.2.1.1.basis (W.polarized _ _ ht.2.1).basis 1 ht.2.2.2.highest
  have hp := hs.2.2.1.2.1.maps_step (W.polarized _ _ hs.2.1).basis hs.2.2.1.1.basis 1 (h (piece_le_step le_rfl hu))
  rw [mulVec_mulVec,mulVec_mulVec] at hp
  exact highest_multiple hs.2.2.1.1 hs.2.2.2.shape hs.2.2.2.nonzero hs.2.2.2.highest hp

end Block

theorem bridge_filtered {t s : ℂ} {F : ℂ → Mat r} (u : Fin r → ℤ)
    (hd : (F s).det ≠ 0) (T : Mat r) :
    FilteredLine.upper u (bridge F T t s) ↔
      ∀ p, MapsTo T.mulVec (step u (F t)⁻¹ p) (step u (F s)⁻¹ p) := by
  have h (w : ℂ) (p : ℤ) : step u (F w)⁻¹ p = (F w)⁻¹.mulVec '' step u 1 p := by
    rw [←show step u ((F w)⁻¹*1) p = (F w)⁻¹.mulVec '' step u 1 p from columnSpace_mul ..,mul_one]
  rw [FilteredLine.upper_iff]
  simp only [h]
  have hg := isUnit_iff_ne_zero.mpr hd
  constructor
  · rintro hu p _ ⟨v,hv,rfl⟩
    refine ⟨_,hu p hv,?_⟩
    simp only [bridge,mulVec_mulVec,mul_assoc,(F s).nonsing_inv_mul_cancel_left _ hg]
  intro hu p v hv
  obtain ⟨w,hw,he⟩ := hu p (mem_image_of_mem _ hv)
  rw [bridge,←mulVec_mulVec,←mulVec_mulVec,←he,mulVec_mulVec,(F s).mul_nonsing_inv hg,one_mulVec]
  exact hw

end
end ZilberPink.Fuchsian.SpinSquare.Permuted
