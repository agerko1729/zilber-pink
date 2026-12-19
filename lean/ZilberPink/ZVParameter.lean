import ZilberPink.ZVRelative

/-!
# Uniform variation of the energy infimum

Differentials of marked motions are compared at each
point of one reference surface. The target covering
spaces may vary with the parameter.
-/

namespace ZilberPink.Energy.Cut

open Set Filter Hermitian
open scoped Topology

variable {T Ω F : Type*} {Θ : T → Type*} [PseudoMetricSpace T] [TopologicalSpace Ω] [∀ t, TopologicalSpace (Θ t)]
  [Group F] {r : ℕ} {ρ : F →* Mat r} {X : FlatCover F Ω} {Y : ∀ t, FlatCover F (Θ t)}
  {S : Set T} {f : T → ℂ → ℂ} {L : NNReal}

theorem lipschitz_wholeEnergy
    (hφ : ∀ t ∈ S, ∃ φ : MarkedMotion X (Y t), EqOn φ.forward.base (f t) X.base)
    (hne : (wholeValues X ρ).Nonempty)
    (hnear : ∀ t ∈ S, ∀ z ∈ X.base, ‖fderiv ℝ (f t) z - ContinuousLinearMap.id ℝ ℂ‖ ≤ 1/16)
    (hLip : ∀ t ∈ S, ∀ s ∈ S, ∀ z ∈ X.base, ‖fderiv ℝ (f t) z - fderiv ℝ (f s) z‖ ≤ L * dist t s) :
    (∀ t ∈ S, (wholeValues (Y t) ρ).Nonempty) ∧
    LipschitzOnWith (36*‖wholeEnergy X ρ‖₊*L) (fun t => wholeEnergy (Y t) ρ) S ∧
    (0 < wholeEnergy X ρ → (∀ t ∈ S, 0 < wholeEnergy (Y t) ρ) ∧
      LipschitzOnWith (18*L) (fun t => Real.log (wholeEnergy (Y t) ρ)) S) := by
  classical
  choose φ hφ using hφ
  have he (t : T) (ht : t ∈ S) (z : ℂ) (hz : z ∈ X.base) :
      fderiv ℝ (φ t ht).forward.base z = fderiv ℝ (f t) z :=
    (show (φ t ht).forward.base =ᶠ[𝓝 z] f t from mem_of_superset (X.open_base.mem_nhds hz) (hφ t ht)).fderiv_eq
  have hclose (t : T) (ht : t ∈ S) := (φ t ht).bounded_of_near (δ := 1/16) (by norm_num)
    (fun z hz => by rw [he t ht z hz]; exact hnear t ht z hz)
  have hx := wholeEnergy_nonneg hne
  have hb (t : T) (ht : t ∈ S) := (φ t ht).compare (by norm_num) (hclose t ht) hne
  have hle (t : T) (ht : t ∈ S) : wholeEnergy (Y t) ρ ≤ 2*wholeEnergy X ρ := by linarith [(hb t ht).2.2]
  let d (t s : T) := min ((L:ℝ)*dist t s) (1/8)
  have hd (t s : T) : 0 ≤ d t s := le_min (mul_nonneg L.coe_nonneg dist_nonneg) (by norm_num)
  have hK (t s : T) : 0 < 1+18*d t s := by linarith [hd t s]
  have hbound (t : T) (ht : t ∈ S) (s : T) (hs : s ∈ S) :
      ((φ s hs).symm.trans (φ t ht)).forward.Bounded (1+18*d t s) := by
    refine MarkedMotion.bounded_relative _ _ (hd t s) (min_le_right _ _) ?_ ?_
    · intro z hz
      rw [he s hs z hz]
      exact (hnear s hs z hz).trans (by norm_num)
    · intro z hz
      rw [he s hs z hz,he t ht z hz]
      refine le_min (hLip t ht s hs z hz) ?_
      have hv := dist_triangle_right (fderiv ℝ (f t) z) (fderiv ℝ (f s) z) (ContinuousLinearMap.id ℝ ℂ)
      simp only [dist_eq_norm] at hv
      linarith [hnear t ht z hz,hnear s hs z hz]

  refine ⟨fun t ht => (hb t ht).1,?_,?_⟩
  · refine LipschitzOnWith.of_dist_le_mul fun t ht s hs => ?_
    obtain ⟨_,h₁,h₂⟩ := ((φ s hs).symm.trans (φ t ht)).compare (hK t s) (hbound t ht s hs) (hb s hs).1
    have hv (x : T) (hxs : x ∈ S) : 18*d t s*wholeEnergy (Y x) ρ ≤ (36*wholeEnergy X ρ*(L:ℝ))*dist t s := by
      calc
        _ ≤ 18*d t s*(2*wholeEnergy X ρ) := mul_le_mul_of_nonneg_left (hle x hxs) (mul_nonneg (by norm_num) (hd t s))
        _ ≤ 18*((L:ℝ)*dist t s)*(2*wholeEnergy X ρ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (min_le_left ..) (by norm_num)) (by positivity)
        _ = _ := by ring
    rw [Real.dist_eq,NNReal.coe_mul,NNReal.coe_mul,coe_nnnorm,Real.norm_of_nonneg hx,abs_le]
    change -(36*wholeEnergy X ρ*(L:ℝ)*dist t s) ≤ wholeEnergy (Y t) ρ - wholeEnergy (Y s) ρ ∧
      wholeEnergy (Y t) ρ - wholeEnergy (Y s) ρ ≤ 36*wholeEnergy X ρ*(L:ℝ)*dist t s
    constructor <;> linarith [hv t ht,hv s hs]
  · intro hp
    have hy (t : T) (ht : t ∈ S) := ((φ t ht).log_compare (by norm_num) (hclose t ht) hne hp).1
    refine ⟨hy,LipschitzOnWith.of_dist_le_mul fun t ht s hs => ?_⟩
    have h := (((φ s hs).symm.trans (φ t ht)).log_compare (hK t s) (hbound t ht s hs) (hb s hs).1 (hy s hs)).2
    rw [Real.dist_eq,NNReal.coe_mul]
    change |Real.log (wholeEnergy (Y t) ρ) - Real.log (wholeEnergy (Y s) ρ)| ≤ 18*(L:ℝ)*dist t s
    linarith [Real.log_le_sub_one_of_pos (hK t s),show d t s ≤ (L:ℝ)*dist t s from min_le_left _ _]

end ZilberPink.Energy.Cut
