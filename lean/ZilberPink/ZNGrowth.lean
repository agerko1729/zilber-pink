import ZilberPink.ZNMaximum
import ZilberPink.ZMHarmonic
import ZilberPink.ZMCoercive
import ZilberPink.ZMHalfplane
import ZilberPink.ZMBound
import ZilberPink.NFPencil
import ZilberPink.ZKEigen

/-!
# Polynomial growth along a lifted holomorphic parameter

Integral periods along a horizontal line in the half-plane
represent powers of one based loop.
-/

namespace ZilberPink.Coordinates.Variation

open Set FixedPart PathCover Energy.Hermitian Energy.Hermitian.EndCover

variable {X : Type} [TopologicalSpace X] {m d : ℕ} {M : ProjectiveModel X m}
    (V : Variation M d) {Y : Type*} [TopologicalSpace Y] (e : Y ≃ₜ M.Points) {w : Y}
    {a : FundamentalGroup Y w} {s : ℝ} {L : ℂ → Total w}

theorem polynomialGrowth_of_halfplane (hcL : ContinuousOn L upper)
    (ha : ∀ z ∈ upper, M.HolomorphicCurveAt (fun t => M.value (e (L t).proj)) z)
    (hp : ∀ n : ℕ, L (Complex.I + ((n * s : ℝ) : ℂ)) = deck (a^n) (L Complex.I)) :
    PolynomialGrowth (V.loopMatrices e w a) := by
  intro i j
  let q := L Complex.I
  let x := M.value (e q.proj)
  let A := V.arcChange e q.path
  let v : Vec d := Pi.single j 1
  have hv : star v = v := by ext t; by_cases h : t = j <;> simp [v,h]
  have hn : v ≠ 0 := by intro he; have h := congrFun he j; simp [v] at h
  obtain ⟨D,hD⟩ := exists_goodPencil V.weight V.label
  let u := V.coverPotential D e v ∘ L
  have h (z : ℂ) (hz : 0 < z.im) : ContinuousAt u z ∧ PuncturedLine.MaximumGerm u z :=
    V.cover_curve_comparison hD hv hn e ((hcL z hz).continuousAt (isOpen_upper.mem_nhds hz)) (ha z hz)
  obtain ⟨c,hc,hbound⟩ := PuncturedLine.bound_of_halfplane (fun z hz => (h z hz).1)
    (fun z _ => V.coverPotential_neg e hD hv hn (L z)) (fun z hz => (h z hz).2)
  obtain ⟨B,N,hB⟩ := polynomial_of_potential D.e_pos hc s
  have hpol := V.polarized x x (V.covers x)
  obtain ⟨C,hC,hC'⟩ := D.real_norm_bound hD hpol A
  refine ⟨1+C*B,N,fun n => ?_⟩
  let G := V.arcChange e (a^n).toPath
  let u := G.l.mulVec v
  have hu : star u = u := by unfold u; rw [G.star_mulVec_l,hv]
  have hu' : u ≠ 0 := (G⁻¹).mulVec_v_ne_zero hn
  let t := D.total (V.Q x) (V.H x x) (A.l.mulVec u)
  have ht : 0 < t :=
    (hD _ _ hpol (A.l.mulVec u) (by rw [A.star_mulVec_l,hu]) ((A⁻¹).mulVec_v_ne_zero hu')).1
  have he : G.l = V.loopMatrices e w (a^n) := V.arcChange_loop e _
  have hh := hbound ((n : ℝ)*s)
  change V.coverPotential D e v (L (Complex.I + (((n : ℝ)*s : ℝ) : ℂ))) ≤ _ at hh
  rw [hp,V.coverPotential_deck,← he] at hh
  have hb := hB n t ht hh
  have hm : u i = (V.loopMatrices e w a ^ n) i j := by
    dsimp only [u,v]
    rw [he,map_pow,Matrix.mulVec_single_one]
    rfl
  have hx : 1 ≤ (1 + (n : ℝ))^N := one_le_pow₀ (le_add_of_nonneg_right (Nat.cast_nonneg n))
  calc
    ‖(V.loopMatrices e w a ^ n) i j‖ = ‖u i‖ := congrArg norm hm.symm
    _ ≤ ‖u‖ := norm_le_pi_norm u i
    _ ≤ 1 + C*t := hC' u hu hu'
    _ ≤ (1 + C*B) * (1 + (n : ℝ))^N := by
      linarith only [mul_le_mul_of_nonneg_left hb hC.le,hx]

end ZilberPink.Coordinates.Variation
