import ZilberPink.ZMComparison
import ZilberPink.ZMCoercive
import ZilberPink.ZMBound
import ZilberPink.NFPencil

/-!
# Growth of actual peripheral monodromy

Each matrix coefficient of the powers of a peripheral
loop grows at most polynomially. The comparison uses
the variation lifted along the exponential parameter.
-/

namespace ZilberPink.Coordinates.AffineLine

open Set FixedPart PathCover Energy.Hermitian Energy.Hermitian.EndCover

variable {P : Finset ℂ} {d : ℕ} (V : Variation (model P) d) (w : punctured P)
    {a : FundamentalGroup (punctured P) w} {p : ℂ} {r k R : ℝ}

theorem parameter_power_bound (L : ParameterLift (puncturedCover P w) p r k a) (i j : Fin d) :
    ∃ (C : ℝ) (N : ℕ), ∀ n : ℕ, ‖(V.loopMatrices (classicalLine P) w a ^ n) i j‖ ≤
      C * (1 + (n : ℝ))^N := by
  let e := classicalLine P
  let q := L.L Complex.I
  let x := (model P).value (e q.proj)
  let A := V.arcChange e q.path
  let v : Vec d := Pi.single j 1
  have hv : star v = v := by ext t; by_cases h : t = j <;> simp [v,h]
  have hn : v ≠ 0 := by intro he; have h := congrFun he j; simp [v] at h
  obtain ⟨D,hD⟩ := exists_goodPencil V.weight V.label
  obtain ⟨c,hc,h⟩ := comparison_of_periods V hD hv hn L
  obtain ⟨B,N,hB⟩ := polynomial_of_potential D.e_pos hc (stride k)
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
  have hh := h n
  change V.coverPotential D e ((V.loopMatrices e w (a^n)).mulVec v) q ≤ _ at hh
  rw [← he] at hh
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

theorem finiteEnd_power_bound (hU : finiteEnd p R ⊆ punctured P) (hr : 0 < r) (hr' : r < R)
    (ha : PeripheralLoop (puncturedCover P w) p r a) (i j : Fin d) :
    ∃ (C : ℝ) (N : ℕ), ∀ n : ℕ, ‖(V.loopMatrices (classicalLine P) w a ^ n) i j‖ ≤
      C * (1 + (n : ℝ))^N := by
  obtain ⟨k,hk,hm⟩ := finite_param p hr hr'
  obtain ⟨L⟩ := exists_lift hk (X := puncturedCover P w) (fun _ hz => hU (hm hz)) ha
  exact parameter_power_bound V w L i j

theorem infinityEnd_power_bound (hU : infinityEnd R ⊆ punctured P) (hR : 0 < R) (hr : R < r)
    (ha : PeripheralLoop (puncturedCover P w) 0 r a) (i j : Fin d) :
    ∃ (C : ℝ) (N : ℕ), ∀ n : ℕ, ‖(V.loopMatrices (classicalLine P) w a ^ n) i j‖ ≤
      C * (1 + (n : ℝ))^N := by
  obtain ⟨k,hk,hm⟩ := infinite_param hR hr
  obtain ⟨L⟩ := exists_lift hk (X := puncturedCover P w) (fun _ hz => hU (hm hz)) ha
  exact parameter_power_bound V w L i j

end ZilberPink.Coordinates.AffineLine
