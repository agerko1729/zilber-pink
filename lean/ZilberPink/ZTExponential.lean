import ZilberPink.ZTIterate
import ZilberPink.ZTRate
import ZilberPink.ZTSpectral
import ZilberPink.ZMCoercive

/-!
# Bounding the character at a fixed loop

The exponential rate depends on the loop and the
exponent of the potential. Matrix norms in a marked
fiber can vary without bound.
-/

namespace ZilberPink.Coordinates.TraceBound

open PathCover FixedPart Energy.Hermitian

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n : ℕ} {M : ProjectiveModel X n}
    (hs : M.Smooth) {Y : Type*} [TopologicalSpace Y] (e : Y ≃ₜ M.Points) (w : Y) (a : FundamentalGroup Y w)

include hs

theorem loop_growth : ∃ b : ℝ, 0 < b ∧ ∀ {r : ℕ} (V : Variation M r)
    (D : Pencil V.weight V.label), D.Good → ExponentialGrowth (V.loopMatrices e w a) (b ^ (-D.e⁻¹)) := by
  obtain ⟨b, hb, hb', h⟩ := loop_potential hs e w a
  refine ⟨b, hb, fun {r} V D hD i j => ?_⟩
  let q := PathCover.point w
  let x := M.value (e q.proj)
  let A := V.arcChange e q.path
  let v : Vec r := Pi.single j 1
  have hv : star v = v := by ext t; by_cases he : t = j <;> simp [v, he]
  have hn : v ≠ 0 := by intro he; have hj := congrFun he j; simp [v] at hj
  obtain ⟨c, hc, hh⟩ := h V D hD v hv hn
  have hpol := V.polarized x x (V.covers x)
  obtain ⟨C, hC, ht⟩ := D.real_norm_bound hD hpol A
  refine ⟨1 + C * c^(-D.e⁻¹), fun m => ?_⟩
  let G := V.arcChange e (a^m).toPath
  let u := G.l.mulVec v
  have hu : star u = u := by unfold u; rw [G.star_mulVec_l, hv]
  have hu' : u ≠ 0 := (G⁻¹).mulVec_v_ne_zero hn
  let t := D.total (V.Q x) (V.H x x) (A.l.mulVec u)
  have hp : 0 < t :=
    (hD _ _ hpol (A.l.mulVec u) (by rw [A.star_mulVec_l, hu]) ((A⁻¹).mulVec_v_ne_zero hu')).1
  have he : G.l = V.loopMatrices e w (a^m) := V.arcChange_loop e _
  have hy := hh m
  rw [← he] at hy
  have hr := exponential_of_potential D.e_pos hc hb hp hy
  have hm : u i = (V.loopMatrices e w a ^ m) i j := by
    dsimp only [u,v]
    rw [he,map_pow,Matrix.mulVec_single_one]
    rfl
  have hn' : 1 ≤ b ^ (-D.e⁻¹) := by
    simpa only [Real.one_rpow] using Real.rpow_le_rpow_of_nonpos hb hb'
      (neg_nonpos.mpr (inv_nonneg.mpr D.e_pos.le))
  have hx : 1 ≤ (b ^ (-D.e⁻¹))^m := one_le_pow₀ hn'
  calc
    ‖(V.loopMatrices e w a ^ m) i j‖ = ‖u i‖ := congrArg norm hm.symm
    _ ≤ ‖u‖ := norm_le_pi_norm u i
    _ ≤ 1 + C*t := ht u hu hu'
    _ ≤ (1 + C*c^(-D.e⁻¹)) * (b ^ (-D.e⁻¹))^m := by
      linarith only [mul_le_mul_of_nonneg_left hr hC.le, hx]

end ZilberPink.Coordinates.TraceBound
