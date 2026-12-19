import ZilberPink.ACAWitness
import ZilberPink.ABNTensor

/-!
# Polynomial growth for tensors in a logarithmic frame

The Weil diagonal estimate in the same marked lattice controls
integral vectors of bounded self-pairing passing the frame test.
-/

namespace ZilberPink.Coordinates.Variation.LogFrameAt

open Set Filter Tensor
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {l : Filter X} (D : V.LogFrameAt l)

/-- Growth in the marked lattice of the frame test. -/
def PolynomialWeil : Prop :=
  ∃ (A : ℝ) (s : ℕ), ∀ᶠ x in l,
    ∃ e ∈ integralFlagTransports V.label (V.Q x) D.Q (V.H x x) (D.F (D.t x) (D.L x)),
      ∀ i, (weilForm V.weight V.label D.Q (e.l * V.H x x) i i).re ≤ A * (1+‖D.L x‖)^s

theorem tensor_growth (h : D.PolynomialWeil) (m k H : ℕ) :
    ∃ (C : ℝ) (s : ℕ), ∀ᶠ x in l, ∀ u : Word r m k → ℂ, IntegralVec u → D.Passes x u →
      (pair m k D.Q u u).re ≤ (H : ℝ)^2 → ‖u‖ ≤ C * (1+‖D.L x‖)^s := by
  obtain ⟨B,p,h⟩ := h
  obtain ⟨c,_,hc⟩ := polynomial_pair_bound m k V.weight V.label D.Q
  refine ⟨(c:ℝ) * (|B|+2)^(m*k) * H,p * (m*k),?_⟩
  filter_upwards [h,D.transport] with x hx hd u hi hp hh
  obtain ⟨e,he,hb⟩ := hx
  let s := (1+‖D.L x‖)^p
  have hs : 1 ≤ s := one_le_pow₀ (le_add_of_nonneg_right (norm_nonneg _))
  let U := ⌈|B| * s⌉₊ + 1
  have he₀ : Polarized V.weight V.label D.Q (e.l * V.H x x) :=
    (V.polarized x x (V.covers x)).transport_isometry e he.2.1
  have hlow : B * s ≤ (U : ℝ) := by
    refine (mul_le_mul_of_nonneg_right (le_abs_self _) (zero_le_one.trans hs)).trans ?_
    refine (Nat.le_ceil _).trans ?_
    exact_mod_cast Nat.le_succ ⌈|B| * s⌉₊
  have hhi : (U:ℝ) ≤ (|B|+2)*s := by
    have hh := Nat.ceil_lt_add_one (mul_nonneg (abs_nonneg B) (zero_le_one.trans hs))
    simp only [U,Nat.cast_add,Nat.cast_one]
    nlinarith only [hs,hh]
  have h := hc _ U he₀ (by unfold U; omega) (fun i => (hb i).trans hlow) u hi
    ((D.passes_iff hi.real hd.1 he).mp hp) H hh
  refine h.trans ?_
  simp only [Nat.cast_mul,Nat.cast_pow]
  calc
    (c:ℝ) * (U:ℝ)^(m*k) * H ≤ (c:ℝ) * ((|B|+2)*s)^(m*k) * H := by gcongr
    _ = _ := by rw [mul_pow,pow_mul (1+‖D.L x‖)]; unfold s; ring

end ZilberPink.Coordinates.Variation.LogFrameAt
