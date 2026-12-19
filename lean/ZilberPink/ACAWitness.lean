import ZilberPink.ACAFrame
import ZilberPink.ACAIsometry
import ZilberPink.ABSTwists

/-!
# A bounded witness at an end

For one-variable logarithmic period frames, an integral Hodge
tensor in the prescribed isometry orbit need only have one
bounded witness frequently along the approach to the end.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Set Tensor
open scoped Topology

variable {X : Type} [TopologicalSpace X] {n r m k : ℕ}
    {M : ProjectiveModel X n} (V : Variation M r) (l : Filter X)

/-- The scalar disk parameter and its auxiliary parameter can be
chosen separately at each point, allowing ramified disk coordinates
and branch changes. The frame polynomial and target lattice are fixed. -/
structure LogFrameAt where
  Q : Matrix (Fin r) (Fin r) ℚ
  t : X → ℂ
  L : X → ℂ
  growth : LogPolynomial.Growth l t L
  F : ℂ → ℂ → Mat r
  frame : LogPolynomial.Frame F
  transport : ∀ᶠ x in l, (F (t x) (L x)).det ≠ 0 ∧
    (integralFlagTransports V.label (V.Q x) Q (V.H x x) (F (t x) (L x))).Nonempty

namespace LogFrameAt

variable {V l} (D : V.LogFrameAt l) {i : X} {v : Word r m k → ℂ}

/-- Filtration equations with the determinant cleared. -/
def Passes (x : X) (u : Word r m k → ℂ) : Prop :=
  ∀ s, Tensor.weight V.weight V.label s < 0 → (rho m k (D.F (D.t x) (D.L x)).adjugate).mulVec u s = 0

theorem passes_iff {x : X} {u : Word r m k → ℂ} (hu : star u = u)
    (hd : (D.F (D.t x) (D.L x)).det ≠ 0) {e : RationalChange r}
    (he : e ∈ integralFlagTransports V.label (V.Q x) D.Q (V.H x x) (D.F (D.t x) (D.L x))) :
    D.Passes x u ↔ Balanced V.weight V.label (e.l * V.H x x) u := by
  have hQ := (V.polarized x x (V.covers x)).transport_isometry e he.2.1
  refine (balanced_iff_adjugate_of_twist (c := 1) (T := 1) hQ hd (by simp) ?_ hu one_ne_zero (by simp)).symm
  intro p
  rw [one_mul]
  exact (he.2.2 p).symm.trans (columnSpace_mul ..).symm

theorem eventually_mem_iff (hv : IntegralVec v) :
    ∀ᶠ x in l, x ∈ V.orbitLocus i v ↔ ∃ u ∈ copies (V.Q i) D.Q v, D.Passes x u := by
  filter_upwards [D.transport] with x hx
  obtain ⟨hd,e,he⟩ := hx
  have hB := (V.polarized x x (V.covers x)).basis
  have hC : (e.l * V.H x x).det ≠ 0 := by rw [Matrix.det_mul]; exact mul_ne_zero e.det_left_ne_zero hB
  rw [V.mem_orbitLocus_iff (V.covers x),balanced_copy_iff_of_isometry hB hC e he.1 he.2.1
    (fun p => (columnSpace_mul ..).symm)]
  exact exists_congr fun u => and_congr_right fun hu => (D.passes_iff (integral_of_copy hv hu).real hd he).symm

/-- Even when the orbit is infinite, a bounded copy passing the
filtration equations is needed only frequently in the end filter. -/
def BoundedWitness (i : X) (v : Word r m k → ℂ) : Prop :=
  ∃ C : ℝ, ∃ᶠ x in l, ∃ u ∈ copies (V.Q i) D.Q v, D.Passes x u ∧ ‖u‖ ≤ C

theorem exists_persistent_witness (hv : IntegralVec v) (hb : D.BoundedWitness i v) :
    ∃ u ∈ copies (V.Q i) D.Q v, ∀ᶠ t in 𝓝 0, ∀ z s, Tensor.weight V.weight V.label s < 0 →
      (rho m k (D.F t z).adjugate).mulVec u s = 0 := by
  obtain ⟨C,hC⟩ := hb
  let U := {u ∈ copies (V.Q i) D.Q v | ‖u‖ ≤ C}
  have hfin : U.Finite := (MetricCompact.finite_integral_norm_le (I := Word r m k) C).subset
    fun _ hu => ⟨integral_of_copy hv hu.1,hu.2⟩
  letI := hfin.to_subtype
  have hh : ∃ᶠ x in l, ∃ u : U, D.Passes x u.val := hC.mono fun _ ⟨u,hu,h,h'⟩ => ⟨⟨u,hu,h'⟩,h⟩
  obtain ⟨u,hu⟩ := frequently_exists.mp hh
  exact ⟨u.val,u.property.1,D.frame.eventually_filtered D.growth hu⟩

theorem eventually_mem_of_witness (hv : IntegralVec v) (hb : D.BoundedWitness i v) :
    ∀ᶠ x in l, x ∈ V.orbitLocus i v := by
  obtain ⟨u,hu,he⟩ := D.exists_persistent_witness hv hb
  filter_upwards [D.eventually_mem_iff hv,D.growth.zero.eventually he] with x hx he
  exact hx.mpr ⟨u,hu,he (D.L x)⟩

end LogFrameAt
end ZilberPink.Coordinates.Variation
