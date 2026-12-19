import ZilberPink.RamifiedProbes
import ZilberPink.RamifiedLowFields
import ZilberPink.InertTemplates
import ZilberPink.RamifiedRadicals

/-!
# Interior probes with relative packet mass

The returned sequence and positive saving
exponent precede every choice of subpower
projection-degree overhead and every admissible
cover. The residue dimension of the entire
arithmetic tuple must be one.
-/

namespace ZilberPink.Coordinates.Variation.ArithmeticPatch

open Filter Precision Separation Tensor MvPolynomial
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r d : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {x : X} {L : M.ImmersedPlot (whole X) x d} (D : V.ArithmeticPatch L)

local notation "ν" => n+r*r

variable {I : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {y : ℕ → X} {z : ℕ → Vec (n+r*r)}


namespace Representative

variable {D} (P : D.Representative I u g y z)
    (hM : M.StableOverAlgebraics) (hu : 0 ≤ g ∧ Tendsto u (I : Filter ℕ) atTop)
    (hy : Tendsto (M.point ∘ y) (I : Filter ℕ) (𝓝 (M.point x)))


variable {P}

open LineApprox.LocalPacket

include hu hy in
theorem FineData.exists_relative_probes (F : P.FineData) (hl : Locus.dimension P.N.s = 1)
    (i : Fin (Locus.dimension P.N.s)) {A : ℕ → LineApprox.LocalPacket.Plane.Datum}
    (hA : LineApprox.LocalPacket.Plane.Low I u A) :
    ∃ (v : ℕ → Vec ν) (c h : ℕ → ℕ) (ε : ℝ), P.N.FineReturn F.κ F.j v ∧ Gap I u g v ∧ 0 < ε ∧
      ∀ b : ℕ → ℕ, Subpower I b u → ∀ (C : ℝ) (T : X → Prop), M.Near x T →
        ∀ᶠ a in (I : Filter ℕ), Locus.ArithmeticCost (v a) (c a) (h a) ∧
          (c a:ℝ) * (h a + (u a:ℝ)^ε) ≤ (fineScale u F.κ a)^(1-ε) ∧
          Plane.RelativePackets (A a) (v a) (v a (F.j i)) (h a + (u a:ℝ)^ε) ((fineScale u F.κ a)^(1-ε)) (b a) ∧
          ‖1-D.marking (v a)‖ ≤ Real.exp (-C * fineScale u F.κ a) ∧
          T ((L.g ∘ L.q ∘ FrameTuple.base n r) (v a)) ∧ P.ProbeAt F.R a (v a) := by
  obtain ⟨v,c,h,δ,hv,hg,he,hh⟩ := F.exists_plane_probes hu hy hl i hA
  refine ⟨v,c,h,δ/2,hv,hg,half_pos he,fun b hb C T hT => ?_⟩
  have hκ := hu.1.trans_lt F.above
  filter_upwards [hh C T hT,hu.2.eventually (eventually_ge_atTop 1),
    subpower_fineScale hu.2 hκ hb (half_pos he)] with a ha h₁ hc
  let k := fineScale u F.κ a
  have hu' : (1:ℝ) ≤ u a := Nat.one_le_cast.mpr h₁
  have hk : 1 ≤ k := Real.one_le_rpow hu' hκ.le
  have hh : (h a:ℝ)+(u a:ℝ)^(δ/2) ≤ (h a:ℝ)+(u a:ℝ)^δ := by
    gcongr
    linarith
  have hK : (b a:ℝ)*k^(1-δ) ≤ k^(1-δ/2) := calc
    _ ≤ k^(δ/2)*k^(1-δ) := mul_le_mul_of_nonneg_right hc (by positivity)
    _ = _ := by rw [← Real.rpow_add (zero_lt_one.trans_le hk)]; congr 1; ring
  refine ⟨ha.1,?_,ha.2.2.1.relativePackets ha.1 hh (by positivity) hK,ha.2.2.2⟩
  exact ((mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg _)).trans ha.2.1).trans
    (Real.rpow_le_rpow_of_exponent_le hk (by linarith))

end Representative
end
end ZilberPink.Coordinates.Variation.ArithmeticPatch
