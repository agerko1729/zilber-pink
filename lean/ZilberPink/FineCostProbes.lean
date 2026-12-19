import ZilberPink.FineAuxiliary
import ZilberPink.FineReturnCost

/-!
# Algebraic samples on one comparison sheet

The same sample sequence works for every fixed discrepancy
constant, every neighborhood and every positive exponent loss.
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

include hu hy in
theorem FineData.exists_dyadic_probes (F : P.FineData) :
    ∃ (v : ℕ → Vec ν) (c h : ℕ → ℕ), P.N.FineReturn F.κ F.j v ∧ Gap I u g v ∧ Subpower I c u ∧
      ∀ ε : ℝ, 0 < ε → ∀ (C : ℝ) (T : X → Prop), M.Near x T →
        ∀ᶠ a in (I : Filter ℕ), Locus.ArithmeticCost (v a) (c a) (h a) ∧
          (c a : ℝ) * (1+h a) ≤ (fineScale u F.κ a)^(1+ε) ∧
          ‖1-D.marking (v a)‖ ≤ Real.exp (-C * fineScale u F.κ a) ∧
          T ((L.g ∘ L.q ∘ FrameTuple.base n r) (v a)) ∧ P.ProbeAt F.R a (v a) := by
  have hm (i) : Moderate I u g (fun a => z a i) := Sampling.moderate_of_limit hu (tendsto_pi_nhds.mp (P.limit hu hy) i)
  obtain ⟨v,c,h,hv,hd,hC,hcost⟩ := P.N.exists_dyadic_return hu hm F.independent F.above
    (F.sheet.mono fun _ h => h.1)
  refine ⟨v,c,h,hv,hv.gap hu hm P.gap F.above,hd,fun ε hε C T hT => ?_⟩
  filter_upwards [hv,hC,hcost ε hε,F.discrepancy C,F.probes T hT] with a hv hC he hd hp
  exact ⟨hC,he,hd _ hv,hp _ hv⟩

end Representative
end
end ZilberPink.Coordinates.Variation.ArithmeticPatch
