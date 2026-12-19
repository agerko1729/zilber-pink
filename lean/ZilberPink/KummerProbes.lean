import ZilberPink.KummerFormula
import ZilberPink.FineAuxiliary
import ZilberPink.KummerSheet

/-!
# Simultaneous packets in an interior arithmetic comparison

The exponent and the auxiliary points are common
to all the indicated polynomial degree bounds
and marking discrepancy tests.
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
theorem FineData.exists_simultaneous_probes (F : P.FineData) (hl : Locus.dimension P.N.s = 1)
    (i : Fin (Locus.dimension P.N.s)) :
    ∃ (v : ℕ → Vec ν) (c h : ℕ → ℕ) (ε : ℝ), P.N.FineReturn F.κ F.j v ∧ Gap I u g v ∧ 0 < ε ∧
      ∀ (C : ℝ) (T : X → Prop), M.Near x T →
        ∀ᶠ a in (I : Filter ℕ), Locus.ArithmeticCost (v a) (c a) (h a) ∧
          (c a:ℝ) * (h a + (u a:ℝ)^ε) ≤ (fineScale u F.κ a)^(1-ε) ∧
          LineApprox.Simultaneous (v a (F.j i)) (h a + (u a:ℝ)^ε) ((fineScale u F.κ a)^(1-ε)) ∧
          LineApprox.FullPackets (v a) (v a (F.j i)) (h a + (u a:ℝ)^ε) ((fineScale u F.κ a)^(1-ε)) ∧
          ‖1-D.marking (v a)‖ ≤ Real.exp (-C * fineScale u F.κ a) ∧
          T ((L.g ∘ L.q ∘ FrameTuple.base n r) (v a)) ∧ P.ProbeAt F.R a (v a) := by
  have ht := tendsto_pi_nhds.mp (P.limit hu hy)
  have hm (i) : Moderate I u g (fun a => z a i) := Sampling.moderate_of_limit hu (ht i)
  have hb := (ht (F.j i)).norm.eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨v,c,h,ε,hv,he,hcost⟩ := P.N.exists_simultaneous_return hu hm F.independent F.above
    (F.sheet.mono fun _ h => h.1) hl i (hb.mono fun _ h => h.le)
  refine ⟨v,c,h,ε,hv,hv.gap hu hm P.gap F.above,he,fun C T hT => ?_⟩
  filter_upwards [hv,hcost,F.discrepancy C,F.probes T hT] with a hv hC hd hp
  exact ⟨hC.1,hC.2.1,hC.2.2.1,hC.2.2.2,hd _ hv,hp _ hv⟩

end Representative
end
end ZilberPink.Coordinates.Variation.ArithmeticPatch
