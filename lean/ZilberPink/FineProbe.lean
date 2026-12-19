import ZilberPink.FineUniform
import ZilberPink.HorizontalJetComponent
import ZilberPink.AuxiliaryJetTransfer

/-!
# Auxiliary probes on the full fine polydisk

The normalized group equations transfer from the
representative, when they hold there. No equation
of the group needs a height bound for this step.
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


local notation "b" => L.g ∘ L.q ∘ FrameTuple.base n r

def ProbeAt (R : Jets.Rows n r) (a : ℕ) (w : Vec ν) : Prop :=
  ∃ h : Jets.Probe P.N.s P.N.p R, h.index = a ∧ h.center = w ∧ h.chart.prime = P.N.prime a ∧
    h.φ = D.marking ∘ h.chart.c ∧
    ((∀ᶠ t in 𝓝 0, Jets.twist (P.jetMap a) t ∈ P.jetGroup a) → P.Auxiliary a h)

include hM hu hy in
theorem exists_rows_on_fine (hs : M.Smooth) :
    ∃ R : Jets.Rows n r, P.ValidRows R ∧
      ∀ (j : Fin (Locus.dimension P.N.s) ↪ Fin ν) (κ : ℝ), g < κ →
        ∀ T : X → Prop, M.Near x T →
          ∀ᶠ a in (I : Filter ℕ), ∀ w, P.N.OverFine κ j a w → T (b w) ∧ P.ProbeAt R a w := by
  obtain ⟨R,hR⟩ := Jets.exists_rows D
  have hz := P.limit hu hy
  have hm (i) : Moderate I u g (fun a => z a i) := Sampling.moderate_of_limit hu (tendsto_pi_nhds.mp hz i)
  have hv : P.ValidRows R := by
    filter_upwards [hz.eventually hR,D.residue_represents hM hu hy P.close P.gap P.N,P.N.system.zero] with a hR hr h
    let C := P.N.chart a
    have ht : Tendsto C.c (𝓝 0) (𝓝 (z a)) := by simpa only [C.center] using C.analytic.continuousAt.tendsto
    exact hR _ _ C.center C.analytic (((ht.eventually hr).and (C.eventually_locus h)).mono fun _ h => h.1 h.2)
  refine ⟨R,hv,fun j κ hκ T hT => ?_⟩
  apply Locus.MaximalSystem.eventually_on_fine
  intro w h
  have hh := (negligibleNorm_vec hu).mp (h.negligible hu hκ)
  have hc (i) : Negligible I u g (fun a => D.graph (y a) i - w a i) := by
    simpa only [Pi.sub_apply,sub_add_sub_cancel] using (P.close i).add hu (hh i)
  obtain ⟨W⟩ := D.representative_of_gap hM hu hy hc (h.gap hu hm P.gap hκ)
  have hT' := (W.basePoint_limit hu hy).eventually ((M.eventually_point_iff x (fun t => T (M.value t))).mpr hT)
  filter_upwards [hv,hT',(W.limit hu hy).eventually hR,h.recenter hu hm P.gap hκ,h.prime hu hm P.gap hκ W.N,
    P.jetGroup_dimension hs hM hu hy,D.residue_represents hM hu hy W.close W.gap W.N] with a hv ht hR h he hG hh
  obtain ⟨hG,_⟩ := hG
  obtain ⟨h₀,C,hc⟩ := h
  have ht' : Tendsto C.c (𝓝 0) (𝓝 (w a)) := by simpa only [C.center] using C.analytic.continuousAt.tendsto
  have hl := C.eventually_locus h₀
  rw [hc,he] at hl
  have hv' := hR _ _ C.center C.analytic (((ht'.eventually hh).and hl).mono fun _ h => h.1 h.2)
  let c : Jets.Probe P.N.s P.N.p R := ⟨a,w a,C,D.marking ∘ C.c,hv'⟩
  let v : Jets.Probe P.N.s P.N.p R := ⟨a,z a,P.N.chart a,P.jetMap a,hv⟩
  exact ⟨ht,c,rfl,rfl,hc,rfl,fun h => ⟨rfl,hc ▸ C.center_mem,
    Jets.Probe.twist_mem_of_probe hG c v rfl hc.ge h hu.2 P.N.system.low⟩⟩

end Representative
end
end ZilberPink.Coordinates.Variation.ArithmeticPatch
