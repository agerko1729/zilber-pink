import ZilberPink.FineAuxiliary
import ZilberPink.CoverReturnBranch

/-!
# Fine arithmetic probes with simultaneous control of all frame coordinates

The dimension bound concerns the residue of the
complete tuple, including the frame entries.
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
theorem FineData.exists_branch_probes (F : P.FineData) (hl : Locus.dimension P.N.s = 1)
    (i : Fin (Locus.dimension P.N.s)) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ b : ℕ → ℕ, Subpower I b u ∧
      ∀ (C : ℝ) (T : X → Prop), M.Near x T → ∀ᶠ a in (I : Filter ℕ),
        ∃ (G : P.N.FineSheet a F.j (fineRadius u F.κ a)) (E : CoeffField) (_ : NumberField E),
          Gaussian.field ≤ E ∧ Module.finrank ℚ E ≤ b a ∧ ∀ B : ℕ, ∃ S : Finset ℂ,
            B ≤ S.card ∧ G.BranchSaving i ε E S ∧ ∀ t ∈ S,
              ‖1-D.marking (G.lineLift t)‖ ≤ Real.exp (-C * fineScale u F.κ a) ∧
                T ((L.g ∘ L.q ∘ FrameTuple.base n r) (G.lineLift t)) ∧ P.ProbeAt F.R a (G.lineLift t) := by
  have ht := tendsto_pi_nhds.mp (P.limit hu hy)
  have hm (i) : Moderate I u g (fun a => z a i) := Sampling.moderate_of_limit hu (ht i)
  have hb := (ht (F.j i)).norm.eventually (gt_mem_nhds (lt_add_one _))
  obtain ⟨ε,δ,he,_,b,hb,h⟩ := P.N.exists_branch_returns hu hm F.independent F.above hl i (hb.mono fun _ h => h.le)
  refine ⟨ε,he,b,hb,fun C T hT => ?_⟩
  filter_upwards [h,F.sheet,F.discrepancy C,F.probes T hT] with a h hs hd hp
  obtain ⟨G⟩ := hs.1
  obtain ⟨E,hE,hg,hb,hc,h⟩ := h
  letI := hE
  refine ⟨G,E,hE,hg,hb,fun B => ?_⟩
  obtain ⟨S,hB,hS⟩ := h G E le_rfl ((Nat.cast_le.mpr hb).trans hc) B
  refine ⟨S,hB,hS,fun t ht => ?_⟩
  have hv := (hS.2 t ht).2.1
  exact ⟨hd _ hv,hp _ hv⟩

end Representative
end
end ZilberPink.Coordinates.Variation.ArithmeticPatch
