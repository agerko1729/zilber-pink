import ZilberPink.PermutedSpinCanonical
import ZilberPink.PermutedDerivTransfer

/-!
# Agreement of corrected local solutions across permuted markings

The block traces and the vanishing of off-diagonal blocks remove
every ambiguity left by the projective comparisons.
-/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted

open Matrix Coordinates Set Function Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

open AffineLine PlaneVariation Infinitesimal DiskFlow
variable {r : ℕ} {P : Finset ℂ} {W : Variation (model P) r} {ι : Type} [Fintype ι]
variable {δ : ArithmeticDerivation} {x : ℂ} {A B B' : ℂ → Mat r}
variable {C : Realization W A}

namespace Blocks

variable {K : Blocks W ι}

theorem Canonical.unique (h : K.Canonical C δ B x) (h' : K.Canonical C δ B' x) (hx : x ∉ P)
    (hb : ∀ᶠ t in 𝓝 x, SolvesAt A (arithVel δ A) B t)
    (hb' : ∀ᶠ t in 𝓝 x, SolvesAt A (arithVel δ A) B' t) : B x = B' x := by
  obtain ⟨i,hi,hi'⟩ := h
  obtain ⟨j,hj,hj'⟩ := h'
  obtain ⟨R,hR,hr⟩ := remark_exact hx (hi.mono fun _ ht => ht.1) (hj.mono fun _ ht => ht.1)
  have hD := discrepancy_remark δ R (B:=B) hr (analytic_of_linear (hi.mono fun _ ht => ht.2.2))
  obtain ⟨E,hE,he⟩ := discrepancy_difference (hj.mono fun _ ht => ht.2) hb hb'
  have hf (k : ι) : (K.part k).Traceless E ∧ ∃ c : ℂ, (K.part k).proj.l E = c • (1:Mat 3) := by
    obtain ⟨hi,hj,hg⟩ := hR.self_of_nhds
    obtain ⟨l,e,hl⟩ := K.change i j (line P x) hi hj k
    rw [hg] at hl
    obtain ⟨hd,v,hv,hn⟩ := hi' l
    obtain ⟨hd',u,hu,hn'⟩ := hj' k
    constructor
    · rw [←hE.self_of_nhds,hD.eq_of_nhds]
      exact (hl.traceless hd.self_of_nhds).sub hd'.self_of_nhds
    have hm : Neutral (K.part k).Q u (fun _ => (K.part k).proj.l E) x := by
      apply ((hl.neutral hv hu hR hn).sub hn').congr
      filter_upwards [hD,hE] with t ht hu
      rw [←ht,←map_sub,hu]
    obtain ⟨a,H,hr,_⟩ := hu
    exact Neutral.constant hr.polarized hr.shape hr.analytic hr.nonzero hr.highest hr.moving hr.null hm
  exact he (K.eq_zero (fun k => (hf k).1) fun k => (hf k).2)

end Blocks
end
end ZilberPink.Fuchsian.SpinSquare.Permuted
