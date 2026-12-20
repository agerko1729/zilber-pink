import ZilberPink.PermutedDerivDifference
import ZilberPink.SpinInnerAgrees
import ZilberPink.PlaneVariationBracket
import ZilberPink.AZDerivation

/-!
# Inner derivations on the moving system

In an adapted regular realization the discrepancy difference
is inner on the fixed moving Lie algebra.
-/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted

open Set Matrix Coordinates Filter PlaneVariation AffineLine
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {P : Finset ℂ} {w : Space P} {s : ℕ} {W : Variation (model P) s}
    {hW : (model P).Smooth} (D : W.MonodromySplit hW w)
    {A : ℂ → Mat D.s} {C : Realization D.moving.variation A} {b : StructureMatrices D.s}

theorem preserves_bracket
    (he : ∀ x u v, C.bracket (D.E.br ℂ) x u v = ∑ j, u j • ((b j (coord x)).mulVec v))
    {i : Space P} {t : ℂ} (ht : t ∉ P) (hg : Agrees C i t) :
    Preserves (D.E.adjointMap ℂ) b (C.C i) t := by
  let V := D.moving.variation
  let y := line P t
  have hy : coord y = t := coord_line ht
  have h₀ : Preserves (D.E.adjointMap ℂ) b (C.C y) (coord y) := by
    intro u
    apply ext_iff_mulVec.mpr
    intro v
    rw [← mulVec_mulVec,← mulVec_mulVec,D.E.adjoint_mulVec,← C.bracket_frame,he]
    change _ = (∑ j, _ • b j (coord y)).mulVec _
    rw [sum_mulVec]
    simp only [smul_mulVec]
  obtain ⟨hi,hc⟩ := hg
  have hiy : y ∈ V.connectedPatch i :=
    (W.isPathConnected_connectedPatch i).joinedIn _ (W.mem_connectedPatch i) _ hi
  obtain ⟨γ,hγ⟩ := V.exists_transition_path (V.mem_connectedPatch y) hiy
  have h₁ : C.C i t = C.C y t * (V.transportChange γ).l := by
    rw [hγ]
    exact hc
  rw [hy] at h₀
  intro u
  rw [h₁,← mulVec_mulVec,mul_assoc,← D.flat_bracket γ,← mul_assoc,h₀,mul_assoc]

theorem inner_discrepancy (hb : ∀ j, Regular P (b j))
    (he : ∀ x u v, C.bracket (D.E.br ℂ) x u v = ∑ j, u j • ((b j (coord x)).mulVec v))
    {δ : ArithmeticDerivation} {i : Space P} {x : ℂ} {B : ℂ → Mat D.s}
    (hx : x ∉ P) (hg : ∀ᶠ t in 𝓝 x, Agrees C i t) (hk : ∀ᶠ t in 𝓝 x, Sample δ (C.C i) B t) :
    ∀ᶠ t in 𝓝 x, ∃! u, D.E.adjointMap ℂ u = discrepancy δ (C.C i) B t - discrepancy δ (C.C i) B x := by
  have hf : ∀ᶠ t in 𝓝 x, Preserves (D.E.adjointMap ℂ) b (C.C i) t := by
    filter_upwards [hg,P.finite_toSet.isClosed.isOpen_compl.eventually_mem hx] with t ht hn
    exact preserves_bracket D he hn ht
  filter_upwards [discrepancy_derives hb hx hf hk] with t ht
  refine D.existsUnique_inner _ fun u v => ?_
  simpa only [add_mulVec,← mulVec_mulVec,D.E.adjoint_mulVec] using congrArg (fun T : Mat D.s => T.mulVec v) (ht u)

end
end ZilberPink.Fuchsian.SpinSquare.Permuted
