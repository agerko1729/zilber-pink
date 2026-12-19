import ZilberPink.ProjectPacketSheet
import ZilberPink.ProjectPacketPrime
import ZilberPink.CoverReturnBranch

/-!
# Fine packets without a uniform archimedean bound
-/

namespace ZilberPink.Precision.Locus.MaximalSystem

open Filter Metric Coordinates Separation
open scoped Topology
noncomputable section

open LineApprox.LocalPacket.Cluster

variable {n : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {x : ℕ → Vec n} {N : MaximalSystem L u x}
    {a : ℕ} {j : Fin (dimension N.s) ↪ Fin n} {R : ℝ}

variable {g κ : ℝ}

theorem moderate_branch_returns (N : MaximalSystem L u x) {j : Fin (dimension N.s) ↪ Fin n}
    (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    (hm : ∀ i, Moderate L u g (fun a => x a i))
    (hj : IndependentResidue L u g (fun a => x a ∘ j)) (hκ : g < κ)
    (hd : dimension N.s = 1) (i : Fin (dimension N.s)) :
    ∃ ε δ : ℝ, 0 < ε ∧ 0 < δ ∧ ∃ b : ℕ → ℕ, Subpower L b u ∧ ∀ᶠ a in (L : Filter ℕ),
      ∃ (K : CoeffField) (_ : NumberField K), Gaussian.field ≤ K ∧ Module.finrank ℚ K ≤ b a ∧
        (b a:ℝ) ≤ fineScale u δ a ∧
        ∀ (F : N.FineSheet a j (fineRadius u κ a)) (E : CoeffField) [NumberField E], K ≤ E →
          (Module.finrank ℚ E:ℝ) ≤ fineScale u δ a → ∀ B : ℕ,
            ∃ S : Finset ℂ, B ≤ S.card ∧ F.BranchSaving i ε E S := by
  obtain ⟨ε,δ,he,hδ,h⟩ := N.exists_witness_returns hu hm hj hκ hd i
  obtain ⟨b,hb,hK⟩ := N.exists_branch_field hu hm hj hκ hd i
  refine ⟨ε,δ,he,hδ,b,hb,?_⟩
  have hh := subpower_fineScale hu.2 hδ hb (show (0:ℝ)<1 by norm_num)
  filter_upwards [h,hK,hh] with a h hK hh
  obtain ⟨K,fK,hg,hb,hP⟩ := hK
  refine ⟨K,fK,hg,hb,by simpa using hh,fun F E hE hKE hdeg B => ?_⟩
  letI := hE
  let V := Curve.branch (ball (x a (j i)) (fineRadius u κ a)) F.lineLift
  have hi : {z | (V z).Nonempty}.Infinite := by
    apply infinite_of_mem_nhds (x a (j i))
    filter_upwards [ball_mem_nhds _ F.pos] with z hz
    exact ⟨F.lineLift z,hz,rfl⟩
  have hp : Curve.PrimeOver E V := by
    refine Curve.prime_branch isOpen_ball (convex_ball _ _).isPreconnected ⟨_,mem_ball_self F.pos⟩ ?_
    intro z hz
    have ht := FineSheet.line_mem hd i (by simpa only [mem_ball,dist_eq_norm] using hz)
    have hv : AnalyticAt ℂ (fun t : ℂ => (fun _ : Fin (dimension N.s) => t)) z :=
      analyticAt_pi_iff.mpr fun _ => analyticAt_id
    exact (F.analytic _ ht).comp hv
  obtain ⟨m,k,S,hk,hs,hn,h⟩ := h F E (hg.trans hKE) hdeg n V (hp.witness hi (hP E hKE F)) B
  have ht (t) (ht : t ∈ S) : F.lineLift t ∈ V t :=
    ⟨by simpa only [mem_ball,dist_eq_norm] using (h t ht).1,rfl⟩
  refine ⟨S,hk.trans hs.count,hn,fun z hz => ?_⟩
  obtain ⟨hr,ho,d,b,hc,hm⟩ := h z hz
  obtain ⟨J,fJ,hE,hz',hv,hh⟩ := hm _ (ht z hz) 1 (fiberBound_id E z (F.lineLift z))
  refine ⟨hr,ho,d,b,hc,J,fJ,hE,hz',hv,fun H hH hJ => ?_⟩
  simpa only [Nat.cast_one,one_mul] using hh H hJ F.lineLift ht

end
end ZilberPink.Precision.Locus.MaximalSystem
