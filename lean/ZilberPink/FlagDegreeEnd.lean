import ZilberPink.FlagDegreePhase
import ZilberPink.FlagDegreeBasis
import ZilberPink.FlagDegreePolarized
import ZilberPink.FlagDegreeTests

/-!
# Transporting the minor estimate from a punctured disk
-/

namespace ZilberPink.Coordinates.FlagDegree

open Matrix Filter HodgeMinors PlaneVariation Plucker PlaneFlag WeightedDisk Energy.Hermitian.EndCover
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {X : Type} [TopologicalSpace X] {n r k : ℕ} {M : ProjectiveModel X n} {P : Finset ℂ}
    {f : ℂ → X} {V : Variation M r} {hf : Curve M P f} {B : PolMat r}
    {p : ℤ} {e : Rows r k}

theorem end_order (D : (V.planeAtlas hf).Splitting) (h : Matches D.frame B)
    (he : Select V.label p e) (s : Rows r k) (q : Pole P) :
    ∃ C : ℝ, ∀ᶠ t in 𝓝[≠] (0:ℂ), ‖t‖^((width r P.card+1)*(3*k)) *
      FlagDegree.value (minor B e s) (metric D.frame B e) (q.back t) ≤ C := by
  let F : Global V hf := D.frame
  let E := V.endBasis hf q
  let G := E.G
  let a := fun t : ℂ => t/q.scale
  let z := fun t => logParameter G.k 1 (Complex.log (a t))
  let U := fun t => F.reverse (.inr q) (q.back t) * phase G.D.L (logCoord (a t))
  let H := V.flatFrame ((f ∘ q.back) ∘ param 0 q.radius.r G.k) G.A
  let Y := fun t => diskFrame H G.k 1 (a t)
  have hU : Mild U (width r P.card+1) :=
    (reverse_bound D q).mul ((phase_bound G.D).scale q.scale_ne)
  have hG := G.bounds.ramified
  obtain ⟨C,hC⟩ := test_order hG.pos hG.horizontal he q.scale_ne hU s
  refine ⟨C,?_⟩
  filter_upwards [hC,q.near_back,(tendsto_div_puncture q.scale_ne).eventually eventually_disk]
    with t ht hq hu
  let A := G.A (z t)
  have hz : z t ∈ upper := logParameter_mem hG.pos 1 (by rw [Complex.exp_log hu.1]; exact hu.2.le)
  have hy : param 0 q.radius.r G.k (z t) = t := by
    unfold z
    rw [param_logParameter 0 q.radius.r hG.pos.ne',Complex.exp_log hu.1]
    rw [← q.param_back,q.powerDisk_param,q.u_back]
  have hY : Y t = A.l * V.H (f (q.back t)) (f (q.back t)) := by
    change A.l * V.H (f (q.back (param 0 q.radius.r G.k (z t)))) (f (q.back (param 0 q.radius.r G.k (z t)))) = _
    rw [hy]
  have hi : ∀ v u, pairing (V.Q E.x) (A.l.mulVec v) (A.l.mulVec u) = pairing (V.Q (f (q.back t))) v u := by
    obtain ⟨γ,hγ⟩ := (G.flat _ hz).1
    have hg := V.transportChange_isometry γ
    rw [hγ] at hg
    simpa only [Function.comp_apply,hy,M.value_point] using hg
  have hh : U t * A.l = (F.F (q.back t))⁻¹ := by
    have hu : phase G.D.L (logCoord (a t)) * A.l = (E.B (q.back t))⁻¹ := by
      rw [Variation.EndBasis.B,Function.comp_apply,G.inv_diskBasis,q.param_back]
      rfl
    change (F.F (q.back t))⁻¹ * E.B (q.back t) * _ * _ = _
    rw [mul_assoc,hu,mul_assoc,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (E.det _)),mul_one]
  have hi' := h.test he hq.2 s A hi (H := Y) (U := U) (t := t) (hG.horizontal _ hz).1.basis
    (by rw [hY]) hh
  rw [FlagDegree.value,hi']
  exact ht

end
end ZilberPink.Coordinates.FlagDegree
