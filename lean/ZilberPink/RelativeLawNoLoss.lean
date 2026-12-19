import ZilberPink.RelativeLawWeak
import ZilberPink.RelativeTailDominate

/-!
# Preserving second moments in the weak limit of relative laws
-/

namespace ZilberPink.Transport.Law

open Function Set Filter
open scoped Topology
noncomputable section

open MeasureTheory

variable {I : Type*} {l : Ultrafilter I} {P : I → Law} {r : ℝ}

theorem no_loss (hr : Tendsto (fun i => (P i).second) l (𝓝 r)) (h : SmallTails l P) :
    ∃ Q : Law, Q.second = r ∧ ∀ b s, Tendsto (fun i => (P i).test b s) l (𝓝 (Q.test b s)) := by
  have he : ∀ᶠ i in (l:Filter I), (P i).second ≤ r+1 :=
    (hr.eventually (gt_mem_nhds (lt_add_one r))).mono fun _ hi => hi.le
  obtain ⟨Q,hQ⟩ := weak_limit he
  have ht := test_limit he hQ
  have hs : TestAgreement l P (fun _ => Q) := by
    intro b s _
    simpa only [sub_self] using (ht b s).sub_const (Q.test b s)
  have hu := hs.second h Q.smallTails_const
  exact ⟨Q,(sub_eq_zero.mp (tendsto_nhds_unique (hr.sub_const Q.second) hu)).symm,ht⟩

theorem first_moment_le_norm (P : Law) : P.firstAbove 0 ≤ Real.sqrt P.second := by
  let m := P.firstAbove 0
  have hd : (∫ x, |x| ∂P.μ) = m := by
    simpa [residual,m,firstAbove] using P.residual_integral_eq (le_refl 0)
  have hi := integral_mono (P.identity_integrable.abs.const_mul (2*m))
    (P.sq_integrable.add (integrable_const (m^2))) (show ∀ x : ℝ, 2*m*|x| ≤ x^2 + m^2 by
      intro x; nlinarith only [sq_nonneg (|x|-m),sq_abs x])
  rw [integral_add' P.sq_integrable (integrable_const _),integral_const_mul,hd] at hi
  simp only [integral_const,probReal_univ,one_smul] at hi
  change 2*m*m ≤ P.second+m^2 at hi
  have he : 0 ≤ P.second := integral_nonneg fun _ => sq_nonneg _
  change m ≤ Real.sqrt P.second
  nlinarith only [hi,Real.sqrt_nonneg P.second,Real.sq_sqrt he]

end
end ZilberPink.Transport.Law
