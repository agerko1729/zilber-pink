import ZilberPink.RelativeLaws

/-!
# Uniform integrability along two Cauchy families
-/

namespace ZilberPink.Transport

open Function Set Filter
open scoped Topology
noncomputable section

namespace RelativeLaws
variable {X : Type*} [PseudoMetricSpace X] (P : RelativeLaws X)

open MeasureTheory
variable {I : Type*} {l : Filter I} {a b : I → X}

theorem tail_le_second (A : Law) (u : ℝ) : A.quadraticTail u ≤ A.second :=
  integral_mono (A.tail_integrable u) A.sq_integrable (fun x => by
    change (if u < |x| then x^2 else 0) ≤ x^2
    split_ifs
    · exact le_rfl
    exact sq_nonneg _)

theorem uniform (h : ∀ ε : ℝ, 0 < ε → ∃ c d : X,
    ∀ᶠ i in l, dist (a i) c ^ 2 < ε ∧ dist (b i) d ^ 2 < ε) :
    SmallTails l (fun i => P.law (a i) (b i)) := by
  intro ε hε
  let r := ε/136
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨c,d,hc⟩ := h r hr
  obtain ⟨L,hd⟩ := (P.law c d).smallTails_const (l := l) r hr
  refine ⟨16*L,?_⟩
  filter_upwards [hc,hd] with i hi hj
  have h₁ := (P.split (a i) c (b i)).tail _ _ _ (s := 4*L) (by positivity)
  have h₂ := (P.split c d (b i)).tail _ _ _ (s := L) (by positivity)
  have h₃ := tail_le_second (P.law (a i) c) (4*L)
  have h₄ := tail_le_second (P.law d (b i)) L
  rw [P.second] at h₃ h₄
  rw [dist_comm d] at h₄
  rw [Nat.cast_mul,Nat.cast_ofNat,show 16*(L:ℝ) = 4*(4*L) by ring]
  unfold r at hi hj
  linarith only [h₁,h₂,h₃,h₄,hi.1,hi.2,hj]

end RelativeLaws

end
end ZilberPink.Transport
