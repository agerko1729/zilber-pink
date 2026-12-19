import ZilberPink.FineGap
import ZilberPink.AASGap

/-!
# Equations for every coordinate above a fine polydisk

The equations have subpower degree and arithmetic cost.
No specialization over the polydisk is the zero polynomial.
-/

namespace ZilberPink.Precision.Locus

open Filter Metric Coordinates Separation MvPolynomial
open scoped Topology
noncomputable section

variable {n : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {x : ℕ → Vec n}
    (N : MaximalSystem L u x)

namespace MaximalSystem

variable {κ : ℝ} {j : Fin (dimension N.s) ↪ Fin n}
    (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    (hm : ∀ i, Moderate L u g (fun a => x a i)) (hj : IndependentResidue L u g (fun a => x a ∘ j))

include hu hm hj

theorem fine_relation (hκ : g < κ) (i : Fin n) :
    ∃ p : ℕ → JetRing (dimension N.s + 1), LowHeight L u p ∧
      ∀ᶠ a in (L : Filter ℕ),
        (∀ v ∈ ball (x a ∘ j) (fineRadius u κ a), specializeHead (p a) v ≠ 0) ∧
        (∀ y ∈ PrimeChart.locus (N.prime a), (specializeHead (p a) (y ∘ j)).eval (y i) = 0) := by
  obtain ⟨p,hp,he⟩ := N.exists_low_relation hu.2 j (fun _ => X i) (lowHeight_X hu.2 i)
  have hr : NegligibleNorm L u g (fineRadius u κ) := by simpa only [one_mul] using negligible_fineRadius hu hκ 1
  have hh : ∀ᶠ a in (L : Filter ℕ), ∀ v ∈ ball (x a ∘ j) (fineRadius u κ a), specializeHead (p a) v ≠ 0 := by
    apply eventually_ball_of_negligible hr
    intro v hv
    have hi : IndependentResidue L u g v := by
      intro q hq hn
      apply hj q hq
      have ht := (hq.eval hu (z := fun a => x a ∘ j) (fun i => hm (j i)) ((negligibleNorm_vec hu).mp hv)).2
      simpa only [sub_add_cancel] using ht.add hu hn
    exact hi.specialize_ne hp (he.mono fun _ h => h.1)
  refine ⟨p,hp,?_⟩
  filter_upwards [hh,he] with a hh he
  refine ⟨hh,fun y hy => ?_⟩
  have h := he.2 y hy
  rw [eval_X,eval_eq_eval_mv_eval'] at h
  exact h

end MaximalSystem
end
end ZilberPink.Precision.Locus
