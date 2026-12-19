import ZilberPink.FineLiftBound
import ZilberPink.DiskObstructionBox

/-!
# A subpower bound for all fibers above the fine ball
-/

namespace ZilberPink.Precision.Locus.MaximalSystem

open Coordinates Filter Metric Separation
open scoped Topology
noncomputable section

variable {n : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g κ : ℝ} {x : ℕ → Vec n}

def FineDegree (N : MaximalSystem L u x) (a : ℕ) (j : Fin (dimension N.s) ↪ Fin n) (R : ℝ) (b : ℕ) : Prop :=
  ∀ z ∈ ball (x a ∘ j) R, ∃ S : Finset (Vec n), S.card ≤ b ∧
    ∀ y ∈ PrimeChart.locus (N.prime a), y ∘ j = z → y ∈ S

theorem exists_fineDegree (N : MaximalSystem L u x) {j : Fin (dimension N.s) ↪ Fin n}
    (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop) (hm : ∀ i, Moderate L u g (fun a => x a i))
    (hj : IndependentResidue L u g (fun a => x a ∘ j)) (hκ : g < κ) :
    ∃ b : ℕ → ℕ, Subpower L b u ∧ ∀ᶠ a in (L : Filter ℕ), 0 < b a ∧ N.FineDegree a j (fineRadius u κ a) (b a) := by
  choose p hp he using N.fine_relation hu hm hj hκ
  obtain ⟨b,hb,h⟩ := exists_common_budget (p:=fun a i => p i a) hu.2 hp
  refine ⟨fun a => max 1 (b a^n),(subpower_const hu.2 1).max (hb.pow n),?_⟩
  filter_upwards [h,eventually_all.mpr he] with a h he
  obtain ⟨K,fK,D,_,_,_,hp⟩ := h
  refine ⟨by omega,fun z hz => ?_⟩
  let S := Fintype.piFinset fun i => (specializeHead (p i a) z).roots.toFinset
  refine ⟨S,?_,fun y hy hy' => ?_⟩
  · unfold S
    rw [Fintype.card_piFinset]
    calc
      _ ≤ ∏ _ : Fin n, b a := Finset.prod_le_prod' fun i _ => (Multiset.toFinset_card_le _).trans
        ((Polynomial.card_roots' _).trans ((DiskObstruction.specialize_degree _ _).trans (hp i).1))
      _ ≤ _ := by simp
  refine Fintype.mem_piFinset.mpr fun i => Multiset.mem_toFinset.mpr ((Polynomial.mem_roots ((he i).1 z hz)).mpr ?_)
  rw [← hy']
  exact (he i).2 y hy

end
end ZilberPink.Precision.Locus.MaximalSystem
