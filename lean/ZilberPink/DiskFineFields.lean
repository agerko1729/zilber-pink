import ZilberPink.DiskFineClosure

/-!
# Subpower fields controlling even the conjugate components of the base

It suffices to include the coefficients of one dependence relation
per coordinate and the selected implicit equations.
-/

namespace ZilberPink.Precision.Locus.MaximalSystem

open Coordinates Filter Metric Separation DiskMoments DiskMoments.FieldCover
open scoped Topology
noncomputable section

variable {n q a : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g κ : ℝ} {x : ℕ → Vec n}
    (N : MaximalSystem L u x)

def FiberSupport (a : ℕ) (j : Fin (dimension N.s) ↪ Fin n) (R : ℝ) (E : CoeffField) (b : ℕ) : Prop :=
  let A := Affine.relClosure E (PrimeChart.locus (N.prime a))
  (∀ z ∈ ball (x a ∘ j) R, ∃ S : Finset (Vec n), S.card ≤ b ∧ ∀ y ∈ A, y ∘ j = z → y ∈ S) ∧
  ∀ (F : N.FineSheet a j R) (y : Vec n), y ∈ A → y ∈ ball (x a) (32*((1+dimension N.s)*R)) → F.lift (y ∘ j) = y

theorem exists_fiberSupport {j : Fin (dimension N.s) ↪ Fin n}
    (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop) (hm : ∀ i, Moderate L u g (fun a => x a i))
    (hj : IndependentResidue L u g (fun a => x a ∘ j)) (hκ : g < κ) :
    ∃ D : ℕ → ℕ, Subpower L D u ∧ ∀ᶠ a in (L : Filter ℕ),
      ∃ (E : CoeffField) (_ : NumberField E), Gaussian.field ≤ E ∧ Module.finrank ℚ E ≤ D a ∧
        ∀ J : CoeffField, E ≤ J → N.FiberSupport a j (fineRadius u κ a) J (D a) := by
  choose p hp he using N.fine_relation hu hm hj hκ
  obtain ⟨b,hb,h⟩ := exists_common_budget (p:=fun a i => p i a) hu.2 hp
  obtain ⟨c,hc,h'⟩ := exists_common_budget hu.2 N.system.low
  let k := Module.finrank ℚ Gaussian.field
  refine ⟨fun a => max (k * (b a * c a)) (b a^n),((subpower_const hu.2 k).mul (hb.mul hc)).max (hb.pow n),?_⟩
  filter_upwards [h,h',eventually_all.mpr he] with a h h' he
  obtain ⟨K,fK,d,hk,hd,hd',hp⟩ := h
  obtain ⟨H,fH,l,hh,hl,hl',hq⟩ := h'
  letI := fK
  letI := fH
  let E := Gaussian.field ⊔ (K ⊔ H)
  have hE : Module.finrank ℚ E ≤ k * (b a * c a) := (IntermediateField.finrank_sup_le _ _).trans
    (Nat.mul_le_mul_left _ ((IntermediateField.finrank_sup_le K H).trans (Nat.mul_le_mul hk hh)))
  refine ⟨E,NumberField.of_module_finite ℚ E,le_sup_left,hE.trans (le_max_left _ _),fun J hJ => ?_⟩
  have hK : K ≤ J := le_sup_left.trans (le_sup_right.trans hJ)
  have hH : H ≤ J := le_sup_right.trans (le_sup_right.trans hJ)
  constructor
  · intro z hz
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
    exact Affine.cleared_head K hd hd' (hp i).2 j i (he i).2 (Affine.transfer K hK hy)
  intro F y hy hy'
  refine F.recovers y hy' fun i hi => ?_
  have ht := (F.prime_iff _).mpr (fun t ht => F.equations t ht i hi)
  exact Affine.cleared (S:=PrimeChart.locus (N.prime a)) H hl hl' (hq i).2 (fun w hw => hw _ ht) (Affine.transfer H hH hy)

end
end ZilberPink.Precision.Locus.MaximalSystem
