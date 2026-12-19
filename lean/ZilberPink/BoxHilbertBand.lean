import ZilberPink.DiskFineFields

/-!
# Subpower cost of a small polydisk at a gap tuple of exponent zero

The permissible displacement can itself be prescribed exponentially
in any subpower budget. Minimize a joint cost over the different
choices of radius and supporting data.
-/

namespace ZilberPink.Precision.Locus.MaximalSystem

open Coordinates Filter Metric Separation DiskMoments DiskMoments.FieldCover
open scoped Topology
noncomputable section

variable {n q a : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g κ : ℝ} {x : ℕ → Vec n}
variable (N : MaximalSystem L u x)

structure CoarseBox (j : Fin (dimension N.s) ↪ Fin n) (a r D : ℕ) where
  radius : ℝ
  near : 2*dimension N.s*radius ≤ Real.exp (-(r:ℝ))
  sheet : N.FineSheet a j radius
  field : CoeffField
  number : NumberField field
  gaussian : Gaussian.field ≤ field
  degree : Module.finrank ℚ field ≤ D
  support : ℕ
  cost : ℕ
  digits : ℕ
  support_le : support ≤ D
  cost_le : cost ≤ D
  digits_le : digits ≤ D
  controls : ∀ E : CoeffField, field ≤ E → N.FiberSupport a j radius E support
  lift : N.RelativeLift a j radius cost
  fits : 2/(2:ℝ)^digits < radius
  size : ∀ i, ‖x a (j i)‖ + 1 ≤ (2:ℝ)^digits

attribute [instance] CoarseBox.number

theorem exists_coarseBox (hu : Tendsto u (L : Filter ℕ) atTop) (hm : ∀ i, Moderate L u 0 (fun a => x a i))
    (hg : Gap L u 0 x) {r : ℕ → ℕ} (hr : Subpower L r u) :
    ∃ j : Fin (dimension N.s) ↪ Fin n, IndependentResidue L u 0 (fun a => x a ∘ j) ∧
      ∃ D : ℕ → ℕ, Subpower L D u ∧ ∀ᶠ a in (L : Filter ℕ), Nonempty (N.CoarseBox j a (r a) (D a)) := by
  classical
  have hu' : (0:ℝ) ≤ 0 ∧ Tendsto u (L : Filter ℕ) atTop := ⟨le_rfl,hu⟩
  obtain ⟨j,hj,hF⟩ := N.independent_fine_sheets hu' hm hg
  let A := fun a d => Nonempty (N.CoarseBox j a (r a) d)
  have hb (ε : ℝ) (hε : 0 < ε) : ∀ᶠ a in (L : Filter ℕ), ∃ d, A a d ∧ (d:ℝ) ≤ (u a:ℝ)^ε := by
    let κ := ε/2
    have hκ := half_pos hε
    obtain ⟨c,hc,he⟩ := N.exists_fiberSupport hu' hm hj hκ
    obtain ⟨d,hd,hl⟩ := N.exists_relativeLift hu' hm hj hκ
    have hk := tendsto_fineScale hu hκ
    filter_upwards [hF _ hκ,he,hl,(subpower_iff_rpow hu).mp hr _ hκ,(subpower_iff_rpow hu).mp hc ε hε,
      (subpower_iff_rpow hu).mp hd ε hε,hk.eventually fineBits_accuracy,hk.eventually (fineBits_cost zero_lt_one),
      eventually_all.mpr (fun i => hm i κ hκ),fineRadius_le hu hκ 1 (2*dimension N.s)] with a hF he hl hr hc hd hacc hbits hx hnear
    let m := fineBits (fineScale u κ a)
    have hm : (m:ℝ) ≤ (u a:ℝ)^ε := by
      rw [fineScale,← Real.rpow_mul (Nat.cast_nonneg _),show ε/2*(1+1) = ε by ring] at hbits
      change 3*(m:ℝ)+2 ≤ _ at hbits
      linarith [show 0 ≤ (m:ℝ) from Nat.cast_nonneg _]
    have hR : 2*dimension N.s*fineRadius u κ a ≤ Real.exp (-(r a:ℝ)) :=
      hnear.trans (Real.exp_le_exp.mpr (by rw [neg_one_mul]; exact neg_le_neg hr))
    obtain ⟨E,hE,hg,hdeg,hs⟩ := he
    let e := max (c a) (max (d a) m)
    refine ⟨e,⟨⟨_,hR,hF.some,E,hE,hg,hdeg.trans (le_max_left _ _),_,_,_,le_max_left _ _,
      (le_max_left _ _).trans (le_max_right _ _),(le_max_right _ _).trans (le_max_right _ _),hs,hl,hacc.1,
      fun i => (add_le_add_left (hx (j i)) 1).trans hacc.2⟩⟩,?_⟩
    simpa only [e,Nat.cast_max] using max_le hc (max_le hd hm)
  let D := fun a => if h : ∃ d, A a d then Nat.find h else 0
  refine ⟨j,hj,D,(subpower_iff_rpow hu).mpr (fun ε hε => ?_),?_⟩
  · filter_upwards [hb ε hε] with a ha
    obtain ⟨d,hd,he⟩ := ha
    have hh : ∃ d, A a d := ⟨d,hd⟩
    rw [show D a = Nat.find hh from dif_pos hh]
    exact (Nat.cast_le.mpr (Nat.find_min' hh hd)).trans he
  filter_upwards [hb 1 zero_lt_one] with a ha
  obtain ⟨d,hd,-⟩ := ha
  have hh : ∃ d, A a d := ⟨d,hd⟩
  rw [show D a = Nat.find hh from dif_pos hh]
  exact Nat.find_spec hh

end
end ZilberPink.Precision.Locus.MaximalSystem
