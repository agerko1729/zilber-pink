import ZilberPink.KummerProjection

/-!
# One sequence for all admissible polynomial covers

The simultaneous projected packets always exist.
When two lifts encode the complete sheet point
equivariantly, they preserve that point as well.
-/

namespace ZilberPink.Precision.Locus

open Filter Metric Coordinates Separation MvPolynomial
open scoped Topology
noncomputable section

variable {n : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {x : ℕ → Vec n}
    (N : MaximalSystem L u x)


namespace MaximalSystem

variable {j : Fin (dimension N.s) ↪ Fin n} {κ C : ℝ}

theorem exists_simultaneous_return (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    (hm : ∀ i, Moderate L u g (fun a => x a i))
    (hj : IndependentResidue L u g (fun a => x a ∘ j)) (hκ : g < κ)
    (hF : ∀ᶠ a in (L : Filter ℕ), Nonempty (N.FineSheet a j (fineRadius u κ a)))
    (hd : dimension N.s = 1) (i : Fin (dimension N.s)) (hx : ∀ᶠ a in (L : Filter ℕ), ‖x a (j i)‖ ≤ C) :
    ∃ (y : ℕ → Vec n) (d h : ℕ → ℕ) (ε : ℝ), N.FineReturn κ j y ∧ 0 < ε ∧
      ∀ᶠ a in (L : Filter ℕ), ArithmeticCost (y a) (d a) (h a) ∧
        (d a:ℝ)*(h a+(u a:ℝ)^ε) ≤ (fineScale u κ a)^(1-ε) ∧
        LineApprox.Simultaneous (y a (j i)) (h a+(u a:ℝ)^ε) ((fineScale u κ a)^(1-ε)) ∧
        LineApprox.FullPackets (y a) (y a (j i)) (h a+(u a:ℝ)^ε) ((fineScale u κ a)^(1-ε)) := by
  classical
  obtain ⟨δ,hδ,hp⟩ := LineApprox.simultaneous_projection hu (fun i => hm (j i)) hj hκ hd i hx
  obtain ⟨c,hc,hl⟩ := N.exists_relativeLift hu hm hj hκ
  have hc' := ((subpower_const hu.2 1).add hu.2 hc).pow 2
  let ε := δ/2
  let S := fun a (y : Vec n) (d h : ℕ) => N.OverFine κ j a y ∧ ArithmeticCost y d h ∧
    (d:ℝ)*(h+(u a:ℝ)^ε) ≤ (fineScale u κ a)^(1-ε) ∧
      LineApprox.Simultaneous (y (j i)) (h+(u a:ℝ)^ε) ((fineScale u κ a)^(1-ε))
  have hw (a) : ∃ y d h, (∃ y d h, S a y d h) → S a y d h := by
    by_cases h : ∃ y d h, S a y d h
    · obtain ⟨y,d,h,h'⟩ := h
      exact ⟨y,d,h,fun _ => h'⟩
    exact ⟨0,0,0,fun h' => (h h').elim⟩
  choose y d h hw using hw
  have he : ∀ᶠ a in (L : Filter ℕ), S a (y a) (d a) (h a) := by
    filter_upwards [hF,hp,hl,hu.2.eventually (eventually_ge_atTop 1),
      subpower_fineScale hu.2 (hu.1.trans_lt hκ) hc' (half_pos hδ)] with a hF hp hl ha hc
    apply hw
    obtain ⟨F⟩ := hF
    obtain ⟨t,d,h,ht,ha',hb,hs⟩ := hp
    refine ⟨F.lift t,d*c a,c a*(1+h),⟨F,t,ht,rfl⟩,F.lift_arithmeticCost hl ht ha',?_⟩
    rw [show F.lift t (j i) = t i from congrFun (F.projects _ ht) i]
    push_cast at hc
    have ha' : (1:ℝ) ≤ u a := by exact_mod_cast ha
    exact LineApprox.lift_budget (Real.rpow_pos_of_pos (zero_lt_one.trans_le ha') _) ha' hδ hc hb hs
  refine ⟨y,d,h,ε,he.mono fun _ h => h.1,half_pos hδ,?_⟩
  filter_upwards [he] with a he
  exact ⟨he.2.1,he.2.2.1,he.2.2.2,he.2.2.2.fullPackets he.2.1⟩

end MaximalSystem
end
end ZilberPink.Precision.Locus
