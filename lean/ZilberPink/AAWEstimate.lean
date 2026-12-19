import ZilberPink.AAWLocal
import ZilberPink.AAQPrime

/-!
# Exact content of the intrinsic height estimate

On arithmetic subvarieties, subpower chart cost supplies low cuts
of the prescribed format. Testing all growing scales is equivalent
to a simultaneous polynomial bound in the chart cost.
-/

namespace ZilberPink.Coordinates

open Set Filter Separation Precision

variable {X : Type} [TopologicalSpace X] {n r : ℕ} (M : ProjectiveModel X n)

theorem ProjectiveModel.hasLowCuts_of_subpower_chartCost {I : Ultrafilter ℕ} {u : ℕ → ℕ}
    {Z : ℕ → Subvariety X} (hu : Tendsto u (I : Filter ℕ) atTop)
    (hd : ∀ a, Chow.DefinedOverAlgebraics M.chow (Z a : Set X))
    (hb : Subpower I (M.chartCost ∘ Z) u) : M.HasLowCuts I u Z := by
  classical
  have hZ (a) : Z a ∈ M.chartBounded (M.chartCost (Z a)) := (M.chartCost_le_iff (hd a) _).mp le_rfl
  choose i E hne hE hc using (show ∀ a, ∃ (j : Fin n) (F : Finset (JetRing n)),
    (∃ y ∈ (Z a : Set X), M.rep y j ≠ 0) ∧ (∀ p ∈ F, p ∈ tests (Fin n) (M.chartCost (Z a))) ∧
      Z a ∈ maximalMembers (inside (M.chartCut j F)) from hZ)
  have hj : ∀ᶠ a in (I : Filter ℕ), ∃ j, i a = j := .of_forall fun a => ⟨i a,rfl⟩
  obtain ⟨j,hj⟩ := Ultrafilter.eventually_exists_iff.mp hj
  have hm : ∀ᶠ a in (I : Filter ℕ), Z a ∈ maximalMembers (inside (M.chartCut j (E a))) :=
    hj.mono fun a ha => ha ▸ hc a
  obtain ⟨x,hx⟩ := M.exists_avoidsTests (u := u) (j := j) (Z := Z) (hj.mono fun a ha => ha ▸ hne a)
  obtain ⟨N⟩ := Locus.exists_maximalSystem hu (M.chart j ∘ x)
  have he := hx.component N hu (lowHeightList_of_tests hu hb (.of_forall hE)) hm
  exact ⟨j,N.s,N.p,N.system.low,(hx.mem.and he).mono fun a h => ⟨⟨x a,h.1⟩,h.2⟩⟩

namespace Variation

variable {M} [IrreducibleSpace X] (V : Variation M r) (A : Set X)

theorem hasIntrinsicEstimate_iff_polynomial :
    V.HasIntrinsicEstimate A ↔ ∃ N : ℕ, ∀ Z : Subvariety X, (Z : Set X) ⊆ A →
      Chow.DefinedOverAlgebraics M.chow (Z : Set X) → V.intrinsicHeight Z ≤ (2 + M.chartCost Z)^N := by
  constructor
  · intro h
    by_contra! hn
    choose Z hz hd he using hn
    let I : Ultrafilter ℕ := Ultrafilter.of atTop
    have hI : (I : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
    let u := fun i => (2 + M.chartCost (Z i))^i
    have hu : Tendsto u (I : Filter ℕ) atTop := by
      apply tendsto_atTop.mpr
      intro b
      filter_upwards [(eventually_ge_atTop b).filter_mono hI] with i hi
      exact (hi.trans Nat.lt_two_pow_self.le).trans (Nat.pow_le_pow_left (Nat.le_add_right ..) _)
    have hc : Subpower I (M.chartCost ∘ Z) u := by
      intro k
      filter_upwards [(eventually_ge_atTop k).filter_mono hI] with i hi
      change M.chartCost (Z i)^k ≤ (2 + M.chartCost (Z i))^i
      exact (Nat.pow_le_pow_left (Nat.le_add_left _ 2) k).trans (Nat.pow_le_pow_right (by omega) hi)
    have hlow := M.hasLowCuts_of_subpower_chartCost hu hd hc
    obtain ⟨i,hi⟩ := (h I u Z hI hu (fun i => ⟨hz i,hd i⟩) hlow hc 1).exists
    rw [pow_one] at hi
    exact (he i).not_ge hi
  rintro ⟨N,hh⟩ I u Z _ hu hz _ hc
  have h := ((subpower_const hu 2).add hu hc).pow N
  intro k
  exact (h k).mono fun i hi => (Nat.pow_le_pow_left (hh (Z i) (hz i).1 (hz i).2) k).trans hi

end Variation
end ZilberPink.Coordinates
