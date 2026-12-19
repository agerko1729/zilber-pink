import ZilberPink.ReachableTests

/-!
# Reaching a subpower algebraic tuple by a path in the prescribed region
-/

namespace ZilberPink.Precision.Locus

open Filter Coordinates MvPolynomial PrimeChart Separation RealSampling
open scoped Topology
noncomputable section

variable {n : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {x y : ℕ → Vec n} {P : ℕ → Finset (JetRing (n+n))}

theorem Chart.joined_prime {q : PolyField n} {s : Finset (Fin n)} {v w : Vec n} (A : Chart s q v)
    {U : Set (Vec n)} (ho : IsOpen U) (h : JoinedIn (regularRegion s q U) v w) :
    JoinedIn (regularRegion s q U ∩ PrimeChart.locus A.prime) v w := by
  have hv := h.source_mem
  obtain ⟨γ,hγ⟩ := h
  have hc := (isPreconnected_range γ.continuous).subset_connectedComponentIn
    (show v ∈ Set.range γ from ⟨0,γ.source⟩)
    (show Set.range γ ⊆ regularRegion s q U from by rintro _ ⟨t,rfl⟩; exact hγ t)
  exact ⟨γ,fun t => ⟨hγ t,(A.region_component ho hv (hc (Set.mem_range_self t))).2⟩⟩

theorem MaximalSystem.exists_reachable_sample (N : MaximalSystem L u x) (hu : Tendsto u (L : Filter ℕ) atTop)
    (hP : LowHeightList L u P) (hx : ∀ᶠ a in (L : Filter ℕ), x a ∈ positive (P a)) :
    ∃ y, Small L u y ∧ ∀ᶠ a in (L : Filter ℕ),
      JoinedIn (regularRegion N.s (N.p a) (positive (P a)) ∩ PrimeChart.locus (N.prime a)) (x a) (y a) := by
  have hz : ∀ᶠ a in (L : Filter ℕ), x a ∈ regularRegion N.s (N.p a) (positive (P a)) :=
    (hx.and N.system.zero).mono fun a h => ⟨h.1,N.det a,h.2⟩
  have ht := low_insert hu (low_normTest hu ((N.low_jac hu).det hu)) hP
  have he : LowHeightList L u (fun a => regionEquations N.s (N.p a)) :=
    lowHeightList_image hu _ (fun i : N.s => (N.system.low i).rename (Fin.castAddEmb n))
  have hG : LowHeightList L u (fun _ => (∅ : Finset (JetRing (n+n)))) :=
    lowHeightList_of_tests hu (subpower_const hu 1) (.of_forall fun _ => by simp)
  obtain ⟨y,hy,h⟩ := exists_complex_sample hu he hG ht (by simpa only [region_piece] using hz)
  refine ⟨y,hy,?_⟩
  filter_upwards [hz,h] with a hz hh
  rw [← region_piece] at hh
  have ho := isOpen_positive (P a)
  exact (N.chart a).joined_prime ho ((N.chart a).region_component ho hz hh).1

end
end ZilberPink.Precision.Locus
