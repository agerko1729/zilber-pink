import ZilberPink.PointSectorExceptional
import ZilberPink.ResolvedComparisons

/-!
# Dyadic height comparisons at selected arithmetic points

At any fixed reference point the comparison restricted
to an arbitrary collection of arithmetic points is
equivalent to their polynomial intrinsic height bound.
-/

namespace ZilberPink.Coordinates.Variation

open Filter Set Precision
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X] {n r : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r}

variable {I : Ultrafilter ℕ} {u : ℕ → ℕ} {A : Set X} {Z : ℕ → Subvariety X}

def ArithmeticPointComparison (V : Variation M r) (z : X) (A : Set X) : Prop :=
  ∀ (I : Ultrafilter ℕ) (u : ℕ → ℕ) (x : ℕ → X), (I : Filter ℕ) ≤ atTop → Tendsto u (I : Filter ℕ) atTop →
    (∀ i, x i ∈ A ∧ Chow.DefinedOverAlgebraics M.chow (M.pointsOf x i : Set X)) →
      Subpower I (M.chartCost ∘ M.pointsOf x) u → V.ComparedMarkings z I u (M.pointsOf x)

theorem ArithmeticPointComparison.heights {z : X} (h : V.ArithmeticPointComparison z A) (hs : M.Smooth) :
    V.ArithmeticPointHeightBound A := by
  classical
  by_contra hn
  have he (N : ℕ) : ∃ x ∈ A, Chow.DefinedOverAlgebraics M.chow (M.pointsOf (fun _ => x) 0 : Set X) ∧
      (2+M.chartCost (M.pointsOf (fun _ => x) 0))^N < V.intrinsicHeight (M.pointsOf (fun _ => x) 0) := by
    by_contra! hh
    exact hn ⟨N,hh⟩
  choose x hx hA he using he
  let Z := M.pointsOf x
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
  obtain ⟨s,hs'⟩ := ((h I u x hI hu (fun i => ⟨hx i,hA i⟩) hc).detected hu).marked_height hu
  obtain ⟨C,hC⟩ := V.intrinsicHeight_le_mark hs z
  obtain ⟨i,hi⟩ := (((subpower_const hu C).mul hs') 1).exists
  rw [pow_one] at hi
  exact (he i).not_ge ((hC _ (s i)).trans hi)

theorem ArithmeticPointHeightBound.comparison (h : V.ArithmeticPointHeightBound A)
    (hs : M.Smooth) (hM : M.StableOverAlgebraics) (z : X) : V.ArithmeticPointComparison z A := by
  obtain ⟨N,hN⟩ := h
  obtain ⟨d,hd⟩ := V.exists_mark_of_intrinsic_height hs hM z
  intro I u x _ hu hx hc
  choose s hs' using fun i => hd _ (hx i).2
  have hb := ((subpower_const hu 2).add hu hc).pow (d+N)
  have ha : Subpower I (fun i => (s i).height) u := by
    apply DyadicOrbit.ShortRows.subpower_of_le hb
    refine .of_forall fun i => ?_
    change (s i).height ≤ (2+M.chartCost (M.pointsOf x i))^(d+N)
    rw [pow_add]
    exact (hs' i).trans (Nat.mul_le_mul_left _ (hN _ (hx i).1 (hx i).2))
  exact comparedMarkings_of_local_group s (fun i => (s i).dyadic)
    (.of_forall fun i => ⟨le_rfl,by simp⟩) (markers_of_marked_height s ha _)

theorem arithmeticPointComparison_iff_heights (V : Variation M r)
    (hs : M.Smooth) (hM : M.StableOverAlgebraics) (z : X) (A : Set X) :
    V.ArithmeticPointComparison z A ↔ V.ArithmeticPointHeightBound A :=
  ⟨fun h => h.heights hs,fun h => h.comparison hs hM z⟩

end
end ZilberPink.Coordinates.Variation
