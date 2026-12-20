import ZilberPink.HeckeDivisorVertical

/-!
# Reduction of divisor finiteness to two arithmetic curve tests

No ambient dimension or input defect bound is needed
for the divisor statement.
-/

namespace ZilberPink.Legendre.HeckeDivisor

open Set Function Coordinates ModelObj Factors DisjointCusp AffineLine TriangleCusp
noncomputable section
variable {I : Type} [Finite I] {S : ModelObj} {f : I → S.X → Space twice}
    {W : WeightedVariation S.M 1} (P : Parameters W (values f)) (hf : ∀ i, S.M.RegularInCharts line.M (f i))

include P hf in
theorem bound_of_arithmetic (h₃ : ArithmeticTriples) (h₄ : ArithmeticPairs) (Y : Subvariety S.X) :
    Bound Y (fun Z => W.V.data.e Z < W.V.data.e Y) := by
  have hc := curveFiniteness_iff_arithmetic.mpr ⟨h₃,h₄⟩
  have he (Z) : Eligible hf Y Z := ⟨fun _ _ hd _ => hc 3 _ hd.le,
    fun _ ha hd _ => finite_pairs_of_finite hd.le ha (hc 4 _ hd.le)⟩
  obtain ⟨A,hA,hn,hs⟩ := bound_eligible hf P Y
  exact ⟨A,hA,hn,fun Z hz hd hh => hs _ hz hd ⟨he Z,hh⟩⟩

include P hf in
theorem finite_of_arithmetic (h₃ : ArithmeticTriples) (h₄ : ArithmeticPairs) (Y : Subvariety S.X) :
    (drops W Y).Finite :=
  (bound_of_arithmetic P hf h₃ h₄ Y).finite

theorem curve_of_divisors {Y : Subvariety S.X} (h : (drops W Y).Finite) (hd : sdim Y ≤ 1) :
    (optima W.V.data.e (inside (Y : Set S.X))).Finite := by
  refine (h.insert Y).subset ?_
  intro Z hz
  by_cases he : Z = Y
  · exact .inl he
  have hl : Z < Y := lt_of_le_of_ne hz.1 he
  have hn : 0 ≤ sdim Z := Int.natCast_nonneg _
  exact .inr ⟨hl.le,by omega,hz.2 Y Subset.rfl hl⟩

def OrdinaryDivisors : Prop :=
  ∀ (k : ℕ) (Y : Subvariety (power k).X), (drops (joint k) Y).Finite

theorem ordinaryDivisors_iff_arithmetic : OrdinaryDivisors ↔ ArithmeticTriples ∧ ArithmeticPairs := by
  refine ⟨fun h => curveFiniteness_iff_arithmetic.mp (fun k Y hd => curve_of_divisors (h k Y) hd),?_⟩
  exact fun h k Y => finite_of_arithmetic (ordinary_decomposition k) (origin.slot_regular line k) h.1 h.2 Y

theorem ordinaryDivisors_iff_period_one : OrdinaryDivisors ↔ PointEllipticThrough 1 :=
  ordinaryDivisors_iff_arithmetic.trans pointEllipticThrough_one_iff_arithmetic.symm

theorem finite_positive_surface {Y : Subvariety S.X} (h : (drops W Y).Finite) (hd : sdim Y ≤ 2) :
    {Z : Subvariety S.X | Z ≤ Y ∧ 0 < sdim Z ∧ W.V.data.e Z < W.V.data.e Y}.Finite :=
  h.subset (by rintro Z ⟨hz,hu,hv⟩;exact ⟨hz,by omega,hv⟩)

end
end ZilberPink.Legendre.HeckeDivisor
