import ZilberPink.CodimensionTestModular

/-!
# The arithmetic test at each successive codimension
-/

namespace ZilberPink.Legendre.HeckeDivisor

open Set Function Coordinates ModelObj Factors DisjointCusp AffineLine TriangleCusp
noncomputable section
variable {k d : ℕ}

theorem ordinary_dimension (Y : Subvariety (power k).X) : sdim Y ≤ (joint k).V.data.a Y := by
  obtain ⟨l,_,e,ha,_,he⟩ := independent_projection Y
  rw [ha,← (he Y le_rfl).1]
  apply ((sdim_strictMono (power l).smooth.1).monotone (le_whole _)).trans
  change sdim (whole (origin.power line l).X) ≤ (l:ℤ)
  rw [origin.dim_power,origin_dimension,show sdim (whole line.X) = 1 from sdim_whole twice,mul_one,zero_add]

/-- Each relative source codimension has its own range of powers.
The rank loss must strictly exceed the codimension. -/
def ArithmeticStep (d : ℕ) : Prop :=
  ∀ k, 3 ≤ k → d < k → k ≤ 2 * (d+1) → ∀ Y : Subvariety (power k).X,
    Chow.DefinedOverAlgebraics (power k).M.chow (Y : Set (power k).X) →
    (joint k).V.data.a Y = k → (d:ℤ) ≤ sdim Y → sdim Y < k →
    ∃ D : Set (power k).X, IsClosed D ∧ ¬ (Y : Set (power k).X) ⊆ D ∧ ∀ Z ≤ Y,
      Chow.DefinedOverAlgebraics (power k).M.chow (Z : Set (power k).X) →
      sdim Y = sdim Z + d → (joint k).V.data.a Z + d < k → (Z : Set (power k).X) ⊆ D

theorem ArithmeticTest.step (h : ArithmeticTest d) : ArithmeticStep d := by
  intro k hk _ hl Y hY ha _ _
  obtain ⟨D,hD,hn,he⟩ := h k hk hl Y hY ha
  refine ⟨D,hD,hn,fun Z hz hZ hd ht => he Z hz hZ hd.le ?_⟩
  simp only [Variation.source_defect_sdim]
  omega

theorem ArithmeticStep.successor (h : ArithmeticStep (d+1)) (hp : PointEllipticThrough d) :
    ArithmeticTest (d+1) := by
  intro k hk hl Y hY ha
  have hc := CodimensionTest.bounds_of_inputs (((pointEllipticThrough_iff d).mp hp).powers origin k) Y
  obtain ⟨D,hD,hn,he⟩ := hc.arithmetic
  by_cases hi : (↑(d+1) : ℤ) ≤ sdim Y ∧ sdim Y < k
  · obtain ⟨B,hB,hm,hb⟩ := h k hk (by omega) hl Y hY ha hi.1 hi.2
    obtain ⟨hcl,hne⟩ := bounds_join ⟨hD,hn⟩ ⟨hB,hm⟩
    refine ⟨D ∪ B,hcl,hne,fun Z hz hZ hd ht => ?_⟩
    by_cases hu : sdim Y ≤ sdim Z + d
    · exact (he Z hz hZ hu ht).trans subset_union_left
    simp only [Variation.source_defect_sdim] at ht
    exact (hb Z hz hZ (by omega) (by omega)).trans subset_union_right
  refine ⟨D,hD,hn,fun Z hz hZ hd ht => he Z hz hZ ?_ ht⟩
  have hh := ordinary_dimension Z
  have h₀ : 0 ≤ sdim Z := Int.natCast_nonneg _
  simp only [Variation.source_defect_sdim] at ht
  omega

theorem pointEllipticThrough_succ_iff (d : ℕ) :
    PointEllipticThrough (d+1) ↔ PointEllipticThrough d ∧ ArithmeticStep (d+1) :=
  ⟨fun h => ⟨fun A V hp => h A V (by omega),((pointEllipticThrough_iff_arithmetic _).mp h).step⟩,
    fun h => (pointEllipticThrough_iff_arithmetic _).mpr (h.2.successor h.1)⟩

theorem pointEllipticThrough_steps_iff (d : ℕ) :
    PointEllipticThrough d ↔ ∀ c, 1 ≤ c → c ≤ d → ArithmeticStep c := by
  refine ⟨fun h c _ hc => ((pointEllipticThrough_iff_arithmetic c).mp (fun A V hp => h A V (by omega))).step,?_⟩
  induction d with
  | zero =>
    intro _
    exact (pointEllipticThrough_iff_arithmetic 0).mpr (fun _ hk hl => by omega)
  | succ d ih =>
    intro h
    exact (pointEllipticThrough_succ_iff d).mpr ⟨ih (fun c hc hl => h c hc (by omega)),h _ (by omega) le_rfl⟩

theorem pointEllipticThrough_two_iff :
    PointEllipticThrough 2 ↔ ArithmeticTriples ∧ ArithmeticPairs ∧ ArithmeticStep 2 := by
  rw [pointEllipticThrough_succ_iff 1,pointEllipticThrough_one_iff_arithmetic,and_assoc]

end
end ZilberPink.Legendre.HeckeDivisor
