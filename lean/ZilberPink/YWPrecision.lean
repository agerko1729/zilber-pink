import ZilberPink.Energy.Family

/-!
# Lifting when the initial energy varies

Polynomial upper bounds for the energy and its reciprocal
suffice. This avoids an initial compact interval independent
of the sequence.
-/

namespace ZilberPink.Energy

open Filter Asymptotics MulAction

theorem precision_variable (c : Constants) (b : Parameters) {P : ℝ}
    (h : BoundedBy b P P⁻¹ P) :
    c.precision * b.h * b.X * Real.sqrt b.X ≤ 15625 * c.precision * P ^ 25 := by
  have hP : 1 ≤ P := b.hd.trans h.d
  have hk : 0 < P := zero_lt_one.trans_le hP
  have hc := c.precision_pos
  calc
    _ ≤ c.precision * ((1 + 4 * P) ^ 3 / P⁻¹) ^ 2 * P ^ 17 :=
      precision_le_polynomial c b (by positivity) h
    _ ≤ c.precision * ((5 * P) ^ 3 * P) ^ 2 * P ^ 17 := by
      rw [div_inv_eq_mul]
      have hh : 1 + 4 * P ≤ 5 * P := by linarith
      gcongr
    _ = _ := by ring

theorem eventual_variable_precision {ι : Type*} {l : Filter ι} {m D : ι → ℝ}
    (c : Constants) {b : ι → Parameters} {C : ℝ} {n : ℕ}
    (hm : Tendsto m l atTop) (hD : ∀ᶠ i in l, 1 ≤ D i)
    (ho : (fun i => Real.log (D i)) =o[l] (fun i => Real.log (m i)))
    (hC : 0 < C) (hb : ∀ᶠ i in l, BoundedBy (b i) (C * D i ^ n) (C * D i ^ n)⁻¹ (C * D i ^ n)) :
    ∀ᶠ i in l, c.precision * (b i).h * (b i).X * Real.sqrt (b i).X < m i := by
  have hc := c.precision_pos
  let F := 15625 * c.precision * C ^ 25
  have hF : 0 < F := by unfold F; positivity
  filter_upwards [hb, subpower_eventually hm hD ho F hF (n * 25)] with i hb' hm'
  calc
    _ ≤ _ := precision_variable c (b i) hb'
    _ = F * D i ^ (n * 25) := by rw [mul_pow, pow_mul]; unfold F; ring
    _ < _ := hm'

theorem eventual_variable_lifting {ι : Type*} {l : Filter ι} {m' : ι → ℕ} {D : ι → ℝ}
    {G' F' Ω' : ι → Type*} [∀ i, Group (G' i)] [∀ i, Group (F' i)]
    [∀ i, MeasurableSpace (Ω' i)] (J' : (i : ι) → Subgroup (G' i))
    [∀ i, MulDistribMulAction (J' i) (F' i)]
    {S' : (i : ι) → Set (G' i)} {χ' : (i : ι) → TraceFunction (F' i) ℤ}
    {c : Constants} {b' : ι → Parameters} {C : ℝ} {n r : ℕ}
    (hm : Tendsto (fun i => (m' i : ℝ)) l atTop) (hD : ∀ᶠ i in l, 1 ≤ D i)
    (ho : (fun i => Real.log (D i)) =o[l] (fun i => Real.log (m' i : ℝ)))
    (hC : 0 < C)
    (hb : ∀ᶠ i in l, BoundedBy (b' i) (C * D i ^ n) (C * D i ^ n)⁻¹ (C * D i ^ n))
    (hdata : ∀ᶠ i in l, Nonempty (FamilyData (J' i) (Ω' i) (S' i) (m' i) r (χ' i) (b' i) c)) :
    ∀ᶠ i in l, reducedStabilizer (J' i) (m' i) (χ' i) = stabilizer (J' i) (χ' i) ∧
      (orbit (J' i) (χ' i)).Finite ∧
      (orbit (J' i) (χ' i)).ncard = (orbit (J' i) (reduce (m' i) (χ' i))).ncard := by
  filter_upwards [hdata, eventual_variable_precision c hm hD ho hC hb] with i hu hp
  obtain ⟨u⟩ := hu
  exact u.lift hp

end ZilberPink.Energy
