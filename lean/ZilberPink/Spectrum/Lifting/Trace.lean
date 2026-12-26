import ZilberPink.Spectrum.Lifting.Expansion
import ZilberPink.Spectrum.Lifting.FinitePlaces

/-!
# Trace estimates for local residuals

In §A6 of OpenAI's *Adelic comparison for tensors and Hodge filtrations*,
the distinguished lift approximates the action on the full input.
At the other lifts, only the residual after subtracting the selected
terms must be small. At finite places integrality of the coefficients
survives the unnormalized trace.
-/

namespace ZilberPink.Spectrum.Lift
open NumberField TraceCover
noncomputable section
variable {K L : Type*} [Field K] [Field L] [Algebra K L]

theorem trace_error [NumberField K] [NumberField L] (v : InfinitePlace K) (h : ℕ)
    {n r : ℕ} (hn : 0 < n) (hr : (r:ℝ) ≤ Real.exp n)
    (hd : (Module.finrank K L:ℝ) ≤ Real.exp n) (Q Z : Fin r → L) (q : Fin r → K)
    (hf : ∀ i, ‖lift L v (first K L) (Q i) - v.embedding (q i)‖ ≤ Real.exp (-((h:ℝ)+10)*n))
    (ho : ∀ i j, j ≠ first K L → ‖lift L v j (Q i - Z i)‖ ≤ Real.exp ((3-((h:ℝ)+10))*n)) :
    ‖v.embedding (Algebra.trace K L (∑ i, Q i) - ∑ i, q i) -
      ∑ j ∈ Finset.univ.erase (first K L), lift L v j (∑ i, Z i)‖ ≤ ((2:ℝ)^((h+2)*n))⁻¹ := by
  let u j i := if j = first K L then v.embedding (q i) else lift L v j (Z i)
  have hu : (∑ j, ∑ i, u j i) = v.embedding (∑ i, q i) +
      ∑ j ∈ Finset.univ.erase (first K L), lift L v j (∑ i, Z i) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (first K L))]
    congr 1
    · simp only [u, if_true, map_sum]
    exact Finset.sum_congr rfl fun j hj => by simp only [u, if_neg (Finset.mem_erase.mp hj).1, map_sum]
  let B := Real.exp ((3-((h:ℝ)+10))*n)
  have he j i : ‖lift L v j (Q i) - u j i‖ ≤ B := by
    by_cases hj : j = first K L
    · subst j
      simp only [u, if_true]
      exact (hf i).trans (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg n)))
    simpa only [u, if_neg hj, map_sub] using ho i j hj
  rw [map_sub, trace_sum, sub_sub, ← hu]
  simp only [map_sum, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ _ : Fin (Module.finrank K L), ∑ _ : Fin r, B :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ =>
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => he j i))
    _ ≤ Real.exp n * (Real.exp n * B) := by
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      gcongr
    _ ≤ Real.exp (-(((h+2)*n:ℕ):ℝ)) := by
      unfold B
      rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
      push_cast
      apply le_of_lt
      linarith only [show (0:ℝ) < n from Nat.cast_pos.mpr hn]
    _ ≤ _ := by
      rw [Real.exp_neg]
      apply inv_anti₀ (by positivity)
      have he' : (2:ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp 1]
      simpa only [← Real.exp_nat_mul, mul_one] using pow_le_pow_left₀ (by norm_num) he' ((h+2)*n)

variable {α : Type*} [Fintype α]

/-- Integrality is imposed on the coefficients. The inputs can be fractional. -/
def IntegralForm (f : (α → K) → L) : Prop :=
  ∃ c : α → 𝓞 L, ∀ x, f x = ∑ i, (c i:L) * algebraMap K L (x i)

namespace IntegralForm
variable {f : (α → K) → L}

theorem sub (hf : IntegralForm f) (x y : α → K) : f x - f y = f (x - y) := by
  obtain ⟨c, hc⟩ := hf
  simp only [hc, Pi.sub_apply, map_sub, mul_sub, Finset.sum_sub_distrib]

theorem sum {β : Type*} [Fintype β] {g : β → (α → K) → L} (hg : ∀ j, IntegralForm (g j)) :
    IntegralForm (fun x => ∑ j, g j x) := by
  choose c hc using hg
  refine ⟨fun i => ∑ j, c j i, fun x => ?_⟩
  simp only [hc, RingOfIntegers.coe_eq_algebraMap, map_sum, Finset.sum_mul]
  exact Finset.sum_comm

theorem scale (hf : IntegralForm f) (a : 𝓞 L) : IntegralForm (fun x => (a:L) * f x) := by
  obtain ⟨c, hc⟩ := hf
  refine ⟨fun i => a * c i, fun x => ?_⟩
  simp only [hc, RingOfIntegers.coe_eq_algebraMap, map_mul, Finset.mul_sum, mul_assoc]

theorem trace [NumberField K] [NumberField L] (hf : IntegralForm f) :
    IntegralForm (fun x => Algebra.trace K L (f x)) := by
  obtain ⟨c, hc⟩ := hf
  refine ⟨fun i => ⟨Algebra.trace K L (c i:L), Algebra.isIntegral_trace (c i).property⟩, fun x => ?_⟩
  simp only [hc, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm, ← Algebra.smul_def, map_smul, smul_eq_mul, mul_comm]
  rfl

theorem bound [NumberField K] {g : (α → K) → K} (hg : IntegralForm g) (w : FinitePlace K)
    {x : α → K} {A : ℝ} (hA : 0 ≤ A) (hx : ∀ i, w (x i) ≤ A) : w (g x) ≤ A := by
  obtain ⟨c, hc⟩ := hg
  rw [hc]
  by_cases hs : (Finset.univ : Finset α).Nonempty
  · refine (IsNonarchimedean.apply_sum_le_sup w.add_le hs).trans (Finset.sup'_le _ _ fun i _ => ?_)
    rw [map_mul]
    exact (mul_le_of_le_one_left (w.val.nonneg _) (FinitePatch.integral_le w (c i))).trans (hx i)
  rw [Finset.not_nonempty_iff_eq_empty.mp hs, Finset.sum_empty, map_zero]
  exact hA

end IntegralForm

variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} (D R : Raw ι K) (P : Blocks n)

theorem action_integral (u : Entry D R P → 𝓞 L) (x : (D.power n).Index) :
    IntegralForm (fun v : (R.power n).Index → K =>
      action D R P (fun j => (u j:L)) (fun i => algebraMap K L (v i)) x) := by
  refine ⟨fun i => ∏ j, u (address D R P x i j), fun v => ?_⟩
  simp only [action, RingOfIntegers.coe_eq_algebraMap, map_prod]
  exact Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem expansion_integral (θ : ℝ) (orig lifted : Entry D R P → 𝓞 L) (a : 𝓞 L) (x : (D.power n).Index) :
    IntegralForm (fun v : (R.power n).Index → K =>
      (a:L) * expansion D R P θ (fun j => (orig j:L)) (fun j => (lifted j:L))
        (fun i => algebraMap K L (v i)) x) := by
  apply IntegralForm.scale
  unfold expansion
  apply IntegralForm.sum
  intro t
  have ht := (action_integral D R P (hybrid D R P orig lifted t.V) x).scale (t.sign:𝓞 L)
  have hu : (fun j => (↑(hybrid D R P orig lifted t.V j):L)) =
      hybrid D R P (fun j => (orig j:L)) (fun j => (lifted j:L)) t.V := by
    funext j
    exact apply_ite (algebraMap (𝓞 L) L) _ _ _
  rw [hu] at ht
  simpa only [RingOfIntegers.coe_eq_algebraMap, map_intCast] using ht

end
end ZilberPink.Spectrum.Lift
