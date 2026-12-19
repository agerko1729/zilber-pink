import ZilberPink.PointSheetDual

/-!
# Arithmetic approximation with a second separation budget

A single center has a sheet controlled by the smaller
budget and separates the tests of both budgets. The larger
budget may depend on a Hodge height.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter Set MvPolynomial Precision Separation
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n : ℕ} (M : ProjectiveModel X n)
    {L : Ultrafilter ℕ} {u : ℕ → ℕ} {Z : ℕ → Subvariety X} {j : Fin n}

variable {M} [IrreducibleSpace X]

theorem StableOverAlgebraics.exists_separatedSheet_two (hM : M.StableOverAlgebraics) :
    ∃ c : ℕ, ∀ᶠ k : ℕ in atTop, ∀ Y ∈ M.chartBounded k, ∀ l ≥ k, ∃ x,
      M.SeparatedSheet Y k (k^c) x ∧ M.SeparatedTests Y l (↑(l^c : ℕ)) x := by
  classical
  let P := fun Y k (d:ℕ) x => M.SeparatedTests Y k d x
  have hm : ∀ Z k a b x, a ≤ b → P Z k a x → P Z k b x :=
    fun _ _ _ _ _ h ht => ht.relax le_rfl (Nat.cast_le.mpr h)
  have hn : ∀ Z k a b x, a ≤ b → M.SeparatedSheet Z k a x → M.SeparatedSheet Z k b x :=
    fun _ _ _ _ _ h ht => ⟨hm _ _ _ _ _ h ht.1,fun j hj hh => (ht.2 j hj hh).mono h⟩
  apply M.uniform_double_exponent M.SeparatedSheet P hn hm
  intro L u v k l Y hu huv hs hl hY
  have hku : ∀ᶠ a in (L : Filter ℕ), k a ≤ u a := by simpa only [pow_one] using hs 1
  obtain ⟨c,hc⟩ := hM.exists_double_separation
  let Q := fun a x => P (Y a) (u a) (u a^c) x ∧ P (Y a) (v a) (v a^c) x
  have hQ : ∀ᶠ a in (L : Filter ℕ), ∃ x, Q a x := by
    filter_upwards [hu.eventually hc,hku] with a hc hk
    exact hc _ (M.chartBounded_mono hk (hY a)) _ (huv a)
  let b := fun a => if h : ∃ x, Q a x then h.choose else Classical.arbitrary X
  have hb : ∀ᶠ a in (L : Filter ℕ), Q a (b a) := hQ.mono fun a h => by
    simpa only [b,dif_pos h] using h.choose_spec
  have hb' : ∀ᶠ a in (L : Filter ℕ), M.SeparatedTests (Y a) (u a) ((u a:ℝ)^c) (b a) :=
    hb.mono fun _ h => by rw [← Nat.cast_pow]; exact h.1
  have hj (j : Fin n) : ∀ᶠ a in (L : Filter ℕ),
      M.rep (b a) j ≠ 0 → ‖M.chart j (b a)‖ ≤ k a → M.ArithmeticSheet (Y a) j (b a) (u a ^ ((c+1)*2)) := by
    by_cases ht : ∀ᶠ a in (L : Filter ℕ), M.rep (b a) j ≠ 0 ∧ ‖M.chart j (b a)‖ ≤ k a
    · have hm := baseSamples_of_separated hu hb' (ht.mono fun _ h => h.1)
      exact (hm.arithmeticSheet hM hu hs (.of_forall hY) (ht.mono fun _ h => h.2)).mono fun _ h _ _ => h
    exact (Ultrafilter.eventually_not.mpr ht).mono fun _ h hj hy => (h ⟨hj,hy⟩).elim
  refine ⟨(c+1)*2,c,?_⟩
  filter_upwards [hku,hl 1,hu.eventually (eventually_gt_atTop 0),hb,eventually_all.mpr hj]
    with a hku hl hu hb hj
  rw [pow_one] at hl
  have ht := Nat.pow_le_pow_right hu (show c ≤ (c+1)*2 by omega)
  exact ⟨b a,⟨hb.1.relax hku (Nat.cast_le.mpr ht),hj⟩,hb.2.relax hl le_rfl⟩

end
end ZilberPink.Coordinates.ProjectiveModel
