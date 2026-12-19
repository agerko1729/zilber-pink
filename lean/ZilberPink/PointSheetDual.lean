import ZilberPink.PointSheetTarget
import ZilberPink.PointSheetScales

/-!
# Simultaneous separation at two arbitrary budgets

Two implicit systems centered at the same avoiding tuple
recover the same prime. Their dimensions agree by the
tangent calculation. The free coordinates can therefore
be fixed simultaneously in the two systems.
-/

namespace ZilberPink.Coordinates.ProjectiveModel

open Filter Set MvPolynomial Precision Separation
open scoped Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] {n : ℕ} (M : ProjectiveModel X n)
    {L : Ultrafilter ℕ} {u : ℕ → ℕ} {Z : ℕ → Subvariety X} {j : Fin n}

variable {M} [IrreducibleSpace X]

omit [IrreducibleSpace X] in
private theorem bound_at_target (hu : Tendsto u (L : Filter ℕ) atTop)
    {k : ℕ → ℕ} (hk : Subpower L k u) {x : ℕ → X}
    (N : Locus.MaximalSystem L u (M.chart j ∘ x)) {C : ℕ} {y : ℕ → Vec n}
    (he : ∀ᶠ a in (L : Filter ℕ), (N.prime a).asIdeal = M.chartIdeal j (Z a : Set X))
    (hb : ∀ q : ℕ → JetRing n, LowHeight L u q → ∀ᶠ a in (L : Filter ℕ),
      ‖eval (y a) (q a)‖ ≤ Real.exp ((u a : ℝ)^C) ∧
        (q a ∉ (N.prime a).asIdeal → Real.exp (-((u a : ℝ)^C)) ≤ ‖eval (y a) (q a)‖)) :
    ∀ᶠ a in (L : Filter ℕ), ∀ b ∈ (Z a : Set X), M.rep b j ≠ 0 → M.chart j b = y a →
      M.SeparatedTests (Z a) (k a) (↑(u a ^ (C+2) : ℕ)) b := by
  classical
  let K := fun a => (k a + 1)^2
  let T := fun a => (tests_finite (Fin n) (K a)).toFinset
  have hK : Subpower L K u := (Subpower.add hu hk (subpower_const hu 1)).pow 2
  have hT : LowHeightList L u T :=
    lowHeightList_of_tests hu hK (.of_forall fun a _ ht => (tests_finite _ _).mem_toFinset.mp ht)
  have hl : ∀ᶠ a in (L : Filter ℕ), ∀ p ∈ T a,
      p ∉ M.chartIdeal j (Z a : Set X) → Real.exp (-((u a : ℝ)^C)) ≤ ‖eval (y a) p‖ := by
    apply hT.eventually_all
    intro q hq _
    filter_upwards [he,hb q hq] with a h he hn
    exact he.2 (h.symm ▸ hn)
  have hh (i : Fin n) : ∀ᶠ a in (L : Filter ℕ), ‖y a i‖ ≤ Real.exp ((u a : ℝ)^C) := by
    filter_upwards [hb _ (lowHeight_X hu i)] with a ha
    simpa only [eval_X] using ha.1
  filter_upwards [hl,eventually_all.mpr hh,hk 1,hu.eventually (eventually_ge_atTop 2)]
    with a he hh hk ha b hz hj hc
  rw [pow_one] at hk
  have ht : M.SeparatedTests (Z a) (k a) (((k a : ℝ)+1)*(u a : ℝ)^C) b := by
    refine M.separatedTests_of_chart hz hj (by positivity) ?_ ?_
    · rwa [hc]
    rw [hc]
    exact fun p hp => he p ((tests_finite _ _).mem_toFinset.mpr hp)
  refine ht.relax le_rfl ?_
  rw [Nat.cast_pow,pow_add,mul_comm]
  gcongr
  exact_mod_cast (show k a + 1 ≤ u a ^ 2 by nlinarith)

theorem StableOverAlgebraics.exists_double_separation (hM : M.StableOverAlgebraics) :
    ∃ c : ℕ, ∀ᶠ k : ℕ in atTop, ∀ Y ∈ M.chartBounded k, ∀ l ≥ k, ∃ x,
      M.SeparatedTests Y k (↑(k^c : ℕ)) x ∧ M.SeparatedTests Y l (↑(l^c : ℕ)) x := by
  classical
  let P := fun Y k (d:ℕ) x => M.SeparatedTests Y k d x
  have hm : ∀ Z k a b x, a ≤ b → P Z k a x → P Z k b x :=
    fun _ _ _ _ _ h ht => ht.relax le_rfl (Nat.cast_le.mpr h)
  apply M.uniform_double_exponent P P hm hm
  intro L u v k l Z hu huv hk hl hZ
  have hv : Tendsto v (L : Filter ℕ) atTop := tendsto_atTop_mono huv hu
  have hk' : Subpower L k v := fun d => (hk d).mono fun a h => h.trans (huv a)
  choose i E hne hE hc using (show ∀ a, ∃ (j : Fin n) (F : Finset (JetRing n)),
    (∃ y ∈ (Z a : Set X), M.rep y j ≠ 0) ∧ (∀ p ∈ F, p ∈ tests (Fin n) (k a)) ∧
      Z a ∈ maximalMembers (inside (M.chartCut j F)) from hZ)
  have hj : ∀ᶠ a in (L : Filter ℕ), ∃ j, i a = j := .of_forall fun a => ⟨i a,rfl⟩
  obtain ⟨j,hj⟩ := Ultrafilter.eventually_exists_iff.mp hj
  have hm : ∀ᶠ a in (L : Filter ℕ), Z a ∈ maximalMembers (inside (M.chartCut j (E a))) :=
    hj.mono fun a ha => ha ▸ hc a
  obtain ⟨x,hx'⟩ := M.exists_avoidsTests (u := v) (j := j) (Z := Z) (hj.mono fun a ha => ha ▸ hne a)
  have hx : M.AvoidsTests L u j Z x :=
    ⟨hx'.mem,hx'.test.mono fun a h p hp => h p (tests_mono _ (huv a) hp)⟩
  obtain ⟨N⟩ := Locus.exists_maximalSystem hu (M.chart j ∘ x)
  obtain ⟨N'⟩ := Locus.exists_maximalSystem hv (M.chart j ∘ x)
  have hE' := lowHeightList_of_tests hu hk (.of_forall hE)
  have he := hx.prime_eq N hu hM hE' hm
  have he' := hx'.prime_eq N' hv hM (lowHeightList_of_tests hv hk' (.of_forall hE)) hm
  have hNN : N.prime =ᶠ[(L : Filter ℕ)] N'.prime :=
    (he.and he').mono fun _ h => PrimeSpectrum.ext (h.1.trans h.2.symm)
  have hd : Locus.dimension N'.s = Locus.dimension N.s := by
    obtain ⟨a,h,h₁,h₂⟩ := (hNN.and (N.system.zero.and N'.system.zero)).exists
    rw [← (N.chart a).finrank_zariskiTangent h₁,← (N'.chart a).finrank_zariskiTangent h₂]
    exact congrArg (fun P => Module.finrank ℂ (PrimeChart.zariskiTangent P (M.chart j (x a)))) h.symm
  obtain ⟨i,hi,_⟩ := N.exists_low_projection hu
  have hi' := (hi.and hNN).mono fun a h => h.2 ▸ h.1
  obtain ⟨t,ht,ht'⟩ := exists_separated (0 : Vec (Locus.dimension N.s)) zero_lt_one
  have hn : ‖t‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => by simpa using (ht j).le
  obtain ⟨C,hy,hC⟩ := N.target_fiber hu i rfl hi t ht' hn
  obtain ⟨D,_,hD⟩ := N'.target_fiber hv i hd hi' t ht' hn
  let R := fun a y => y ∈ PrimeChart.locus (N.prime a) ∧ y ∘ i = t
  let y := fun a => if h : ∃ y, R a y then h.choose else 0
  have hr : ∀ᶠ a in (L : Filter ℕ), R a (y a) := hy.mono fun a h => by
    change ∃ y, R a y at h
    simpa only [y,dif_pos h] using h.choose_spec
  have h₁ (q : ℕ → JetRing n) (hq : LowHeight L u q) :=
    ((hC q hq).and hr).mono fun a h => h.1 _ h.2.1 h.2.2
  have h₂ (q : ℕ → JetRing n) (hq : LowHeight L v q) :=
    ((hD q hq).and (hr.and hNN)).mono fun a h => h.1 _ (h.2.2 ▸ h.2.1.1) h.2.1.2
  have hz := hx.recover N hu hM hE' hm (hr.mono fun _ h => h.1) (fun p hp =>
    (h₁ _ (lowHeight_const hu hp)).mono fun a h hn =>
      norm_pos_iff.mp ((Real.exp_pos _).trans_le (h.2 (fun he => hn ((N.chart a).center_mem p he)))))
  refine ⟨C+2,D+2,?_⟩
  filter_upwards [hz,bound_at_target hu hk N he h₁,bound_at_target hv hl N' he' h₂] with a h h₁ h₂
  obtain ⟨b,hb,hj,he⟩ := h
  exact ⟨b,h₁ b hb hj he,h₂ b hb hj he⟩

end
end ZilberPink.Coordinates.ProjectiveModel
