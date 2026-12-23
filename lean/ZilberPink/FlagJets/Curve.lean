import ZilberPink.FlagJets.Equation

/-!
# Uniform determination of flags along punctured affine lines

The bound depends only on the maximum rank and maximum number
of finite punctures. Changing the marking or the point of the
ambient variety does not change it. The flag coordinates are those
of the unique lowering frame relative to a basis of the central flag.
-/

namespace ZilberPink.Coordinates.FlagJets
open Matrix Filter PlaneVariation PlaneFlag Fuchsian
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {X : Type} [TopologicalSpace X] {n r d N : ℕ} {M : ProjectiveModel X n}
  {P : Finset ℂ} {f : ℂ → X} {a : Fin r → ℤ} {F G : ℂ → Mat r}

/-- The normalized flag germ of a bounded rational equation. -/
def InChart (a : Fin r → ℤ) (d : ℕ) (F : ℂ → Mat r) : Prop :=
  ∃ A : Equation r (operationBound r d), F =ᶠ[𝓝 0] A.chart a

theorem inChart_of_curve (V : Variation M r) (hf : Curve M P f) (hz : 0 ∉ P) (hp : P.card ≤ d)
    {x : X} (hx : f 0 ∈ V.patch x) {C : Mat r} (hc : C.det ≠ 0) {F : ℂ → Mat r} (h₀ : F 0 = 1)
    (h : ∀ᶠ t in 𝓝 0, (F t).det ≠ 0 ∧ (∀ i j, V.label j ≤ V.label i → F t i j = (1 : Mat r) i j) ∧
      ∀ p, step V.label (C * F t) p = step V.label (V.H x (f t)) p) :
    InChart V.label d F := by
  obtain ⟨B, hB, he⟩ := exists_bounded_frame V hf
  obtain ⟨D, hD, he⟩ := he 0 (by simp [Operation.Flat, Operation.Invariant]) none
  have hq : (polePolynomial P).natDegree ≤ operationBound r d := by
    simp only [show (polePolynomial P).natDegree = P.card by simp [polePolynomial]]
    unfold operationBound
    omega
  have hi : 0 ∈ V.nativeChart P f x := ⟨hz, hx⟩
  have hu := (V.nativeChart_open hf x).eventually_mem hi
  let A : Equation r (operationBound r d) :=
    { q := polePolynomial P
      p := D
      q_degree := hq
      p_degree := hD.mono (by unfold operationBound flagBound FlagDegree.width; gcongr)
      ordinary := by rw [eval_polePolynomial]; exact (poles_ne_zero _ _).mpr hz
      F := fun t => B.C x t * C
      basis := by rw [det_mul]; exact mul_ne_zero (B.C_det hi) hc
      analytic := (frobenius_analytic (B.C_analytic hi)).fun_mul analyticAt_const
      ode := by
        filter_upwards [hu] with t ht
        have he' : evaluate D t = poles P t • B.connection t := he t ht.1
        rw [eval_polePolynomial, he', smul_mul, inv_smul_smul₀ ((poles_ne_zero _ _).mpr ht.1), ← mul_assoc]
        exact (B.equation ht).mul_const C }
  let W := fun t => (A.F t)⁻¹ * A.F 0
  have hw : W 0 = 1 := nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr A.basis)
  have hh : Tendsto W (𝓝 0) (𝓝 1) := hw ▸
    ((LogDegree.analytic_inverse A.analytic A.basis).fun_mul analyticAt_const).continuousAt.tendsto
  have hs (L R : Mat r) (p : ℤ) : step V.label (L * R) p = L.mulVec '' step V.label R p :=
    columnSpace_mul ..
  have hinit (p : ℤ) : step V.label (A.F 0) p = step V.label 1 p := by
    have hc' := h.self_of_nhds.2.2 p
    rw [h₀, mul_one] at hc'
    change step V.label (B.C x 0 * C) p = _
    rw [hs, hc', ←hs, B.H_native hx, hB 0 hz]
  refine ⟨A, ?_⟩
  filter_upwards [hu, h, hh.eventually (LowerGauge.eventually_sliceCoordinates V.label (C := 1) (by simp))]
    with t ht hm hn
  refine LowerGauge.eq_of_lower_step_eq hc hm.1 hn.1 hm.2.1 hn.2.1 fun p => ?_
  have he' : step V.label (A.chart V.label t) p = step V.label (W t) p := by
    simpa only [one_mul] using hn.2.2 p
  have heq : C * W t = (B.C x t)⁻¹ * A.F 0 := by
    change C * ((B.C x t * C)⁻¹ * A.F 0) = _
    rw [Matrix.mul_inv_rev, mul_assoc, mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr hc)]
  change step V.label (C * F t) p = step V.label (C * A.chart V.label t) p
  rw [hm.2.2, hs, he', ←hs, heq, hs, hinit, ←hB t ht.1 p, ←B.H_native ht.2, ←hs,
    nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr (B.C_det ht))]

/-- Comparison of low orders in one entry suffices at every order.
Field maps operate only on individual derivative values. -/
structure Determines (a : Fin r → ℤ) (d N : ℕ) : Prop where
  map {F G : ℂ → Mat r} (hf : InChart a d F) (hg : InChart a d G) (σ : ℂ →+* ℂ) (i j : Fin r) :
    (∀ k < N, σ (iteratedDeriv k (fun t => F t i j) 0) = iteratedDeriv k (fun t => G t i j) 0) →
    ∀ k, σ (iteratedDeriv k (fun t => F t i j) 0) = iteratedDeriv k (fun t => G t i j) 0

theorem exists_order (a : Fin r → ℤ) (d : ℕ) : ∃ N : ℕ, 0 < N ∧ Determines a d N := by
  obtain ⟨N, hN, he⟩ := Equation.uniform_order a (operationBound r d)
  refine ⟨N, hN, ⟨?_⟩⟩
  rintro F G ⟨A, hA⟩ ⟨B, hB⟩ σ i j
  have hf : (fun t => F t i j) =ᶠ[𝓝 0] (fun t => A.chart a t i j) :=
    hA.mono fun _ h => congrArg (fun X => X i j) h
  have hg : (fun t => G t i j) =ᶠ[𝓝 0] (fun t => B.chart a t i j) :=
    hB.mono fun _ h => congrArg (fun X => X i j) h
  simp_rw [hf.iteratedDeriv_eq, hg.iteratedDeriv_eq]
  exact he A B σ i j

theorem Determines.mem (h : Determines a d N) (hf : InChart a d F) (K : IntermediateField ℚ ℂ)
    (i j : Fin r) (hs : ∀ k < N, iteratedDeriv k (fun t => F t i j) 0 ∈ K) (k : ℕ) :
    iteratedDeriv k (fun t => F t i j) 0 ∈ K :=
  AffineTest.mem_field_of_fixed K _ fun σ hσ => h.map hf hf σ.toRingHom i j (fun l hl => hσ _ (hs l hl)) k

private theorem InChart.analytic (hf : InChart a d F) (i j : Fin r) :
    AnalyticAt ℂ (fun t => F t i j) 0 := by
  obtain ⟨A, hA⟩ := hf
  exact (A.analytic_entry a i j).congr (hA.symm.mono fun _ h => congrArg (fun X => X i j) h)

theorem Determines.eq (h : Determines a d N) (hf : InChart a d F) (hg : InChart a d G)
    (hs : ∀ i j k, k < N → iteratedDeriv k (fun t => F t i j) 0 = iteratedDeriv k (fun t => G t i j) 0) :
    F =ᶠ[𝓝 0] G := by
  have he (i j : Fin r) : ∀ᶠ t in 𝓝 0, F t i j = G t i j := by
    have ha := hf.analytic i j
    have hb := hg.analytic i j
    have hc := h.map hf hg (RingHom.id ℂ) i j (hs i j)
    have hz := FilteredLine.DifferentialTests.germ_zero (ha.sub hb) (fun k => by
      rw [iteratedDeriv_sub ha.contDiffAt hb.contDiffAt, sub_eq_zero]
      exact hc k)
    exact hz.mono fun _ ht => sub_eq_zero.mp ht
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr (he i)] with t ht
  exact Matrix.ext ht

theorem Determines.mono (h : Determines a d N) {T : ℕ} (hl : N ≤ T) : Determines a d T :=
  ⟨fun hf hg σ i j hs => h.map hf hg σ i j (fun k hk => hs k (hk.trans_le hl))⟩

private theorem change_labels (h : Determines a d N) {b : Fin r → ℤ}
    (he : ∀ i j, b i < b j ↔ a i < a j) : Determines b d N := by
  have hc (A : Equation r (operationBound r d)) : A.chart b = A.chart a := by
    funext t
    unfold Equation.chart LowerGauge.sliceCoordinates
    congr 1
    let W := (1 : Mat r)⁻¹ * ((A.F t)⁻¹ * A.F 0)
    let T (c : Fin r → ℤ) (i : Fin r) : Mat r :=
      fun k l => if c i < c l then W k l else (1 : Mat r) k l
    have heq (i) : T b i = T a i := by ext; simp only [T, he]
    ext i j
    change (T b i)⁻¹ i j = (T a i)⁻¹ i j
    rw [heq]
  have hm (F : ℂ → Mat r) : InChart b d F → InChart a d F := by
    rintro ⟨A, hA⟩
    exact ⟨A, hc A ▸ hA⟩
  exact ⟨fun hf hg => h.map (hm _ hf) (hm _ hg)⟩

/-- There are finitely many strict order relations on a finite set.
The bound therefore works for all weights and labels up to the
given lattice rank and number of punctures. -/
theorem uniform_order (r d : ℕ) :
    ∃ N : ℕ, 0 < N ∧ ∀ s : ℕ, s ≤ r → ∀ (a : Fin s → ℤ) b, b ≤ d → Determines a b N := by
  classical
  let J := Σ s : Fin (r+1), Fin (d+1) × (Fin s.val → Fin s.val → Bool)
  let ord {s : ℕ} (a : Fin s → ℤ) := fun i j => decide (a i < a j)
  have h (j : J) : ∃ n, ∀ a : Fin j.1.val → ℤ, ord a = j.2.2 → Determines a j.2.1.val n := by
    by_cases he : ∃ a : Fin j.1.val → ℤ, ord a = j.2.2
    · obtain ⟨a, ha⟩ := he
      obtain ⟨n, _, hn⟩ := exists_order a j.2.1.val
      refine ⟨n, fun b hb => change_labels hn fun k l => ?_⟩
      simpa only [ord, decide_eq_decide] using congrFun (congrFun (hb.trans ha.symm) k) l
    · exact ⟨0, fun a ha => (he ⟨a, ha⟩).elim⟩
  choose n hn using h
  refine ⟨Finset.univ.sup n + 1, Nat.zero_lt_succ _, fun s hs a b hb => ?_⟩
  let j : J := ⟨⟨s, Nat.lt_succ_of_le hs⟩, ⟨b, Nat.lt_succ_of_le hb⟩, ord a⟩
  exact (hn j a rfl).mono ((Finset.le_sup (f := n) (Finset.mem_univ j)).trans (Nat.le_succ _))

end
end ZilberPink.Coordinates.FlagJets
