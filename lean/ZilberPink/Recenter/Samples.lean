import ZilberPink.Recenter.Transfer

/-!
# A finite test for flag jets and a bilinear operation
-/

/-!
## Constructibility of finite flag jets in variable adapted bases

In a fixed analytic frame the transition to any other adapted frame
preserves the coordinate filtration. Its derivatives give polynomial
equations in the basis and the sample. These equations determine the
sample uniquely, by the strictly lowering condition in positive orders.
-/

namespace ZilberPink.Coordinates.FlagJets.Recenter

open AffinePrincipal Matrix Filter AffineTest
open scoped Topology
noncomputable section

variable {r d N : ℕ} {p : PrimeChart.Pol d} {V : Variation (model p) r} {x : part p}
    {B C : Mat r} {F G : Vec d → Mat r}

abbrev SampleIndex (d r N : ℕ) := Fin r × Fin r × Fin (length d N + 1)

def sample (F : Vec d → Mat r) (N : ℕ) (a : SampleIndex d r N) : ℂ :=
  arcJet N F a.1 a.2.1 a.2.2.val

private def jet (N : ℕ) (F : Vec d → Mat r) (n : ℕ) : Mat r := fun i j => arcJet N F i j n

private theorem jet_zero (N : ℕ) (F : Vec d → Mat r) : jet N F 0 = F 0 := by
  ext; simp [jet, arcJet]

private def read (s : SampleIndex d r N → ℂ) (n : ℕ) : Mat r :=
  fun i j => s (i, j, Fin.ofNat (length d N + 1) n)

private theorem read_sample (F : Vec d → Mat r) {n : ℕ} (h : n ≤ length d N) :
    read (sample F N) n = jet N F n := by
  ext i j
  simp [sample, read, jet, Fin.ofNat, Nat.mod_eq_of_lt (Nat.lt_succ_of_le h)]

private def row (A : ℕ → Mat r) (C : Mat r) (S : ℕ → Mat r) (n : ℕ) (i j : Fin r) : ℂ :=
  ∑ l ∈ Finset.range (n+1), (n.choose l : ℂ) * (A l * C * S (n-l)) i j

private theorem row_jet (hG : ∀ i j, AnalyticAt ℂ (fun t => G t i j) 0)
    (hF : ∀ i j, AnalyticAt ℂ (fun t => F t i j) 0) (C : Mat r) (N n : ℕ) (i j : Fin r) :
    jet N (fun y => G y * C * F y) n i j = row (jet N G) C (jet N F) n i j := by
  let a := fun k t => (G (arc d N t)*C) i k
  let b := fun k t => F (arc d N t) k j
  have hg (l) : AnalyticAt ℂ (fun t => G (arc d N t) i l) 0 :=
    (hG i l).comp_of_eq (arc_analytic d N 0) (arc_zero d N)
  have ha (k) : AnalyticAt ℂ (a k) 0 :=
    Finset.analyticAt_fun_sum Finset.univ fun l _ => (hg l).mul analyticAt_const
  have hb (k) : AnalyticAt ℂ (b k) 0 :=
    (hF k j).comp_of_eq (arc_analytic d N 0) (arc_zero d N)
  have he (k m) : iteratedDeriv m (a k) 0 = (jet N G m * C) i k := by
    unfold a
    simp only [Matrix.mul_apply]
    rw [iteratedDeriv_fun_sum (fun l _ => ((hg l).fun_mul analyticAt_const).contDiffAt)]
    exact Finset.sum_congr rfl fun l _ => iteratedDeriv_mul_const_field ..
  change iteratedDeriv n (fun t => ∑ k, a k t * b k t) 0 = _
  rw [iteratedDeriv_fun_sum (fun k _ => ((ha k).fun_mul (hb k)).contDiffAt)]
  simp_rw [iteratedDeriv_fun_mul (ha _).contDiffAt (hb _).contDiffAt, he]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.mul_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => mul_assoc ..

private def Rules (a : Fin r → ℤ) (A : ℕ → Mat r) (C : Mat r) (s : SampleIndex d r N → ℂ) : Prop :=
  read s 0 = 1 ∧ ∀ k : Fin (length d N + 1), ∀ i j,
    (0 < k.val ∧ a j ≤ a i → read s k.val i j = 0) ∧
    (a i < a j → row A C (read s) k.val i j = 0)

private def reference (B : Mat r) (G : Vec d → Mat r) (N : ℕ) := jet N (fun t => (B * G t)⁻¹)

private theorem reference_zero (hg : Normalized V x B G) (N : ℕ) : reference B G N 0 = B⁻¹ := by
  simp [reference, jet_zero, hg.zero]

private theorem rules_sample (hg : Normalized V x B G) (hf : Normalized V x C F) (N : ℕ) :
    Rules V.label (reference B G N) C (sample F N) := by
  refine ⟨by rw [read_sample _ (Nat.zero_le _), jet_zero, hf.zero], fun k i j => ?_⟩
  have hk : k.val ≤ length d N := Nat.le_of_lt_succ k.isLt
  constructor
  · rintro ⟨hn, hij⟩
    have he : (fun t => F (arc d N t) i j) =ᶠ[𝓝 0] (fun _ => (1 : Mat r) i j) :=
      ((arc_tendsto d N).eventually hf.flags).mono fun _ ht => ht.2.1 i j hij
    rw [read_sample F hk, jet, arcJet, he.iteratedDeriv_eq]
    simp [iteratedDeriv_const, hn.ne']
  intro hij
  let H := fun t => (B * G t)⁻¹
  have ha : ∀ i j, AnalyticAt ℂ (fun t => H t i j) 0 :=
    analytic_inverse_frame (analytic_mul_frame (A := fun _ => B) (fun _ _ => analyticAt_const) hg.analytic)
      (by simpa [hg.zero] using hg.basis)
  have he : (fun t => (H (arc d N t) * C * F (arc d N t)) i j) =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [(arc_tendsto d N).eventually hf.flags, (arc_tendsto d N).eventually hg.flags] with t ht hu
    have hb : IsUnit (B * G (arc d N t)).det := by
      rw [det_mul, isUnit_iff_ne_zero]
      exact mul_ne_zero hg.basis hu.1
    rw [mul_assoc]
    exact (mem_step_iff V.label _ hb _ _).mp
      (((ht.2.2 _).trans (hu.2.2 _).symm).subset (column_mem_step V.label (C * F (arc d N t)) j)) i hij.not_ge
  have hz : jet N (fun y => H y * C * F y) k i j = 0 := by
    unfold jet arcJet
    rw [he.iteratedDeriv_eq]
    simp
  rw [row_jet ha hf.analytic] at hz
  refine Eq.trans ?_ hz
  exact Finset.sum_congr rfl fun l _ => by rw [read_sample F ((Nat.sub_le ..).trans hk)]; rfl

private theorem rules_realized {s : SampleIndex d r N → ℂ} (hg : Normalized V x B G) (hc : C.det ≠ 0)
    (hs : Rules V.label (reference B G N) C s) : ∃ F, Normalized V x C F ∧ sample F N = s := by
  let A := reference B G N
  have h₀ : A 0 = B⁻¹ := reference_zero hg N
  have hl : flagMatch V.label B C = 0 := by
    funext ⟨i, j⟩
    change (if V.label i < V.label j then (B.adjugate * C) i j else 0) = 0
    split_ifs with hij
    · have hz := (hs.2 0 i j).2 hij
      have ht : (B⁻¹ * C) i j = 0 := by simpa [row, hs.1, reference_zero hg] using hz
      rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul] at ht
      exact (mul_eq_zero.mp ht).resolve_left (inv_ne_zero hg.basis)
    · rfl
  have he := (flagMatch_eq_zero _ hg.basis hc).mp hl
  have hB := hg.flags.self_of_nhds.2.2
  rw [hg.zero, mul_one, shift_zero] at hB
  obtain ⟨F, hf⟩ := exists_normalized V x hc (fun j => (he j).symm.trans (hB j))
  let t := sample F N
  have ht : Rules V.label A C t := rules_sample hg hf N
  have hu (n : ℕ) (hn : n ≤ length d N) : read t n = read s n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      by_cases hz : n = 0
      · subst n; exact ht.1.trans hs.1.symm
      let k : Fin (length d N + 1) := ⟨n, by omega⟩
      let M := read t n - read s n
      have hm (i j) (hij : V.label i < V.label j) : (B⁻¹ * (C * M)) i j = 0 := by
        have h : row A C (read t) n i j - row A C (read s) n i j = 0 :=
          sub_eq_zero.mpr (((ht.2 k i j).2 hij).trans ((hs.2 k i j).2 hij).symm)
        rw [row, row, ← Finset.sum_sub_distrib, Finset.sum_eq_single 0] at h
        · simpa [M, ← mul_assoc, mul_sub, h₀] using h
        · intro l _ hl
          rw [ih (n-l) (by omega) (by omega), sub_self]
        · simp
      ext i j
      by_cases hij : V.label j ≤ V.label i
      · exact ((ht.2 k i j).1 ⟨Nat.pos_of_ne_zero hz, hij⟩).trans
          ((hs.2 k i j).1 ⟨Nat.pos_of_ne_zero hz, hij⟩).symm
      have hcol : (C * M).col j ∈ step V.label B (V.label j) :=
        (mem_step_iff _ _ (isUnit_iff_ne_zero.mpr hg.basis) _ _).mpr fun l h => hm l j (lt_of_not_ge h)
      have h : (C⁻¹ * (C * M)) i j = 0 :=
        (mem_step_iff _ _ (isUnit_iff_ne_zero.mpr hc) _ _).mp ((he _).subset hcol) i hij
      rw [nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.mpr hc)] at h
      exact sub_eq_zero.mp h
  refine ⟨F, hf, ?_⟩
  funext ⟨i, j, k⟩
  have h := congrArg (fun M : Mat r => M i j) (hu k.val (by have := k.isLt; omega))
  simpa [read, t, Fin.ofNat, Nat.mod_eq_of_lt k.isLt] using h

variable {I : Type}

private theorem product_expr {U W : (I → ℂ) → Mat r}
    (hu : ∀ i j, Expression (fun z => U z i j)) (hw : ∀ i j, Expression (fun z => W z i j))
    (i j : Fin r) : Expression (fun z => (U z * W z) i j) :=
  Expression.sum fun n => (hu i n).mul (hw n j)

private theorem identity_test {U : (I → ℂ) → Mat r}
    (hu : ∀ i j, Expression (fun z => U z i j)) : Test {z | U z = 1} := by
  have he (z) : U z = 1 ↔ ∀ i j, U z i j = (1 : Mat r) i j :=
    ⟨fun h i j => by rw [h], Matrix.ext⟩
  simp_rw [he]
  exact Test.forall' fun i => Test.forall' fun j => Test.eq (hu i j) (Expression.const _)

private theorem zero_test (P : Prop) {f : (I → ℂ) → ℂ} (hf : Expression f) :
    Test {z | P → f z = 0} := by
  by_cases h : P
  · simpa only [h, true_implies] using Test.eq hf (Expression.const 0)
  exact ⟨Set.univ, .univ, fun z => iff_of_true (fun hp => (h hp).elim) (Set.mem_univ _)⟩

private theorem rules_test (a : Fin r → ℤ) (A : ℕ → Mat r)
    {U : (I → ℂ) → Mat r} {s : (I → ℂ) → SampleIndex d r N → ℂ}
    (hu : ∀ i j, Expression (fun z => U z i j)) (hs : ∀ t, Expression (fun z => s z t)) :
    Test {z | Rules a A (U z) (s z)} := by
  have hr (n i j) : Expression (fun z => read (s z) n i j) := hs _
  refine (identity_test (hr 0)).inter (Test.forall' fun k => Test.forall' fun i => Test.forall' fun j => ?_)
  refine (zero_test _ (hr k.val i j)).inter (zero_test _ ?_)
  unfold row
  simp_rw [← Fin.sum_univ_eq_sum_range]
  apply Expression.sum
  intro l
  exact (Expression.const _).mul
    (product_expr (product_expr (U := fun _ => A l.val) (fun _ _ => Expression.const _) hu)
      (hr (k.val-l.val)) i j)

/-- Retain any finite tuple polynomial in the frame and its inverse.
For example the tuple can record structure constants in that frame. -/
theorem samples_test_with (V : Variation (model p) r) (x : part p) (N : ℕ) {J : Type} [Finite J]
    (u : Mat r → Mat r → J → ℂ)
    (hu : ∀ t, Expression (fun z : (Fin r × Fin r) ⊕ (Fin r × Fin r) → ℂ =>
      u (fun i j => z (.inl (i, j))) (fun i j => z (.inr (i, j))) t)) :
    Test {s | ∃ C F, Normalized V x C F ∧ Sum.elim (sample F N) (u C C⁻¹) = s} := by
  let B := V.H x x
  obtain ⟨G, hg⟩ := exists_normalized V x (C := B) (V.polarized x x (V.covers x)).basis (fun _ => rfl)
  let A := reference B G N
  let W := (Fin r × Fin r) ⊕ (Fin r × Fin r)
  let C : (W → ℂ) → Mat r := fun z i j => z (.inl (i, j))
  let D : (W → ℂ) → Mat r := fun z i j => z (.inr (i, j))
  let P (s : SampleIndex d r N ⊕ J → ℂ) (z : W → ℂ) :=
    C z * D z = 1 ∧ Rules V.label A (C z) (s ∘ Sum.inl) ∧ u (C z) (D z) = s ∘ Sum.inr
  have he (s) : (∃ C F, Normalized V x C F ∧ Sum.elim (sample F N) (u C C⁻¹) = s) ↔ ∃ z, P s z := by
    constructor
    · rintro ⟨M, F, hF, rfl⟩
      let z : W → ℂ := Sum.elim (fun a => M a.1 a.2) (fun a => M⁻¹ a.1 a.2)
      exact ⟨z, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hF.basis), rules_sample hg hF N, rfl⟩
    rintro ⟨z, h₁, h₂, h₃⟩
    obtain ⟨F, hf, hs⟩ := rules_realized hg (det_ne_zero_of_right_inverse h₁) h₂
    refine ⟨C z, F, hf, ?_⟩
    rw [inv_eq_right_inv h₁, hs, h₃]
    funext i
    cases i <;> rfl
  simp_rw [he]
  apply Test.for_some
  let I := (SampleIndex d r N ⊕ J) ⊕ W
  have hc (i j) : Expression (fun z : I → ℂ => C (z ∘ Sum.inr) i j) := Expression.proj _
  have hd (i j) : Expression (fun z : I → ℂ => D (z ∘ Sum.inr) i j) := Expression.proj _
  refine (identity_test (product_expr hc hd)).inter
    ((rules_test V.label A hc (fun _ => Expression.proj _)).inter (Test.tuple_eq ?_ (fun _ => Expression.proj _)))
  intro j
  obtain ⟨q, hq⟩ := hu j
  change ∀ z, u (C z) (D z) j = MvPolynomial.eval z q at hq
  simp_rw [hq]
  exact Expression.polynomial (fun i => Expression.proj (Sum.inr i : I)) q

theorem samples_test (V : Variation (model p) r) (x : part p) (N : ℕ) :
    Test {s | ∃ C F, Normalized V x C F ∧ sample F N = s} := by
  have h := samples_test_with V x N (fun _ _ (_ : Unit) => 0) (fun _ => Expression.const 0)
  convert h.project Sum.inl using 1
  ext s
  exact ⟨fun ⟨C, F, hf, he⟩ => ⟨_, ⟨C, F, hf, rfl⟩, he⟩,
    fun ⟨_, ⟨C, F, hf, rfl⟩, he⟩ => ⟨C, F, hf, he⟩⟩

end
end ZilberPink.Coordinates.FlagJets.Recenter

/-!
## From comparison to algebraic jets at algebraic centers

Under `Compares`, the set of attainable finite samples at
an algebraic point is stable under arithmetic automorphisms.
Constructibility gives an algebraic sample, which determines all orders.
-/

namespace ZilberPink.Coordinates.FlagJets.Recenter
open AffinePrincipal Matrix Filter PlaneVariation
open scoped Topology
noncomputable section

variable {d r : ℕ} {p : PrimeChart.Pol d} {V : Variation (model p) r}
    {x : part p} {C : Mat r} {F G : Vec d → Mat r}

theorem map_sample (N : ℕ) (σ : ArithmeticAut)
    (hf : ∀ i j, AnalyticAt ℂ (fun u => F u i j) 0)
    (hg : ∀ i j, AnalyticAt ℂ (fun u => G u i j) 0)
    (h : ∀ v i j k, σ (rayJet F v i j k) = rayJet G (σ ∘ v) i j k) :
    σ ∘ sample F N = sample G N := by
  let q := fun i : Fin d => (Polynomial.X : Polynomial ℂ)^exponent d N i
  have he (t : ℂ) : (fun i => (q i).eval t) = arc d N t := by ext; simp [q, arc]
  have h₀ (i : Fin d) : (q i).eval 0 = 0 := by simpa using congrFun (he 0) i
  have hm (i) : (q i).map σ.toRingEquiv.toRingHom = q i := by simp [q]
  funext ⟨i, j, k⟩
  have hv := polynomial_path (σ := σ.toRingEquiv) (hf i j) (hg i j) (fun v n => h v i j n) q h₀ k.val
  simp only [hm, he] at hv
  exact hv

theorem algebraicJets_of_sample {N : ℕ} (hN : Determines V.label p.totalDegree N)
    (hF : Normalized V x C F) (h : ∀ i, IsAlgebraic ℚ (sample F N i)) : AlgebraicJets F := by
  intro v hv i j k
  apply mem_algebraicClosure_iff.mp
  refine hN.field_of_arc hF.onLines (algebraicClosure ℚ ℂ) i j ?_
    (fun i => mem_algebraicClosure_iff.mpr (hv i)) k
  intro a ha
  exact mem_algebraicClosure_iff.mpr (h (i, j, ⟨a, Nat.lt_succ_of_le ha⟩))

/-- A local test at any one algebraic center characterizes the
global comparison. The defining polynomial of the open may even
have nonalgebraic coefficients. -/
theorem compares_iff_algebraicJets (V : Variation (model p) r) (x : part p)
    (hx : ∀ i, IsAlgebraic ℚ ((back p x).val i)) :
    Compares V ↔ ∃ C F, Normalized V x C F ∧ AlgebraicJets F := by
  refine ⟨fun h => ?_, fun ⟨_, _, hF, ha⟩ => compares_of_jets hF hx ha⟩
  obtain ⟨N, _, hN⟩ := exists_order V.label p.totalDegree
  let S := {s | ∃ C F, Normalized V x C F ∧ sample F N = s}
  have hs (σ : ArithmeticAut) : ∀ s ∈ S, σ ∘ s ∈ S := by
    rintro _ ⟨C, F, hF, rfl⟩
    obtain ⟨E, _, he⟩ := h σ x x (funext fun i => (σ.fix (hx i)).symm)
    obtain ⟨G, hG, hg⟩ := he _ _ hF
    exact ⟨_, _, hG, (map_sample N σ hF.analytic hG.analytic hg).symm⟩
  obtain ⟨U, hU⟩ := exists_normalized V x (V.polarized _ _ (V.covers x)).basis (fun _ => rfl)
  obtain ⟨s, ha, _⟩ := (samples_test V x N).exists_algebraic_path hs ⟨_, _, U, hU, rfl⟩
  obtain ⟨C, F, hF, he⟩ := s.property
  exact ⟨C, F, hF, algebraicJets_of_sample hN hF (he.symm ▸ ha)⟩

end
end ZilberPink.Coordinates.FlagJets.Recenter

/-!
## Including a flat bilinear operation in the arithmetic comparison

Sample all structure constants in the same basis as the normalized
flag. An invertible semilinear intertwiner conjugates the resulting
coefficient lists. Conversely the lists determine the operation.
-/

namespace ZilberPink.Coordinates.FlagJets.Recenter
open AffinePrincipal Matrix PlaneVariation AffineTest
noncomputable section
variable {r : ℕ} {σ : ArithmeticAut} {J K : Operation r} {C D : Mat r}

private def table (J : Operation r) (C H : Mat r) (u : Vec r) : Mat r :=
  H * J (C.mulVec u) * C

/-- Structure constants when the last matrix is the inverse basis. -/
def constants (J : Operation r) (C H : Mat r) (i : Fin r × Fin r × Fin r) :=
  table J C H (Pi.single i.1 1) i.2.1 i.2.2

private theorem expand (u : Vec r) : u = ∑ i, u i • Pi.single i (1:ℂ) := by
  ext i
  simp [Finset.sum_apply, Pi.single_apply]

private theorem expand_table (J : Operation r) (C H : Mat r) (u : Vec r) (i j : Fin r) :
    table J C H u i j = ∑ k, u k * constants J C H (k, i, j) := by
  conv_lhs => rw [expand u]
  simp only [table, mulVec_sum, mulVec_smul, map_sum, map_smul, Finset.mul_sum, Finset.sum_mul,
    mul_smul_comm, smul_mul_assoc, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, constants]

private theorem mapVec (σ : ArithmeticAut) (A : Mat r) (v : Vec r) :
    (A.map σ).mulVec (σ ∘ v) = σ ∘ A.mulVec v :=
  funext fun i => (σ.toRingHom.map_mulVec A v i).symm

private theorem mapped_table (hc : C.det ≠ 0) (hd : D.det ≠ 0) :
    Intertwines σ J K (D * (C.map σ)⁻¹) ↔
      ∀ u v, σ ∘ (table J C C⁻¹ u).mulVec v = (table K D D⁻¹ (σ ∘ u)).mulVec (σ ∘ v) := by
  let E := D * (C.map σ)⁻¹
  have hu := isUnit_iff_ne_zero.mpr hc
  have hv := isUnit_iff_ne_zero.mpr hd
  have hw := isUnit_iff_ne_zero.mpr (map_det (σ := σ) hc)
  have h (u : Vec r) : E.mulVec (σ ∘ C.mulVec u) = D.mulVec (σ ∘ u) := by
    rw [← mapVec, mulVec_mulVec, show E = D * (C.map σ)⁻¹ from rfl, mul_assoc,
      nonsing_inv_mul _ hw, mul_one]
  have t (u v : Vec r) : E.mulVec (σ ∘ (J (C.mulVec u)).mulVec (C.mulVec v)) =
      D.mulVec (σ ∘ (table J C C⁻¹ u).mulVec v) := by
    rw [← h]
    simp only [table, mulVec_mulVec, mul_assoc, mul_nonsing_inv_cancel_left _ _ hu]
  have a (u v : Vec r) : D.mulVec ((table K D D⁻¹ u).mulVec v) = (K (D.mulVec u)).mulVec (D.mulVec v) := by
    simp only [table, mulVec_mulVec, mul_assoc, mul_nonsing_inv_cancel_left _ _ hv]
  constructor
  · intro hg u v
    have he := hg (C.mulVec u) (C.mulVec v)
    change E.mulVec _ = (K (E.mulVec _)).mulVec (E.mulVec _) at he
    rw [t, h, h, ← a] at he
    simpa only [mulVec_mulVec, nonsing_inv_mul _ hv,
      nonsing_inv_mul_cancel_left _ _ hv, one_mulVec] using congrArg D⁻¹.mulVec he
  intro hg u v
  have he (u : Vec r) : C.mulVec (C⁻¹.mulVec u) = u := by rw [mulVec_mulVec, mul_nonsing_inv _ hu, one_mulVec]
  change E.mulVec _ = (K (E.mulVec _)).mulVec (E.mulVec _)
  rw [← he u, ← he v, t, h, h, hg, a]

theorem intertwines_iff_constants (hc : C.det ≠ 0) (hd : D.det ≠ 0) :
    Intertwines σ J K (D * (C.map σ)⁻¹) ↔ σ ∘ constants J C C⁻¹ = constants K D D⁻¹ := by
  rw [mapped_table hc hd]
  have hs (i : Fin r) : σ ∘ Pi.single i (1:ℂ) = Pi.single i 1 := by ext; simp [Pi.single_apply]
  constructor
  · intro h
    funext ⟨i, j, k⟩
    have he := congrFun (h (Pi.single i 1) (Pi.single k 1)) j
    simpa [hs, constants, Matrix.mulVec, dotProduct, Pi.single_apply] using he
  intro h u v
  have he : (table J C C⁻¹ u).map σ = table K D D⁻¹ (σ ∘ u) := by
    ext i j
    change σ (table J C C⁻¹ u i j) = _
    simp only [expand_table, map_sum, map_mul, Function.comp_apply]
    exact Finset.sum_congr rfl fun k _ => congrArg (σ (u k) * ·) (congrFun h (k, i, j))
  rw [← he, mapVec]

private theorem constants_expression (J : Operation r) (i : Fin r × Fin r × Fin r) :
    Expression (fun z : (Fin r × Fin r) ⊕ (Fin r × Fin r) → ℂ =>
      constants J (fun i j => z (.inl (i, j))) (fun i j => z (.inr (i, j))) i) := by
  let I := (Fin r × Fin r) ⊕ (Fin r × Fin r)
  let C (z : I → ℂ) : Mat r := fun i j => z (.inl (i, j))
  let D (z : I → ℂ) : Mat r := fun i j => z (.inr (i, j))
  have hv (a b : Fin r) : Expression (fun z => J ((C z).mulVec (Pi.single i.1 1)) a b) := by
    have he (z : I → ℂ) : J ((C z).mulVec (Pi.single i.1 1)) a b =
        ∑ t, C z t i.1 * J (Pi.single t 1) a b := by
      rw [expand ((C z).mulVec (Pi.single i.1 1))]
      simp [Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.sum_apply, Matrix.smul_apply]
    simp only [he]
    exact Expression.sum fun t => (Expression.proj _).mul (Expression.const _)
  change Expression (fun z => (D z * J ((C z).mulVec (Pi.single i.1 1)) * C z) i.2.1 i.2.2)
  exact Expression.sum fun j =>
    (Expression.sum fun t => (Expression.proj _).mul (hv t j)).mul (Expression.proj _)

variable {d : ℕ} {p : PrimeChart.Pol d}

/-- The flag and the structure constants must descend together. -/
theorem comparesWith_iff_algebraic (V : Variation (model p) r) (x : part p)
    (hx : ∀ i, IsAlgebraic ℚ ((back p x).val i)) (J : Operation r) (hJ : J.Flat V) :
    ComparesWith V J ↔ ∃ C F, Normalized V x C F ∧ AlgebraicJets F ∧
      ∀ i, IsAlgebraic ℚ (constants J C C⁻¹ i) := by
  constructor
  · intro h
    obtain ⟨N, _, hN⟩ := exists_order V.label p.totalDegree
    let S := {s | ∃ C F, Normalized V x C F ∧ Sum.elim (sample F N) (constants J C C⁻¹) = s}
    have hs (σ : ArithmeticAut) : ∀ s ∈ S, σ ∘ s ∈ S := by
      rintro _ ⟨C, F, hF, rfl⟩
      obtain ⟨E, _, hE, he⟩ := h σ x x (funext fun i => (σ.fix (hx i)).symm)
      obtain ⟨G, hG, hg⟩ := he _ _ hF
      have hi : Intertwines σ J J ((E * C.map σ) * (C.map σ)⁻¹) := by
        rw [mul_assoc, mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (map_det hF.basis)), mul_one]
        exact hE
      refine ⟨_, _, hG, funext fun i => ?_⟩
      cases i with
      | inl i => exact (congrFun (map_sample N σ hF.analytic hG.analytic hg) i).symm
      | inr i => exact (congrFun ((intertwines_iff_constants hF.basis hG.basis).mp hi) i).symm
    have ht := samples_test_with V x N (constants J) (constants_expression J)
    obtain ⟨U, hU⟩ := exists_normalized V x (V.polarized _ _ (V.covers x)).basis (fun _ => rfl)
    obtain ⟨s, ha, _⟩ := ht.exists_algebraic_path hs ⟨_, _, U, hU, rfl⟩
    obtain ⟨C, F, hF, he⟩ := s.property
    rw [← he] at ha
    exact ⟨C, F, hF, algebraicJets_of_sample hN hF (fun i => ha (.inl i)), fun i => ha (.inr i)⟩
  rintro ⟨C, F, hF, ha, hb⟩
  exact comparesWith_of_jets hF hx ha hJ fun σ =>
    (intertwines_iff_constants hF.basis hF.basis).mpr (funext fun i => σ.fix (hb i))

end
end ZilberPink.Coordinates.FlagJets.Recenter

/-! Algebraic Taylor data along ramified changes of parameter. -/

namespace ZilberPink.Coordinates.FlagJets.Recenter
open Matrix FrameConjugate PlaneVariation
noncomputable section
variable {d r : ℕ} {F : Vec d → Mat r} {s : ℂ → ℂ}

private theorem of_fixed {a : ℂ} (h : ∀ σ : ArithmeticAut, σ a = a) : IsAlgebraic ℚ a := by
  apply algebraic_of_finite_orbit
  apply (Set.finite_singleton a).subset
  rintro _ ⟨σ, rfl⟩
  exact h σ

theorem related_of_algebraic (hs : AnalyticAt ℂ s 0)
    (ht : ∀ k, IsAlgebraic ℚ (iteratedDeriv k s 0)) (σ : ArithmeticAut) (n : ℕ) :
    Related σ.toRingEquiv n s s := by
  refine ⟨hs, hs, fun m _ => ?_⟩
  unfold FrameTaylor.scaled OrbitDescent.Jet.coeff
  simp only [one_pow, one_mul, map_div₀, map_natCast]
  exact congrArg (· / (m.factorial : ℂ)) (σ.fix (ht m)).symm

theorem algebraic_power_jet (n k : ℕ) : IsAlgebraic ℚ (iteratedDeriv k (fun t : ℂ => t^n) 0) := by
  apply of_fixed
  intro σ
  have ht := ((Related.id (σ := σ.toRingEquiv) (n := k+1)).pow n).coeff (Nat.lt_succ_self k)
  simp only [OrbitDescent.Jet.coeff, map_div₀, map_natCast] at ht
  exact (div_left_inj' (Nat.cast_ne_zero.mpr k.factorial_ne_zero)).mp ht.symm

theorem AlgebraicJets.arc_path (h : AlgebraicJets F)
    (hf : ∀ i j, AnalyticAt ℂ (fun t => F t i j) 0) (N : ℕ)
    (hs : AnalyticAt ℂ s 0) (h₀ : s 0 = 0) (ht : ∀ k, IsAlgebraic ℚ (iteratedDeriv k s 0))
    (i j : Fin r) (k : ℕ) : IsAlgebraic ℚ (iteratedDeriv k (fun t => F (arc d N (s t)) i j) 0) := by
  apply of_fixed
  intro σ
  have hr (v) (l) : σ (rayJet F v i j l) = rayJet F (σ ∘ v) i j l := by
    apply rays_of_field (σ := σ.toRingEquiv) (algebraicClosure ℚ ℂ)
      (fun a ha => σ.fix (mem_algebraicClosure_iff.mp ha)) (hf i j) _ v l
    exact fun u hu l' => mem_algebraicClosure_iff.mpr (h u (fun t => mem_algebraicClosure_iff.mp (hu t)) i j l')
  have hz : arc d N (s 0) = 0 := by rw [h₀, arc_zero]
  exact analytic_path (x := arc d N ∘ s) (y := arc d N ∘ s) (σ := σ.toRingEquiv)
    (hf i j) (hf i j) (fun v l _ => hr v l) (fun a => (related_of_algebraic hs ht σ _).pow _) hz hz

theorem AlgebraicJets.arc (h : AlgebraicJets F) (hf : ∀ i j, AnalyticAt ℂ (fun t => F t i j) 0)
    (N : ℕ) (i j : Fin r) (k : ℕ) : IsAlgebraic ℚ (iteratedDeriv k (fun t => F (arc d N t) i j) 0) := by
  have hq (l : ℕ) : IsAlgebraic ℚ (iteratedDeriv l (fun t : ℂ => t) 0) := by
    simpa only [pow_one] using algebraic_power_jet 1 l
  exact h.arc_path hf N analyticAt_id rfl hq i j k

open AffinePrincipal in
/-- At an algebraic point a finite sample suffices. The basis for the
sample also gives the structure constants of the flat operation. -/
theorem comparesWith_iff_sample {p : PrimeChart.Pol d} (V : Variation (model p) r) (x : part p)
    (hx : ∀ i, IsAlgebraic ℚ ((back p x).val i)) (J : Operation r) (hJ : J.Flat V)
    {N : ℕ} (hN : Determines V.label p.totalDegree N) :
    ComparesWith V J ↔ ∃ C F, Normalized V x C F ∧
      (∀ i, IsAlgebraic ℚ (sample F N i)) ∧ ∀ i, IsAlgebraic ℚ (constants J C C⁻¹ i) := by
  rw [comparesWith_iff_algebraic V x hx J hJ]
  constructor
  · rintro ⟨C, F, hF, h, hb⟩
    exact ⟨C, F, hF, fun ⟨i, j, k⟩ => h.arc hF.analytic N i j k, hb⟩
  rintro ⟨C, F, hF, h, hb⟩
  exact ⟨C, F, hF, algebraicJets_of_sample hN hF h, hb⟩

end
end ZilberPink.Coordinates.FlagJets.Recenter
