import ZilberPink.DiskFlowFinite

/-!
# Finite determination of jets in rational differential systems

Treat all unknown coefficients as constant state variables. Each
derivative of a rational observable is a fraction over the rationals
in the initial state. Noetherianity is applied on two copies of state
space. The first copy may be conjugated even if no analytic solution
has that conjugated initial state.
-/

namespace ZilberPink.Coordinates.FlagJets

open Filter Set MvPolynomial
open scoped Topology
noncomputable section

variable {Y I : Type} {L : I → Y → ℂ → ℂ} {u v : Y → ℂ → ℂ}

/-- Rational expressions regular at the marked points of a family. -/
inductive Regular (L : I → Y → ℂ → ℂ) : (Y → ℂ → ℂ) → Prop
  | const (q : ℚ) : Regular L (fun _ _ => (q : ℂ))
  | coord (i : I) : Regular L (L i)
  | add {u v : Y → ℂ → ℂ} : Regular L u → Regular L v → Regular L (fun y t => u y t + v y t)
  | mul {u v : Y → ℂ → ℂ} : Regular L u → Regular L v → Regular L (fun y t => u y t * v y t)
  | inv {u : Y → ℂ → ℂ} : Regular L u → (∀ y, u y 0 ≠ 0) → Regular L (fun y t => (u y t)⁻¹)
  | congr {u v : Y → ℂ → ℂ} : Regular L u → (∀ y, u y =ᶠ[𝓝 0] v y) → Regular L v

namespace Regular

theorem sum {J : Type} [Fintype J] {f : J → Y → ℂ → ℂ} (h : ∀ j, Regular L (f j)) :
    Regular L (fun y t => ∑ j, f j y t) := by
  classical
  have hh (s : Finset J) : Regular L (fun y t => ∑ j ∈ s, f j y t) := by
    induction s using Finset.induction_on with
    | empty => simpa using const (L := L) 0
    | insert j s hn ih => simpa only [Finset.sum_insert hn] using (h j).add ih
  exact hh _

theorem power (h : Regular L u) (n : ℕ) : Regular L (fun y t => (u y t)^n) := by
  induction n with
  | zero => simpa using const (L := L) 1
  | succ n ih => simpa only [pow_succ] using ih.mul h

theorem neg (h : Regular L u) : Regular L (fun y t => -u y t) := by
  simpa using (const (L := L) (-1)).mul h

theorem analytic (h : Regular L u) (ha : ∀ i y, AnalyticAt ℂ (L i y) 0) (y : Y) :
    AnalyticAt ℂ (u y) 0 := by
  induction h with
  | const _ => exact analyticAt_const
  | coord i => exact ha i y
  | add _ _ ih ik => exact ih.add ik
  | mul _ _ ih ik => exact ih.mul ik
  | inv _ hn ih => exact ih.inv (hn y)
  | congr _ he ih => exact ih.congr (he y)

private theorem fraction (h : Regular L u) :
    ∃ p q : MvPolynomial I ℚ, ∀ y, let e := aeval (R := ℚ) (fun i => L i y 0)
      e q ≠ 0 ∧ u y 0 = e p / e q := by
  induction h with
  | const c => exact ⟨C c, 1, by simp⟩
  | coord i => exact ⟨X i, 1, by simp⟩
  | add _ _ ih ik =>
    obtain ⟨p, q, h⟩ := ih
    obtain ⟨r, s, k⟩ := ik
    refine ⟨p*s+q*r, q*s, fun y => ?_⟩
    simp only [map_mul, map_add, (h y).2, (k y).2]
    exact ⟨mul_ne_zero (h y).1 (k y).1, div_add_div _ _ (h y).1 (k y).1⟩
  | mul _ _ ih ik =>
    obtain ⟨p, q, h⟩ := ih
    obtain ⟨r, s, k⟩ := ik
    refine ⟨p*r, q*s, fun y => ?_⟩
    simp only [map_mul, (h y).2, (k y).2]
    exact ⟨mul_ne_zero (h y).1 (k y).1, div_mul_div_comm ..⟩
  | inv _ hn ih =>
    obtain ⟨p, q, h⟩ := ih
    exact ⟨q, p, fun y => ⟨fun he => hn y (by rw [(h y).2, he, zero_div]), by simp [(h y).2]⟩⟩
  | congr _ he ih =>
    obtain ⟨p, q, h⟩ := ih
    exact ⟨p, q, fun y => ⟨(h y).1, (he y).self_of_nhds.symm.trans (h y).2⟩⟩

variable (ha : ∀ i y, AnalyticAt ℂ (L i y) 0) (hd : ∀ i, Regular L (fun y => deriv (L i y)))
include ha hd

private theorem diff (h : Regular L u) : Regular L (fun y => deriv (u y)) := by
  induction h with
  | const q => exact (const (L := L) 0).congr fun _ => .of_forall fun _ => by simp
  | coord i => exact hd i
  | add h k ih ik =>
    refine (ih.add ik).congr fun y => ?_
    filter_upwards [(h.analytic ha y).eventually_analyticAt, (k.analytic ha y).eventually_analyticAt] with t ht kt
    exact (deriv_fun_add ht.differentiableAt kt.differentiableAt).symm
  | mul h k ih ik =>
    refine ((ih.mul k).add (h.mul ik)).congr fun y => ?_
    filter_upwards [(h.analytic ha y).eventually_analyticAt, (k.analytic ha y).eventually_analyticAt] with t ht kt
    exact (deriv_fun_mul ht.differentiableAt kt.differentiableAt).symm
  | inv h hn ih =>
    refine (ih.neg.mul ((h.inv hn).power 2)).congr fun y => ?_
    have hk := h.analytic ha y
    filter_upwards [hk.eventually_analyticAt, hk.continuousAt.eventually_ne (hn y)] with t ht hne
    simpa only [div_eq_mul_inv, inv_pow] using (ht.differentiableAt.hasDerivAt.fun_inv hne).deriv.symm
  | congr _ he ih => exact ih.congr fun y => (he y).deriv

private theorem iterate (h : Regular L u) (k : ℕ) : Regular L (fun y => iteratedDeriv k (u y)) := by
  induction k with
  | zero => simpa only [iteratedDeriv_zero] using h
  | succ k ih => simpa only [iteratedDeriv_succ] using ih.diff ha hd

/-- The order is uniform in the two solutions and the field map. -/
theorem uniform_order [Finite I] (h : Regular L u) :
    ∃ N : ℕ, 0 < N ∧ ∀ y z (σ : ℂ →+* ℂ),
      (∀ k < N, σ (iteratedDeriv k (u y) 0) = iteratedDeriv k (u z) 0) →
      ∀ k, σ (iteratedDeriv k (u y) 0) = iteratedDeriv k (u z) 0 := by
  classical
  choose p q he using fun k => (h.iterate ha hd k).fraction
  let w : ℕ → MvPolynomial (I ⊕ I) ℚ := fun k =>
    rename Sum.inl (p k) * rename Sum.inr (q k) - rename Sum.inr (p k) * rename Sum.inl (q k)
  obtain ⟨T, hT⟩ := Fuchsian.FilteredLine.DifferentialTests.finite_polynomials
    (fun k => map (algebraMap ℚ ℂ) (w k))
  refine ⟨T.sup id + 1, Nat.zero_lt_succ _, fun y z σ hshort => ?_⟩
  let x := Sum.elim (fun i => σ (L i y 0)) (fun i => L i z 0)
  have hg (b : MvPolynomial I ℚ) : aeval (x ∘ Sum.inl) b = σ (aeval (fun i => L i y 0) b) :=
    AlgHom.congr_fun (show aeval (x ∘ Sum.inl) = σ.toRatAlgHom.comp (aeval (fun i => L i y 0)) from
      algHom_ext (fun i => by simp [x])) b
  have hh (k : ℕ) : eval x (map (algebraMap ℚ ℂ) (w k)) = 0 ↔
      σ (iteratedDeriv k (u y) 0) = iteratedDeriv k (u z) 0 := by
    rw [eval_map]
    change aeval x (w k) = 0 ↔ _
    rw [(he k y).2, (he k z).2, map_div₀, div_eq_div_iff ((map_ne_zero σ).mpr (he k y).1) (he k z).1]
    simp only [w, map_sub, map_mul, aeval_rename, hg, sub_eq_zero]
    rfl
  exact fun k => (hh k).mp (hT x (fun j hj => (hh j).mpr
    (hshort j (Nat.lt_succ_of_le (Finset.le_sup (f := id) hj)))) k)

theorem iterate_mem (h : Regular L u) (K : IntermediateField ℚ ℂ)
    (y : Y) (hy : ∀ i, L i y 0 ∈ K) (k : ℕ) : iteratedDeriv k (u y) 0 ∈ K := by
  have hh {v : Y → ℂ → ℂ} (hv : Regular L v) : v y 0 ∈ K := by
    induction hv with
    | const q => exact K.algebraMap_mem q
    | coord i => exact hy i
    | add _ _ ih ik => exact K.add_mem ih ik
    | mul _ _ ih ik => exact K.mul_mem ih ik
    | inv _ _ ih => exact K.inv_mem ih
    | congr _ he ih => exact (he y).self_of_nhds ▸ ih
  exact hh (h.iterate ha hd k)

end Regular

end
end ZilberPink.Coordinates.FlagJets
