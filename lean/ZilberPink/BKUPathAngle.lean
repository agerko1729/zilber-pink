import ZilberPink.PointMotionTrace

/-!
# A common intermediate point away from the puncture directions

Each removed value excludes at most one candidate as seen from
each of the two endpoints. The angular margin depends only on
the number of removed points, even when some coalesce.
-/

namespace ZilberPink.Coordinates.PunctureChain

open Filter Set Metric
open scoped Topology
noncomputable section

private def vertex {n : ℕ} (i : Fin n) : ℂ := (1/2:ℝ) + (i.val:ℂ) * Complex.I

def endpoint (b : Bool) : ℂ := if b then 1 else 0

private theorem transverse_vertex {n : ℕ} (b : Bool) {i j : Fin n} (h : i ≠ j) :
    ((vertex i - endpoint b) * star (vertex j - endpoint b)).im ≠ 0 := by
  intro he
  have hn : (i.val:ℝ) ≠ j.val := by exact_mod_cast (Fin.val_injective.ne h)
  apply hn
  cases b <;> simp [endpoint,vertex,Complex.mul_im] at he <;> linarith

private theorem angular_margin (n : ℕ) : ∃ η : ℝ, 0 < η ∧ ∀ (b : Bool) (i j : Fin n) (z w : ℂ),
    |z.im| < η → |w.im| < η →
    Complex.exp z * (vertex i - endpoint b) = Complex.exp w * (vertex j - endpoint b) → i = j := by
  let D := fun (b : Bool) (i j : Fin n) (t : ℝ) =>
    (Complex.exp ((t:ℂ)*Complex.I) * (vertex i - endpoint b) * star (vertex j - endpoint b)).im
  have hz : ∀ᶠ t in 𝓝 (0:ℝ), ∀ b i j, i ≠ j → D b i j t ≠ 0 := by
    refine eventually_all.mpr fun b => eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : i = j
    · exact .of_forall fun _ he => (he h).elim
    have hc : Continuous (D b i j) := by unfold D; fun_prop
    have hn : D b i j 0 ≠ 0 := by simpa [D] using transverse_vertex b h
    exact (hc.continuousAt.eventually_ne hn).mono fun _ ht _ => ht
  obtain ⟨s,hs,hh⟩ := Metric.eventually_nhds_iff.mp hz
  refine ⟨s/2,by positivity,fun b i j z w hz hw he => ?_⟩
  by_contra h
  have ht : dist (z-w).im 0 < s := by
    rw [dist_zero_right,Real.norm_eq_abs,Complex.sub_im]
    exact (abs_sub _ _).trans_lt (by linarith)
  apply hh ht b i j h
  let A := vertex i - endpoint b
  let B := vertex j - endpoint b
  have hq : Complex.exp (z-w) * A = B := by
    rw [Complex.exp_sub,div_mul_eq_mul_div,div_eq_iff (Complex.exp_ne_zero _)]
    exact he.trans (mul_comm _ _)
  rw [← Complex.re_add_im (z-w), Complex.exp_add, ← Complex.ofReal_exp] at hq
  have hm : (B * star B).im = 0 := by simp [Complex.mul_im]; ring
  have hd : (Real.exp (z-w).re:ℂ) * (Complex.exp (((z-w).im:ℂ)*Complex.I) * A * star B) = B * star B := by
    rw [← mul_assoc,← mul_assoc,hq]
  have hd' := congrArg Complex.im hd
  rw [hm,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero] at hd'
  exact (mul_eq_zero.mp hd').resolve_left (Real.exp_ne_zero _)

theorem exists_vertex (n : ℕ) : ∃ η W : ℝ, 0 < η ∧ 1 ≤ W ∧
    ∀ P : Finset ℂ, P.card ≤ n → ∃ v : ℂ, ∀ b : Bool, v ≠ endpoint b ∧ ‖v-endpoint b‖ ≤ W ∧
      ∀ z : ℂ, |z.im| < η → endpoint b + Complex.exp z * (v-endpoint b) ∉ P := by
  classical
  obtain ⟨η,hη,hh⟩ := angular_margin (2*n+1)
  obtain ⟨W,hW⟩ := (finite_range (fun p : Bool × Fin (2*n+1) => ‖vertex p.2 - endpoint p.1‖)).bddAbove
  refine ⟨η,max W 1,hη,le_max_right _ _,fun P hp => ?_⟩
  have he : ∃ i : Fin (2*n+1), ∀ b z, |z.im| < η →
      endpoint b + Complex.exp z * (vertex i - endpoint b) ∉ P := by
    by_contra! h
    choose b z hz hv using h
    let f : Fin (2*n+1) → Bool × ↥P := fun i => (b i, ⟨_,hv i⟩)
    have hi : Function.Injective f := by
      intro i j he
      have h₁ : b i = b j := congrArg Prod.fst he
      have h₂ : endpoint (b i) + Complex.exp (z i) * (vertex i - endpoint (b i)) =
          endpoint (b j) + Complex.exp (z j) * (vertex j - endpoint (b j)) := congrArg (fun p => p.2.val) he
      rw [h₁] at h₂
      exact hh (b j) i j _ _ (hz i) (hz j) (add_left_cancel h₂)
    have hk := Fintype.card_le_of_injective f hi
    simp only [Fintype.card_fin,Fintype.card_prod,Fintype.card_bool,Fintype.card_coe] at hk
    omega
  obtain ⟨i,hi⟩ := he
  refine ⟨vertex i,fun b => ⟨?_,(hW ⟨(b,i),rfl⟩).trans (le_max_left _ _),hi b⟩⟩
  intro h
  have ht := congrArg Complex.re h
  cases b <;> norm_num [endpoint,vertex,Complex.mul_re] at ht

end
end ZilberPink.Coordinates.PunctureChain
