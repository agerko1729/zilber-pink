import ZilberPink.BoundaryFamilyPolynomial

/-! Removing a determinant zero by a column operation that
preserves every filtration step and varies regularly. -/

namespace ZilberPink.Fuchsian.BoundaryFamily

open Filter Set Coordinates ArithmeticKernel PlaneFlag PlaneBundle
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {n h r : ℕ} {x : Vec h} {C : Specialization.Chart x n} (a : Fin r → ℤ)

theorem kernel_column {A : Vec n → Mat r} (h : ArithmeticKernel.Regular C A) (hd : (A 0).det = 0) :
    ∃ (v : Vec n → Vec r) (j : Fin r), (∀ i, RegularOverAlgebraics C.g (fun y => v y i)) ∧
      ∀ᶠ y in 𝓝 0, (A y).mulVec (v y) = 0 ∧ v y j ≠ 0 ∧ ∀ i, v y i ≠ 0 → a j ≤ a i := by
  obtain ⟨B,hB,hp⟩ := h.projector
  obtain ⟨u,hu,he⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hd
  have hv : ∃ i, (B 0).col i ≠ 0 := by
    by_contra! hn
    have ht : B 0 = 0 := Matrix.ext fun i j => congrFun (hn j) i
    have hc := hp.self_of_nhds.2 u he
    rw [ht,Matrix.zero_mulVec] at hc
    exact hu hc.symm
  obtain ⟨i,hi⟩ := hv
  let v := fun y => (B y).col i
  obtain ⟨j,hj,hq⟩ := min_nonzero a hi
  have hz (k) : ∀ᶠ y in 𝓝 (0:Vec n), v y k ≠ 0 → a j ≤ a k := by
    by_cases hb : v 0 k = 0
    · exact ((hB k i).eventually_zero C.relations hb).mono fun _ h hn => (hn h).elim
    exact Eventually.of_forall fun _ _ => hq k hb
  refine ⟨v,j,fun k => hB k i,?_⟩
  filter_upwards [hp,((hB j i).analyticAt C.analytic).continuousAt.eventually_ne hj,eventually_all.mpr hz]
    with y hp hj hz
  refine ⟨?_,hj,hz⟩
  change v y ∈ (A y).mulVecLin.ker
  rw [←hp.1,Matrix.range_mulVecLin]
  exact Submodule.subset_span (mem_range_self i)

variable {B : Vec n → PolMat r}

theorem PolyFrame.reduce (hB : PolyFrame C B) (hd : (B 0).det ≠ 0) (hz : (evaluate (B 0) 0).det = 0) :
    ∃ D : Vec n → PolMat r, PolyFrame C D ∧ (D 0).det ≠ 0 ∧ (D 0).det.natDegree < (B 0).det.natDegree ∧
      ∀ᶠ y in 𝓝 0, ∀ t : ℂ, t ≠ 0 → (evaluate (B y) t).det ≠ 0 → (evaluate (D y) t).det ≠ 0 ∧
        ∀ p, step a (evaluate (B y) t) p = step a (evaluate (D y) t) p := by
  obtain ⟨v,j,hv,he⟩ := kernel_column a hB.regular hz
  let w := fun y i => ∑ k, B y i k * Polynomial.C (v y k)
  let u := fun y i => (w y i).divX
  let D := fun y => (B y).updateCol j (u y)
  have hD : PolyFrame C D := by
    intro i k
    simp only [D,Matrix.updateCol_apply]
    split_ifs
    · exact (Poly.sum Finset.univ fun l => (hB i l).mul (Poly.constant (hv l))).divX
    exact hB i k
  have hw (y) (i) (t) : (w y i).eval t = (evaluate (B y) t).mulVec (v y) i := by
    simp only [w,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C]
    rfl
  let V := fun y t i => (u y i).eval t
  have hh (y) (t) : evaluate (D y) t = (evaluate (B y) t).updateCol j (V y t) := by
    ext i k
    simp only [evaluate,D,Matrix.map_apply,Matrix.updateCol_apply]
    split <;> rfl
  have hu (y) (hy : (evaluate (B y) 0).mulVec (v y) = 0) (t : ℂ) :
      t • V y t = (evaluate (B y) t).mulVec (v y) := by
    funext i
    have ht := congrArg (Polynomial.eval t) (Polynomial.X_mul_divX_add (w y i))
    simpa only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,
      Polynomial.coeff_zero_eq_eval_zero,hw,hy,Pi.zero_apply,add_zero,Pi.smul_apply,smul_eq_mul] using ht
  have hk (y) (hy : (evaluate (B y) 0).mulVec (v y) = 0) (t : ℂ) :
      t * (evaluate (D y) t).det = v y j * (evaluate (B y) t).det := by
    rw [hh,←Matrix.det_updateCol_smul,hu y hy,Atlas.RegularMatrix.update_mulVec]
  have h₀ : Polynomial.X * (D 0).det = Polynomial.C (v 0 j) * (B 0).det := by
    apply Polynomial.funext
    intro t
    rw [Polynomial.eval_mul,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,←evaluate_det,←evaluate_det]
    exact hk 0 he.self_of_nhds.1 t
  have hj := he.self_of_nhds.2.1
  have hn := right_ne_zero_of_mul (h₀.trans_ne (mul_ne_zero (Polynomial.C_ne_zero.mpr hj) hd))
  refine ⟨D,hD,hn,?_,?_⟩
  · have hg := congrArg Polynomial.natDegree h₀
    rw [Polynomial.natDegree_mul Polynomial.X_ne_zero hn,Polynomial.natDegree_X,Polynomial.natDegree_C_mul hj] at hg
    omega
  filter_upwards [he] with y hy t ht hb
  have hd := right_ne_zero_of_mul ((hk y hy.1 t).trans_ne (mul_ne_zero hy.2.1 hb))
  refine ⟨hd,(upper_iff a hb hd).mp ?_⟩
  have ha := (upper_iff a hb hb).mpr fun _ => rfl
  rw [hh]
  exact ha.update (hu y hy.1 t) ht hy.2.2

theorem PolyFrame.adapt (hB : PolyFrame C B) (hd : (B 0).det ≠ 0) :
    ∃ D : Vec n → PolMat r, PolyFrame C D ∧ (evaluate (D 0) 0).det ≠ 0 ∧
      ∀ᶠ y in 𝓝 0, ∀ t : ℂ, t ≠ 0 → (evaluate (B y) t).det ≠ 0 →
        ∀ p, step a (evaluate (B y) t) p = step a (evaluate (D y) t) p := by
  generalize he : (B 0).det.natDegree = k
  induction k using Nat.strong_induction_on generalizing B with
  | h k ih =>
    by_cases hz : (evaluate (B 0) 0).det = 0
    · obtain ⟨D,hD,hd,hk,he'⟩ := hB.reduce a hd hz
      obtain ⟨F,hF,hn,hf⟩ := ih _ (hk.trans_eq he) hD hd rfl
      refine ⟨F,hF,hn,?_⟩
      filter_upwards [he',hf] with y he hf t ht hb p
      exact ((he t ht hb).2 p).trans (hf t ht (he t ht hb).1 p)
    exact ⟨B,hB,hz,Eventually.of_forall fun _ _ _ _ _ => rfl⟩

end
end ZilberPink.Fuchsian.BoundaryFamily
