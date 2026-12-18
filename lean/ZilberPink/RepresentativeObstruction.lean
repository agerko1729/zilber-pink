import ZilberPink.ArithmeticPatch

/-!
# A necessary condition on the comparison in nonzero weight

The real dilation in the Hodge torus has velocity equal to
the weight times the identity. In positive rank and nonzero
weight a representative must lift a nonzero scalar. In particular,
a locally constant marking obstructs accumulation of representatives.
-/

namespace ZilberPink.Coordinates

open Filter
open scoped Topology

variable {r : ℕ}

/-- Velocity of the real dilation in the Hodge torus. -/
theorem weight_mem_lie (w : ℤ) (a : Fin r → ℤ) (B : Mat r) (hB : B.det ≠ 0) :
    (w : ℂ) • (1 : Mat r) ∈ lie (pointGroup w a B) := by
  have he (x : ℝ) : torusFlow w a B 1 x = Complex.exp ((x : ℂ) * (w : ℂ)) • (1 : Mat r) := by
    rw [torusFlow, mul_one, ← Complex.ofReal_exp, torusOperator_real w a B hB _ (Real.exp_ne_zero _),
      Complex.ofReal_exp, ← Complex.exp_int_mul, mul_comm]
  have hd : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * (w : ℂ))) (w : ℂ) 0 := by
    simpa only [id_eq, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul] using
      (((hasDerivAt_id ((0 : ℝ) : ℂ)).mul_const (w : ℂ)).cexp).comp_ofReal
  have hf : (fun i j => deriv (fun t => torusFlow w a B 1 t i j) 0) = (w : ℂ) • (1 : Mat r) := by
    funext i j
    simp only [he, Matrix.smul_apply, smul_eq_mul]
    exact (hd.mul_const _).deriv
  rw [← hf]
  exact torusFlow_deriv_mem w a B hB 1

theorem one_mem_lie_of_weight_ne_zero {w : ℤ} (hw : w ≠ 0) (a : Fin r → ℤ)
    (B : Mat r) (hB : B.det ≠ 0) : (1 : Mat r) ∈ lie (pointGroup w a B) := by
  have hn : (w : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hw
  simpa only [smul_smul, inv_mul_cancel₀ hn, one_smul] using
    smul_mem_lie (w : ℂ)⁻¹ (weight_mem_lie w a B hB)

/-- Algebraic coordinates retain their value in every specialization. -/
theorem FrameTuple.matrix_eq_of_algebraic {n : ℕ} {x y : Vec (n + r * r)}
    (hs : Specialization.Specializes x y) (ha : ∀ i j, IsAlgebraic ℚ (FrameTuple.matrix n r x i j)) :
    FrameTuple.matrix n r y = FrameTuple.matrix n r x := by
  ext i j
  let b : algebraicClosure ℚ ℂ := ⟨FrameTuple.matrix n r x i j, mem_algebraicClosure_iff.mpr (ha i j)⟩
  have he := hs (MvPolynomial.X (Fin.natAdd n (finProdFinEquiv (i, j))) - MvPolynomial.C b)
  simp only [MvPolynomial.eval₂_sub, MvPolynomial.eval₂_X, MvPolynomial.eval₂_C, sub_eq_zero] at he
  exact he rfl

namespace Variation

variable {X : Type} [TopologicalSpace X] {n s d : ℕ} {M : ProjectiveModel X n}
    {V : Variation M r} {Y : Subvariety X}

namespace MarkedGraph

variable {q : V.MarkedGraph Y} {v : Vec q.t}

/-- In nonzero weight, every representative lifts the scalar identity. -/
theorem Representative.one_mem_range (h : q.Representative v) (hw : V.weight ≠ 0) :
    (1 : Mat r) ∈ (derivativeAt q.Ψ v).range := by
  obtain ⟨_, W, _, _, hx, G, hG, hl, hn⟩ := h
  obtain ⟨hi, hle⟩ := hn.self hx
  exact hl (lieSpace_mono (V.markedGroup_rational hi) hG hle
    (one_mem_lie_of_weight_ne_zero hw _ _ (V.polarized _ _ hi).basis))

/-- A locally constant marking rules out representatives on an
entire neighborhood of the center. -/
theorem not_mem_closure_representative_of_constant (q : V.MarkedGraph Y)
    (hr : 0 < r) (hw : V.weight ≠ 0) (h : ∀ᶠ v in 𝓝 0, q.Ψ v = 1) :
    (0 : Vec q.t) ∉ closure {v | q.Representative v} := by
  intro hc
  obtain ⟨v, hv, hrep⟩ := mem_closure_iff_nhds.mp hc _ h.eventually_nhds
  obtain ⟨u, hu⟩ := Representative.one_mem_range hrep hw
  rw [derivativeAt_congr (show q.Ψ =ᶠ[𝓝 v] fun _ => 1 from hv)] at hu
  let i : Fin r := ⟨0, hr⟩
  have he := congrArg (fun T : Mat r => T i i) hu
  change fderiv ℂ (fun _ : Vec q.t => (1 : Mat r) i i) v u = (1 : Mat r) i i at he
  simp at he

end MarkedGraph

namespace ArithmeticPatch

variable [IrreducibleSpace X] {x : X} {L : M.ImmersedPlot (whole X) x s}
    (D : V.ArithmeticPatch L) {w : Vec n} (h : D.Shift (L.q w)) (hq : AnalyticAt ℂ L.q w)
    (C : Specialization.Chart (D.lift w) d) (hp : (D.frameChart h hq).RegularProjection C)
    (he : M.arithmeticClosure {(D.frameChart h hq).base 0} = (Y : Set X))

/-- A locally constant comparison with algebraic entries stays
constant on the arithmetic relation locus in the frame coordinates. -/
theorem not_mem_closure_representative_of_algebraic_constant (hr : 0 < r) (hw : V.weight ≠ 0)
    (ha : ∀ i j, IsAlgebraic ℚ (D.c (L.q w) i j))
    (hc : ∀ᶠ v in 𝓝 (L.q w), D.c v = D.c (L.q w)) :
    (0 : Vec d) ∉ closure {v | ((D.frameChart h hq).restrict C hp he).Representative v} := by
  let q := (D.frameChart h hq).restrict C hp he
  apply q.not_mem_closure_representative_of_constant hr hw
  let p : Vec d → Vec s := q.p
  have h₀ : p 0 = 0 := q.center
  have ha' : AnalyticAt ℂ p 0 := q.holomorphic
  have ht : Tendsto (fun v => L.q w + p v) (𝓝 0) (𝓝 (L.q w)) := by
    simpa only [h₀, add_zero] using
      (tendsto_const_nhds (x := L.q w)).add ha'.continuousAt.tendsto
  have hl : FrameTuple.matrix n r (D.lift w) = D.c (L.q w) := FrameTuple.matrix_pack _ _
  filter_upwards [C.lands, ht.eventually hc] with v hs hcv
  change (D.c (L.q w + p v))⁻¹ * FrameTuple.matrix n r (C.g v) = 1
  rw [hcv, FrameTuple.matrix_eq_of_algebraic hs (hl.symm ▸ ha), hl]
  exact Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h.invertible)

theorem not_mem_closure_representative_of_identity (hr : 0 < r) (hw : V.weight ≠ 0)
    (hc : ∀ᶠ v in 𝓝 (L.q w), D.c v = 1) :
    (0 : Vec d) ∉ closure {v | ((D.frameChart h hq).restrict C hp he).Representative v} := by
  apply D.not_mem_closure_representative_of_algebraic_constant h hq C hp he hr hw
  · intro i j
    rw [hc.self_of_nhds, Matrix.one_apply]
    split
    · exact isAlgebraic_one
    · exact isAlgebraic_zero
  · exact hc.mono fun _ hv => hv.trans hc.self_of_nhds.symm

end ArithmeticPatch
end Variation
end ZilberPink.Coordinates
