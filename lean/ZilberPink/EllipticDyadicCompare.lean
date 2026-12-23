import ZilberPink.GaloisFunctionInclusion
import ZilberPink.ModularDescentIsometry
import ZilberPink.EllipticDyadicContinuation
import ZilberPink.GaloisFunctionDiagram
import ZilberPink.GaloisFunctionPath
import ZilberPink.EllipticMotionFiber

/-! A common moving projective germ compares two rank-two Betti characters on fourth powers. -/

/-! A return computed in any initial frame has the same power traces as its Betti loop. -/

namespace ZilberPink.EllipticDyadic

open PathCover Set Function Filter
open scoped Topology
noncomputable section

open Coordinates Fuchsian Infinitesimal ScottMotion.Restriction RiemannCover Matrix AffineLine
open scoped Matrix.Norms.Frobenius

variable {P D : Finset ℂ} {r : ℕ} {V : Variation (model P) r} {A : ℂ → Mat r}
  (C : Realization V A) (h : P ⊆ D) {x : punctured D} {M : Mat r} (hm : M.det ≠ 0) (γ : Path x x)

include C h hm in
theorem det_power : (returnMatrix A γ M).det^2 = 1 := by
  rw [← returns h γ]
  exact FlatForm.return_det_sq (fun _ hz => C.analytic_connection hz) (FlatForm.horizontal C)
    (FlatForm.form_det C (inc h x).property) hm (γ.map (inc h).continuous)

include C hm in
theorem trace_power (k : ℕ) :
    (V.loopMatrices (classicalLine P) (inc h x) (incLoops h x (FundamentalGroup.fromPath (.mk γ)^k))).trace =
    ((returnMatrix A γ M)^k).trace := by
  let δ := γ.map (inc h).continuous
  let u := of (inc h x).val (inc h x).property
  let L := C.C u (inc h x).val
  have hL : IsUnit L.det := isUnit_iff_ne_zero.mpr (C.det u)
  let N := L⁻¹ * M
  have hN : IsUnit N.det := by
    unfold N
    rw [det_mul]
    exact (L.isUnit_nonsing_inv_det hL).mul (isUnit_iff_ne_zero.mpr hm)
  have he : L * N = M := mul_nonsing_inv_cancel_left _ _ hL
  have hi : SemiconjBy N (returnMatrix A δ M) (returnMatrix A δ L) := by
    unfold SemiconjBy
    rw [←he,returnMatrix_mul (fun t => C.analytic_connection (δ t).property) L N hN.ne_zero,
      ←mul_assoc,mul_nonsing_inv_cancel_left _ _ hN]
  rw [map_pow,map_pow,←returns h γ]
  change (V.loopMatrices (classicalLine P) (inc h x) (.fromPath (.mk δ))^k).trace =
    (returnMatrix A δ M ^ k).trace
  rw [←C.returnMatrix_eq_betti δ]
  change (returnMatrix A δ L ^ k).trace = _
  calc
    _ = (returnMatrix A δ L^k * N * N⁻¹).trace := by rw [mul_assoc,mul_nonsing_inv _ hN,mul_one]
    _ = (N * returnMatrix A δ M^k * N⁻¹).trace := by rw [(hi.pow_right k).eq]
    _ = _ := by rw [trace_mul_comm,nonsing_inv_mul_cancel_left _ _ hN]

end
end ZilberPink.EllipticDyadic

/-! ## Traces of fourth powers -/

namespace ZilberPink.EllipticDyadic

open PathCover Set Function Filter
open scoped Topology
noncomputable section

open Coordinates Fuchsian Infinitesimal EllipticMotion ProjectiveBranches RiemannCover
open ScottMotion.Restriction AffineLine
open scoped Matrix.Norms.Frobenius unitInterval

variable {P Q D E R : Finset ℂ} {F : PlaneFunction D R} {G : PlaneFunction E R}
    {V : Variation (model P) 2} {W : Variation (model Q) 2} {A B : ℂ → Mat 2}
    {x : punctured D} {y : punctured E} {z : punctured R}

def Realizes (A : ℂ → Mat 2) (J : ℂ → ℂ) (x : ℂ) (f : Row) : Prop :=
  ∃ U : ℂ → Mat 2, (∀ᶠ t in 𝓝 x, LinearAt A U t) ∧ (U x).det ≠ 0 ∧ Agrees x (row U) (f ∘ J)

theorem fourth_trace (C : Realization V A) (T : Realization W B) (hP : P ⊆ D) (hQ : Q ⊆ E)
    (hf : F.map x = z) (hg : G.map y = z) (hc : IsCoveringMap G.map)
    (hd : ∀ t ∉ D, deriv F.val t ≠ 0) (he : ∀ t ∉ E, deriv G.val t ≠ 0)
    {b : ℂ → ℂ} (hb : ContinuousAt b z.val) (h₀ : b z.val = 0) (hn : ∃ᶠ t in 𝓝 z.val, b t ≠ 0)
    (hv : Realizes A F.val x.val (vector b)) (hw : Realizes B G.val y.val (vector b))
    {i : Loops x} {j : Loops y} (hij : F.loopsTo hf i = G.loopsTo hg j) :
    (V.loopMatrices (classicalLine P) (inc hP x) (incLoops hP x (i^4))).trace =
      (W.loopMatrices (classicalLine Q) (inc hQ y) (incLoops hQ y (j^4))).trace := by
  obtain ⟨γ,δ,rfl,rfl,h⟩ := PlaneFunction.exists_paths hf hg hc hij
  obtain ⟨U,hu,hm,hs⟩ := hv
  obtain ⟨M,ht,hM,hr⟩ := hw
  obtain ⟨S⟩ := continued_return γ (fun _ ha => F.analytic ha) hd
    (fun _ ha => C.analytic_connection (fun hh => ha (hP hh))) hu hm hs
  obtain ⟨L⟩ := continued_return δ (fun _ ha => G.analytic ha) he
    (fun _ ha => T.analytic_connection (fun hh => ha (hQ hh))) ht hM hr
  let θ := fun t : I => F.val (γ t).val
  have hθ : θ = fun t : I => G.val (δ t).val := funext fun t => congrArg Subtype.val (h t)
  rw [←hθ] at L
  have hstart : θ 0 = z.val := by unfold θ;rw [γ.source];exact congrArg Subtype.val hf
  have hend : θ 1 = z.val := by unfold θ;rw [γ.target];exact congrArg Subtype.val hf
  have hcont : Continuous θ := continuous_subtype_val.comp (F.map.continuous.comp γ.continuous)
  have hvec : ContinuousAt (vector b) (θ 0) := by
    rw [hstart]
    apply continuousAt_pi.mpr
    intro k
    fin_cases k
    · exact hb.neg
    exact continuousAt_const
  have hne : vector b (θ 0) ≠ 0 := fun h => one_ne_zero (congrFun h 1 : (1:ℂ) = 0)
  have hk := Continuation.unique hcont hvec hne S L
  rw [hend] at hk
  have h₁ := det_power C hP hm γ
  have h₂ := det_power T hQ hM δ
  have hi : (returnMatrix A γ (U x.val)).det ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide)] at h₁
    exact zero_ne_one h₁
  obtain ⟨c,hh⟩ := scalar_of_turn hb h₀ hn hi hk
  rw [trace_power C hP hm γ,trace_power T hQ hM δ,hh,smul_pow,scalar_fourth h₁ h₂ hh,one_smul]

end
end ZilberPink.EllipticDyadic
