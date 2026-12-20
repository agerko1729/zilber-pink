import ZilberPink.GaloisFunctionInclusion
import ZilberPink.ModularDescentIsometry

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
