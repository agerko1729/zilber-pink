import ZilberPink.OrbitSymmetric

/-!
# Roots and multiplicities in a family of sheets

A separating linear form gives a monic product with holomorphic
coefficients. A vertical derivative detects when a point of
the multiset occurs exactly once for that form.
-/

namespace ZilberPink.Coordinates

open Set Filter ComplexGerms ComplexGerms.OrbitSymmetric
open scoped Topology

variable {N k n : ℕ} (G : Fin N → Vec k → Vec n) (l : Vec n →L[ℂ] ℂ)

noncomputable def sheetProduct (p : Vec k × ℂ) : ℂ := ∏ i, (p.2 - l (G i p.1))

noncomputable def sheetDerivative (p : Vec k × ℂ) : ℂ :=
  fderiv ℂ (sheetProduct G l) p (0, 1)

theorem analytic_sheetProduct {u : Vec k} (hc : ∀ i, ContinuousAt (G i) u)
    (hm : BoundedMoments G u) (z : ℂ) : AnalyticAt ℂ (sheetProduct G l) (u, z) := by
  let F : Fin N → Vec k → Vec 1 := fun i t _ => l (G i t)
  have hF : BoundedMoments F u := by
    intro b
    simp only [Fin.prod_univ_one, F]
    exact analyticAt_orbitSum hc hm (f := fun x => l x ^ (b 0).val) fun _ => (l.analyticAt _).pow _
  exact hF.analytic_characteristic 0 z

theorem analytic_sheetDerivative {p : Vec k × ℂ} (ha : AnalyticAt ℂ (sheetProduct G l) p) :
    AnalyticAt ℂ (sheetDerivative G l) p :=
  ((ContinuousLinearMap.apply ℂ ℂ ((0, 1) : Vec k × ℂ)).analyticAt _).comp ha.fderiv

theorem sheetProduct_zero_iff (u : Vec k) (z : ℂ) : sheetProduct G l (u, z) = 0 ↔ ∃ i, z = l (G i u) := by
  simp [sheetProduct, Finset.prod_eq_zero_iff, sub_eq_zero]

theorem sheetDerivative_root {u : Vec k} {z : ℂ} (ha : AnalyticAt ℂ (sheetProduct G l) (u, z))
    (i : Fin N) (hz : z = l (G i u)) :
    sheetDerivative G l (u, z) = ∏ j ∈ Finset.univ.erase i, (z - l (G j u)) := by
  let h : ℂ → ℂ := fun t => ∏ j ∈ Finset.univ.erase i, (t - l (G j u))
  have hh : AnalyticAt ℂ h z := Finset.analyticAt_fun_prod _ fun j _ => analyticAt_id.sub analyticAt_const
  have hd : HasDerivAt (fun t => sheetProduct G l (u, t)) (sheetDerivative G l (u, z)) z :=
    ha.differentiableAt.hasFDerivAt.comp_hasDerivAt z ((hasDerivAt_const z u).prodMk (hasDerivAt_id z))
  have he : (fun t => sheetProduct G l (u, t)) = fun t => (t - z) * h t := by
    funext t
    unfold sheetProduct
    rw [hz]
    exact (Finset.mul_prod_erase _ _ (Finset.mem_univ i)).symm
  rw [he] at hd
  have he' := ((hasDerivAt_id z).sub_const z).mul hh.differentiableAt.hasDerivAt
  exact hd.unique (by simpa only [id_eq, sub_self, zero_mul, one_mul, add_zero] using he')

theorem sheetDerivative_ne_zero_iff {u : Vec k} {z : ℂ} (ha : AnalyticAt ℂ (sheetProduct G l) (u, z))
    (i : Fin N) (hz : z = l (G i u)) :
    sheetDerivative G l (u, z) ≠ 0 ↔ ∀ j, z = l (G j u) → j = i := by
  rw [sheetDerivative_root G l ha i hz, Finset.prod_ne_zero_iff]
  simp only [Finset.mem_erase, Finset.mem_univ, and_true, sub_ne_zero]
  exact forall_congr' fun _ => not_imp_not

end ZilberPink.Coordinates
