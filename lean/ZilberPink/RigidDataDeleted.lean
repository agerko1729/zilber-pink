import ZilberPink.RigidDataConnection
import ZilberPink.BelyiInclusion

/-!
# Logarithmic normalization and polarization after deleting an ordinary point
-/

namespace ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered

open Function Set Filter Coordinates PlaneVariation LogDegree Matrix
open PathCover PlaneFlag FrameTuple FreeCoordinates BoundaryFamily RealizedFamily GaugeFamily ArithmeticKernel
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r h l : ℕ} {d : Fin r → ℤ} {W : Slots d l → Ring h}
    {v : Vec h → Fin l → ℂ} {y : Vec (h+r*r)} {P : Finset ℂ} {x : ℂ}

namespace RigidData
variable {A B T : ℂ → Mat r} {D : Finset ℂ} {M : Mat r}
variable {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

theorem restrict_polarized (h : PolarizedRealization P A T x M w a Q) (hp : P ⊆ D) (hx : x ∉ D)
    (he : ∀ z ∉ D, A z = B z) : PolarizedRealization D B T x M w a Q := by
  obtain ⟨_,V,R,hw,ha,hQ,hM,hR⟩ := h
  let f := AffineLine.inclusion hp
  have hf := AffineLine.inclusion_regular hp
  let C : Realization (V.pullback hf) B :=
    { C t := R.C (f t)
      det t := R.det (f t)
      equation t := by
        rw [← he _ (AffineLine.coord_notMem t)]
        exact R.equation (f t)
      overlap t := hf.preimage_near (R.overlap (f t)) }
  exact ⟨hx,V.pullback hf,C,hw,ha,hQ,hM,fun t p => hR (f t) p⟩

theorem normal_of_analytic {z : ℂ} (h : AnalyticAt ℂ A z) : NormalAt A z := by
  refine ⟨fun t => (t-z) • A t,(analyticAt_id.sub analyticAt_const).fun_smul h,?_,Eventually.of_forall (fun _ => rfl)⟩
  simp only [sub_self,zero_smul]
  intro v c hv he
  rw [zero_mulVec] at he
  refine ⟨0,le_rfl,zero_lt_one,?_⟩
  rw [Rat.cast_zero]
  exact (smul_eq_zero.mp he.symm).resolve_right hv

theorem insert_normal {z : ℂ} (h : NormalSplit P A d) (hz : z ∉ P) (ha : AnalyticAt ℂ A z)
    (he : ∀ t ∉ insert z P, A t = B t) : NormalSplit (insert z P) B d := by
  apply normal_congr _ he
  refine ⟨?_,?_,h.endValue⟩
  · intro i j
    obtain ⟨p,hp,hd⟩ := h.fitted i j
    refine ⟨(Polynomial.X-Polynomial.C z)*p,?_,?_⟩
    · intro t ht
      rw [Polynomial.eval_mul,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C,
        hp t (fun h => ht (Finset.mem_insert_of_mem h)),show poles (insert z P) t = (t-z)*poles P t from
        Finset.prod_insert hz,mul_assoc]
    intro hn
    have hp := hd (right_ne_zero_of_mul hn)
    have hh := Polynomial.natDegree_mul_le (p:=Polynomial.X-Polynomial.C z) (q:=p)
    rw [Polynomial.natDegree_X_sub_C] at hh
    rw [Finset.card_insert_of_notMem hz]
    omega
  intro t ht
  rcases Finset.mem_insert.mp ht with rfl|ht
  · exact normal_of_analytic ha
  exact h.finite t ht

end RigidData

end
end ZilberPink.Fuchsian.Infinitesimal.Equations.Filtered
