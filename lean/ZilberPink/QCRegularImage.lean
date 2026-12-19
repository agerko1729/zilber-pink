import ZilberPink.QCParameter
import ZilberPink.RegularDerivative

/-!
# Separated values of regular functions on a holomorphic chart

Adjoining the graph of a regular map preserves regularity of
the coordinate velocities and algebraicity at the center.
-/

namespace ZilberPink.Separation.Curve

open Filter Function Coordinates MvPolynomial
open scoped Topology

variable {d n m : ℕ} {g : Point d → Point n} {F : Point d → Point m} {S : Set (Point m)}

private theorem regular_value {f : Point d → ℂ} (hf : RegularOverAlgebraics g f)
    (hx : ∀ i, IsAlgebraic ℚ (g 0 i)) : IsAlgebraic ℚ (f 0) := by
  obtain ⟨p,q,h⟩ := hf
  rw [h.self_of_nhds.2]
  exact mem_algebraicClosure_iff.mp ((algebraicClosure ℚ ℂ).div_mem
    (mem_algebraicClosure_iff.mpr (Specialization.algebraic_value hx p))
    (mem_algebraicClosure_iff.mpr (Specialization.algebraic_value hx q)))

theorem RegularJacobian.of_extension (h : RegularJacobian g) (ha : AnalyticAt ℂ g 0)
    (hf : ∀ i, RegularOverAlgebraics g (fun t => F t i)) (r : Fin n → Fin m)
    (hr : ∀ t, F t ∘ r = g t) : RegularJacobian F := by
  have hF : AnalyticAt ℂ F 0 := analyticAt_pi_iff.mpr fun i => (hf i).analyticAt ha
  intro i j
  have hd : RegularOverAlgebraics g (fun t => fderiv ℂ F t (Pi.single j 1) i) := by
    apply ((hf i).directional ha (v := fun _ => Pi.single j 1) (fun k => h k j)).congr
    filter_upwards [hF.eventually_analyticAt] with t ht
    rw [fderiv_apply ht.differentiableAt]
    rfl
  obtain ⟨p,q,hpq⟩ := hd
  refine ⟨rename r p,rename r q,?_⟩
  simpa only [eval₂_rename,hr] using hpq

theorem RegularJacobian.exists_regular_separatedOn (h : RegularJacobian g) (ha : AnalyticAt ℂ g 0)
    (hx : ∀ i, IsAlgebraic ℚ (g 0 i)) (hf : ∀ i, RegularOverAlgebraics g (fun t => F t i))
    (hd : DenseChart S F) (hs : ∀ᶠ t in 𝓝 0, F t ∈ S) {U : Set (Point d)} (hU : U ∈ 𝓝 0) :
    ∃ t ∈ U, SeparatedOn S (F t) := by
  let H := fun t => Fin.append (g t) (F t)
  have hg (t) : H t ∘ Fin.castAdd m = g t := by ext i; simp only [H,comp_apply,Fin.append_left]
  have hj (t) : H t ∘ Fin.natAdd n = F t := by ext i; simp only [H,comp_apply,Fin.append_right]
  have hh : ∀ i, RegularOverAlgebraics g (fun t => H t i) := by
    refine Fin.addCases (fun i => ?_) (fun i => ?_)
    · simpa only [H,Fin.append_left,eval₂_X] using RegularOverAlgebraics.polynomial (z := g) (X i)
    · simpa only [H,Fin.append_right] using hf i
  have hH : AnalyticAt ℂ H 0 := analyticAt_pi_iff.mpr fun i => (hh i).analyticAt ha
  have he := h.of_extension ha hh (Fin.castAdd m) hg
  have hhx : ∀ i, IsAlgebraic ℚ (H 0 i) := fun i => regular_value (hh i) hx
  have hden : DenseChart S (fun t => H t ∘ Fin.natAdd n) := by simpa only [hj] using hd
  have hS : ∀ᶠ t in 𝓝 0, H t ∘ Fin.natAdd n ∈ S := by simpa only [hj] using hs
  simpa only [hj] using he.exists_separatedOn hH hhx (Fin.natAdd n) hden hS hU

end ZilberPink.Separation.Curve
