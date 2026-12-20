import ZilberPink.GaloisFunctionTransfer
import ZilberPink.MotionRestrictionLoops

/-! Deleting extra algebraic points preserves and reflects finite arithmetic orbits. -/

namespace ZilberPink.RiemannCover

open PathCover Set Function Filter
open scoped Topology
noncomputable section

open ScottMotion.Restriction

variable {P Q : Finset ℂ} (h : P ⊆ Q)

def inclusion : PlaneFunction Q P where
  a := Polynomial.X
  b := 1
  nonzero := by simp
  avoids := by simpa using fun z (hz : z ∉ Q) (hu : z ∈ P) => hz (h hu)

theorem inclusion_eq : (inclusion h).map = inc h := by
  ext z
  change Polynomial.X.eval z.val / (1 : Polynomial ℂ).eval z.val = z.val
  simp

theorem inclusion_algebraic : (inclusion h).Algebraic := by
  constructor
  · intro i
    change IsAlgebraic ℚ (Polynomial.X.coeff i : ℂ)
    rw [Polynomial.coeff_X]
    split_ifs
    · exact isAlgebraic_one
    exact isAlgebraic_zero
  intro i
  change IsAlgebraic ℚ ((1 : Polynomial ℂ).coeff i)
  rw [Polynomial.coeff_one]
  split_ifs
  · exact isAlgebraic_one
  exact isAlgebraic_zero

variable (x : punctured Q)

def incLoops := FundamentalGroup.map (inc h) x

theorem inc_surjective : Surjective (incLoops h x) := by
  intro u
  obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective u.toPath
  obtain ⟨δ,hδ⟩ := loops h x γ
  exact ⟨.fromPath (.mk δ),(Path.Homotopic.Quotient.eq.mpr hδ).trans hγ⟩

theorem inc_eq : (inclusion h).loopsTo (DFunLike.congr_fun (inclusion_eq h) x) = incLoops h x := by
  unfold PlaneFunction.loopsTo
  simp only [inclusion_eq]
  apply MonoidHom.ext
  intro g
  obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
  change FundamentalGroup.fromPath (.mk γ) = g at hγ
  rw [←hγ,FundamentalGroup.mapOfEq_apply]
  rfl

theorem stable_inc {K : Type} (hq : ∀ z ∈ Q, IsAlgebraic ℚ z) (hx : IsAlgebraic ℚ x.val)
    (χ : Completed (inc h x) → K) : Stable (χ ∘ Trace.completedMap (incLoops h x)) ↔ Stable χ := by
  rw [←inc_eq]
  have hs := Trace.completedMap_surjective _ (inc_surjective h x)
  rw [←inc_eq] at hs
  exact ⟨fun k => PlaneFunction.descend_stable _ (inclusion_algebraic h) k hq hx hs,
    fun k => PlaneFunction.pull_stable _ (inclusion_algebraic h) k (fun z hz => hq z (h hz)) hx⟩

end
end ZilberPink.RiemannCover
