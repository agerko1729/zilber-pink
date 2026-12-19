import ZilberPink.ABIMeasure

/-!
# Rational equations of the group on a normalized chart

Each Taylor test is a rational function of the center.
Vanishing of all finite orders is equivalent to vanishing
in the holomorphic germ.
-/

namespace ZilberPink.Coordinates.Jets.Probe

open Filter Precision Locus MvPolynomial Separation Variation.ArithmeticPatch
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {n r : ℕ}
local notation "ν" => n+r*r
variable {s : Finset (Fin (n+r*r))} {p : ℕ → PolyField (n+r*r)} {R : Rows n r}
local notation "β" => Probe s p R

open JetFamily

variable {j : ℕ}
local notation "Pol" => MvPolynomial (Fin r × Fin r) ℚ

def equation (q : Pol) (A : Mat r) : ℂ := eval₂ (algebraMap ℚ ℂ) (fun ij => A ij.1 ij.2) q

def equationJet (b : β) (q : Pol) (k : ℕ) (v : Fin ν → Fin j) : ℂ :=
  iteratedDeriv k (fun t => equation q (b.frame v t)) 0

theorem ratio_equationJet {l : Filter ℕ} {u : ℕ → ℕ} (hu : Tendsto u l atTop)
    (hp : ∀ i, LowHeight l u (fun a => p a i)) (q : Pol) (k : ℕ) (v : Fin ν → Fin j) :
    Ratio l u Probe.index Probe.center (fun b : β => b.equationJet q k v) := by
  let x := fun b : β => b.base v
  let T := fun (b : β) t => framePack r (b.frame v t)
  have hm : Expr l u Probe.index x T (fun b t => equation q (b.frame v t)) := by
    unfold equation
    induction q using MvPolynomial.induction_on with
    | C c =>
      simp only [eval₂_C]
      exact Expr.const hu (isAlgebraic_algebraMap _)
    | add q e hq he =>
      simp only [eval₂_add]
      exact hq.add he
    | mul_X q ij hq =>
      simp only [eval₂_mul,eval₂_X]
      apply hq.mul
      simpa only [T,framePack_index] using
        (Expr.entry (l := l) (u := u) (a := Probe.index) (x := x) (T := T) (finProdFinEquiv (ij.1,ij.2)))
  have h := hm.iterated (system hu hp v) k
  exact h.start hu (fun b => b.base_zero _) (start hu v)

theorem equationJet_zero {b : β} {q : Pol} (h : ∀ᶠ t in 𝓝 0, equation q (twist b.φ t) = 0)
    (k : ℕ) (v : Fin ν → Fin j) : b.equationJet q k v = 0 := by
  let L := line (axes s (grid v))
  have ht : Tendsto L (𝓝 0) (𝓝 0) := by simpa only [map_zero] using L.continuous.tendsto 0
  have he : (fun t => equation q (b.frame v t)) =ᶠ[𝓝 0] fun _ => 0 := ht.eventually h
  unfold equationJet
  rw [he.iteratedDeriv_eq]
  simp

theorem eventually_equation {b : β} {q : Pol}
    (h : ∀ j k : ℕ, k < j → ∀ v : Fin ν → Fin j, b.equationJet q k v = 0) :
    ∀ᶠ t in 𝓝 0, equation q (twist b.φ t) = 0 := by
  let f := equation q ∘ twist b.φ
  have ha : AnalyticAt ℂ f 0 := by
    have he (ij : Fin r × Fin r) : AnalyticAt ℂ (fun t => twist b.φ t ij.1 ij.2) 0 :=
      ((Matrix.entryLinearMap ℂ ℂ ij.1 ij.2).toContinuousLinearMap.analyticAt _).comp b.valid.analytic
    unfold f equation Function.comp
    simp only [eval₂_eq_eval_map]
    exact AnalyticAt.aeval_mvPolynomial he (q.map (algebraMap ℚ ℂ))
  have hv (j : ℕ) : f ∈ vanishingGerms (dimension s) j :=
    (vanishing_iff_grid ha (axes s) (axes_surjective s)).mpr (h j)
  obtain ⟨P,hP⟩ := ha
  have hz (k) (u) : P k (fun _ => u) = 0 := (vanishing_iff_taylor hP).mp (hv (k+1)) k (Nat.lt_succ_self _) u
  filter_upwards [hP.eventually_hasSum_sub] with t ht
  simp only [hz] at ht
  exact ht.unique hasSum_zero

end
end ZilberPink.Coordinates.Jets.Probe
