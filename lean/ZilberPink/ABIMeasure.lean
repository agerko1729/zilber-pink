import ZilberPink.ABIEvaluation
import ZilberPink.ABIMonomials
import ZilberPink.ABISystem
import ZilberPink.ABIMinors

/-!
# The low rational matrix of truncated jets

Its columns are all monomials up to a fixed degree. This
avoids any size assumption on a basis of the quotient by
polynomials vanishing on the group.
-/

namespace ZilberPink.Coordinates.Jets.Probe

open Filter Precision JetFamily Locus MvPolynomial Separation Variation.ArithmeticPatch Module
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {n r : ℕ}
local notation "ν" => n+r*r
variable {s : Finset (Fin (n+r*r))} {p : ℕ → PolyField (n+r*r)} {R : Rows n r}
local notation "β" => Probe s p R

def matrix (b : β) (d j : ℕ) : Matrix (Tests ν j) (exponentSet (r*r) d) ℂ :=
  fun w i => iteratedDeriv w.1.val (fun z => eval (framePack r (b.frame w.2 z)) (monomial i.val 1)) 0

theorem low_matrix {l : Filter ℕ} {u : ℕ → ℕ} (hu : Tendsto u l atTop)
    (hp : ∀ i, LowHeight l u (fun a => p a i)) (d j : ℕ) (w : Tests ν j) (i : exponentSet (r*r) d) :
    Ratio l u Probe.index Probe.center (fun b : β => b.matrix d j w i) := by
  let x := fun b : β => b.base w.2
  let T := fun (b : β) t => framePack r (b.frame w.2 t)
  have hm : Expr l u Probe.index x T (fun b t => eval (T b t) (monomial i.val 1)) := by
    simp only [eval_monomial,one_mul,Finsupp.prod]
    exact Expr.prod hu _ fun k => (Expr.entry k).pow hu _
  have h := hm.iterated (system hu hp w.2) w.1.val
  exact h.start hu (fun b => b.base_zero _) (start hu w.2)

theorem matrix_entry_of_twist (b : β) {G : Set (Mat r)}
    (hm : ∀ᶠ t in 𝓝 0, twist b.φ t ∈ G) (d j : ℕ) (w : Tests ν j) (i : exponentSet (r*r) d) :
    b.matrix d j w i = testRow (pullback G d b.φ) (axes s) w (monomialOn G d i) := by
  let v := axes s (grid w.2)
  have ht : Tendsto (line v) (𝓝 0) (𝓝 0) := by simpa only [map_zero] using (line v).continuous.tendsto 0
  have he : (fun t => eval (framePack r (b.frame w.2 t)) (monomial i.val 1)) =ᶠ[𝓝 0]
      (fun t : ℂ => pullback G d b.φ (monomialOn G d i) (t • v)) := by
    filter_upwards [ht.eventually hm] with t h
    have h' : (b.φ (t • v))⁻¹ * b.φ 0 ∈ G := h
    rw [pullback_apply G d _ _ _ h']
    rfl
  exact he.iteratedDeriv_eq _

theorem matrix_entry (b : β) {G : Set (Mat r)} (hG : RationalGroup G)
    (hm : ∀ᶠ t in 𝓝 0, b.φ t ∈ G) (d j : ℕ) (w : Tests ν j) (i : exponentSet (r*r) d) :
    b.matrix d j w i = testRow (pullback G d b.φ) (axes s) w (monomialOn G d i) :=
  b.matrix_entry_of_twist (hm.mono fun _ h => hG.mul_mem _ (hG.inv_mem h) _ hm.self_of_nhds) d j w i

theorem matrix_rank_of_twist (b : β) {G : Set (Mat r)}
    (hm : ∀ᶠ t in 𝓝 0, twist b.φ t ∈ G) (d j : ℕ) :
    (b.matrix d j).rank + finrank ℂ (vanishing (pullback G d b.φ) j) = finrank ℂ (groupPolynomials G d) := by
  have ha (v : groupPolynomials G d) : AnalyticAt ℂ (pullback G d b.φ v) 0 := by
    obtain ⟨q,_,hq⟩ := exists_polynomial G v
    have hT : AnalyticAt ℂ (EndHodge.pack ∘ twist b.φ) 0 :=
      ((framePack r).analyticAt _).comp b.valid.analytic
    apply (AnalyticAt.aeval_mvPolynomial (analyticAt_pi_iff.mp hT) q).congr
    filter_upwards [hm] with t ht
    rw [pullback_apply _ _ _ _ _ ht]
    exact hq ⟨twist b.φ t,ht⟩
  exact rank_add_vanishing (pullback G d b.φ) ha (axes s) (axes_surjective s)
    (monomialOn G d) (span_monomialOn G d) (b.matrix_entry_of_twist hm d j)

theorem matrix_rank (b : β) {G : Set (Mat r)} (hG : RationalGroup G)
    (hm : ∀ᶠ t in 𝓝 0, b.φ t ∈ G) (ha : AnalyticAt ℂ b.φ 0) (d j : ℕ) :
    (b.matrix d j).rank + finrank ℂ (vanishing (pullback G d b.φ) j) = finrank ℂ (groupPolynomials G d) :=
  rank_add_vanishing (pullback G d b.φ) (pullback_analytic hG hm ha) (axes s) (axes_surjective s)
    (monomialOn G d) (span_monomialOn G d) (b.matrix_entry hG hm d j)

theorem matrix_rank_eq {I : Ultrafilter ℕ} {u : ℕ → ℕ} {x y : ℕ → Vec ν}
    (N : MaximalSystem I u x) (M : MaximalSystem I u y) (hu : Tendsto u (I : Filter ℕ) atTop)
    (he : N.prime =ᶠ[(I : Filter ℕ)] M.prime) (hp : ∀ i, LowHeight I u (fun a => p a i)) (d j : ℕ) :
    ∀ᶠ k in (I : Filter ℕ), ∀ b c : β, b.index = k → c.index = k → b.center = x k → c.center = y k →
      (b.matrix d j).rank = (c.matrix d j).rank :=
  JetFamily.rank_eq N M hu he (low_matrix hu hp d j)

end
end ZilberPink.Coordinates.Jets.Probe
