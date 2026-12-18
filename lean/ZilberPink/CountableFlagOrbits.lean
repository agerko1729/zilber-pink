import ZilberPink.DetectorAnalytic
import ZilberPink.FlagRankSemicontinuity
import ZilberPink.Generic

/-!
# Differential rank in a countable union of flag orbits

On a small ball, the rank at each point is at least the central
rank. Baire's theorem gives a parameter where vanishing of any
one of the countably many detector coordinates forces vanishing
on the whole ball. An orbit containing that parameter supplies
the balanced splitting for the local lifting theorem. No choice
of a continuously varying orbit or transporting matrix is required.
-/

namespace ZilberPink.Coordinates

open Filter Tensor
open scoped Topology

variable {I : Type} [Countable I] {r d : ℕ} {a : Fin r → ℤ} {w : ℤ}
    {F : Vec d → Mat r} {G : I → Set (Mat r)} {B : I → Mat r}
    {Q : I → Matrix (Fin r) (Fin r) ℚ}

/-- The central derivative rank is bounded by the dimension of some
orbit in the family. Membership in the actual orbits is required. -/
theorem exists_orbit_rank_bound (hG : ∀ i, RationalGroup (G i))
    (hB : ∀ i, Polarized w a (Q i) (B i)) (hT : ∀ i, hodgeTorus w a (B i) ⊆ G i)
    (hF : ∀ i j, AnalyticAt ℂ (fun t => F t i j) 0) (hF₀ : (F 0).det ≠ 0)
    (ho : ∀ᶠ t in 𝓝 0, ∃ i, ∃ T ∈ G i, ∀ p, step a (F t) p = step a (T * B i) p) :
    ∃ i, Filtered.rank (parabolicSpace a (F 0)) (frameDerivative F).range ≤
      Filtered.rank (parabolicSpace a (B i)) (lieSpace (hG i)) := by
  classical
  have han : ∀ᶠ x in 𝓝 0, ∀ i j, AnalyticAt ℂ (fun t => F t i j) x :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => (hF i j).eventually_analyticAt
  have hdet := (analytic_det_frame hF).continuousAt.eventually_ne hF₀
  have hrank := eventually_flagRank_le a hF hF₀
  obtain ⟨ε, hε, hall⟩ := Metric.mem_nhds_iff.mp (han.and (hdet.and (hrank.and ho)))
  let U := Metric.ball (0 : Vec d) ε
  let D (i : I) : LineDetector (G i) := Classical.choice (exists_lineDetector (hG i))
  let J := Σ i, Word r (D i).m (D i).k
  let test (j : J) (_ : Unit) (t : Vec d) :=
    (rho (D j.1).m (D j.1).k (F t)⁻¹).mulVec (D j.1).v j.2
  have ht (j : J) (u : Unit) : AnalyticOnNhd ℝ (test j u) U := by
    intro t h
    exact (rho_inv_mulVec_analyticAt _ _ (hall h).1 (hall h).2.1 _ _).restrictScalars
  have : Nonempty U := ⟨⟨0, Metric.mem_ball_self hε⟩⟩
  obtain ⟨x, hx⟩ := (dense_common_vanishing Metric.isOpen_ball
    (Metric.isConnected_ball hε).isPreconnected test ht).nonempty
  obtain ⟨ha, hd, hr, i, T, h, he⟩ := hall x.property
  have htb : (T * B i).det ≠ 0 := by
    rw [Matrix.det_mul]
    exact mul_ne_zero ((hG i).det_ne h) (hB i).basis
  have hb := (D i).balanced_mul (hG i) h ((D i).balanced_of_torus (hB i) (hT i))
  have hv : ∀ s, weight w a s < 0 → (rho (D i).m (D i).k (F x)⁻¹).mulVec (D i).v s = 0 :=
    vanishing_below_of_step_le htb hd (fun p => (he p).ge) (fun s hs => hb s hs.ne)
  let E := fun t => F (x.val + t)
  have e₀ : E 0 = F x := by simp [E]
  have hE : ∀ j k, AnalyticAt ℂ (fun t => E t j k) 0 :=
    fun j k => (ha j k).comp_of_eq (analyticAt_const.add analyticAt_id) (add_zero _)
  have hnear : ∀ᶠ t in 𝓝 (0 : Vec d), x.val + t ∈ U := by
    have hc : Continuous (fun t : Vec d => x.val + t) := continuous_const.add continuous_id
    exact (hc.tendsto 0).eventually (Metric.isOpen_ball.mem_nhds (by rw [add_zero]; exact x.property))
  have hw : ∀ᶠ t in 𝓝 0, ∀ s, weight w a s < 0 →
      (rho (D i).m (D i).k (E t)⁻¹).mulVec (D i).v s = 0 := by
    filter_upwards [hnear] with t htu s hs
    exact hx ⟨i, s⟩ (fun _ => hv s hs) _ htu ()
  have he' : ∀ p, step a (E 0) p = step a (T * B i) p := by rw [e₀]; exact he
  have hd' : (E 0).det ≠ 0 := by rw [e₀]; exact hd
  have hh := (D i).rank_frameDerivative_le (hG i) htb hE hd' he' hb hw
  rw [(hG i).rank_mul a (hB i).basis h, ← parabolicSpace_eq_of_step_eq he',
    rank_frameDerivative_eq_flagRank a hd'] at hh
  refine ⟨i, ?_⟩
  rw [rank_frameDerivative_eq_flagRank a hF₀]
  exact (Int.ofNat_le.mpr hr).trans hh

namespace Variation

variable {X : Type} [TopologicalSpace X] [IrreducibleSpace X]
    {n s : ℕ} {M : ProjectiveModel X n} (V : Variation M r) {Z : Subvariety X}
    {i x : X} {S : Vec s → Mat r} {p : Vec d → Vec s} {Ψ : Vec d → Mat r}

/-- Pointwise membership in countably many marked orbits from Z
bounds the moving-frame component of a comparison germ. -/
theorem flag_bound_of_countable_orbits (j y : I → X)
    (hy : ∀ l, y l ∈ V.patch (j l)) (hz : ∀ l, y l ∈ (Z : Set X))
    (hS : ∀ l k, AnalyticAt ℂ (fun t => S t l k) 0) (hS₀ : (S 0).det ≠ 0)
    (he : ∀ q, step V.label (S 0) q = step V.label (V.H i x) q)
    (hp : AnalyticAt ℂ p 0) (hp₀ : p 0 = 0)
    (hΨ : ∀ l k, AnalyticAt ℂ (fun t => Ψ t l k) 0) (hΨ₀ : Ψ 0 = 1)
    (ho : ∀ᶠ t in 𝓝 0, ∃ l, ∃ T ∈ V.markedGroup (j l) (y l), ∀ q,
      step V.label ((Ψ t)⁻¹ * S (p t)) q = step V.label (T * V.H (j l) (y l)) q) :
    Filtered.rank (parabolicSpace V.label (V.H i x))
      (frameDerivative (fun t => (Ψ t)⁻¹ * S (p t))).range ≤ V.data.a Z := by
  let F := fun t => (Ψ t)⁻¹ * S (p t)
  have hF : ∀ l k, AnalyticAt ℂ (fun t => F t l k) 0 :=
    analytic_mul_frame (analytic_inverse_frame hΨ (by simp [hΨ₀]))
      (fun l k => (hS l k).comp_of_eq hp hp₀)
  have h₀ : F 0 = S 0 := by simp [F, hp₀, hΨ₀]
  obtain ⟨l, h⟩ := exists_orbit_rank_bound (fun l => V.markedGroup_rational (hy l))
    (fun l => V.polarized (j l) (y l) (hy l)) (fun _ => torus_le_pointGroup _ _ _)
    hF (h₀.symm ▸ hS₀) ho
  rw [h₀, parabolicSpace_eq_of_step_eq he] at h
  have hy' := (V.domain_isGreatest Z).2 ⟨y l, hz l, rfl⟩
  rw [V.chart_orbitRank (hy l)] at hy'
  exact h.trans hy'

end Variation
end ZilberPink.Coordinates
