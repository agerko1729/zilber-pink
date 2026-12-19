import ZilberPink.ABIMinors
import ZilberPink.AAETangent
import ZilberPink.ABFGerm
import ZilberPink.ABEJets

/-!
# Reusing the same equations at both centers
-/

namespace ZilberPink.Precision.Locus

open Filter Coordinates MvPolynomial Separation
open scoped Topology Matrix.Norms.Frobenius

variable {n : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {x y : ℕ → Vec n}
    (N : MaximalSystem L u x) (M : MaximalSystem L u y)

theorem MaximalSystem.recenter_prime {g : ℝ} (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    (hm : ∀ i, Moderate L u g (fun a => x a i)) (hg : Gap L u g x)
    (he : ∀ i, Negligible L u g (fun a => x a i - y a i)) (hP : N.prime =ᶠ[(L : Filter ℕ)] M.prime) :
    ∀ᶠ a in (L : Filter ℕ), (∀ i ∈ N.s, eval (y a) (N.p a i) = 0) ∧
      ∃ C : Chart N.s (N.p a) (y a), C.prime = M.prime a := by
  have h := JetFamily.zero_iff N M hu.2 hP ((N.low_jac hu.2).det hu.2)
  filter_upwards [h,hP,N.system.zero,N.transfer hu hm hg he] with a h hP hz ht
  have hd : (atPoint (N.p a) (y a)).det ≠ 0 := by
    simp only [RingHom.map_det] at h
    exact mt h.mpr (N.det a)
  obtain ⟨C⟩ := exists_chart N.s hd
  have hh (i) (hi : i ∈ N.s) : N.p a i ∈ (M.prime a).asIdeal := by
    rw [← hP]
    exact (N.chart a).row_mem hz hi
  have hy (i) (hi : i ∈ N.s) : eval (y a) (N.p a i) = 0 := (M.chart a).center_zero (hh i hi)
  refine ⟨hy,C,le_antisymm (C.prime_le hy (M.chart a).center_mem hh) ?_⟩
  rw [← hP]
  intro q hq
  apply (C.mem_prime q).mpr
  have h₁ : ∀ᶠ w in 𝓝 (x a), (∀ i ∈ N.s, eval w (N.p a i) = 0) → eval w q = 0 :=
    ((N.chart a).locus_iff hz).mono fun _ h hw => h.mpr hw _ hq
  exact (ht q h₁).mono fun _ h hw => h fun i hi => (sub_eq_zero.mp (hw i hi)).trans (hy i hi)

variable {s t : Finset (Fin n)} {p q : PolyField n} {v : Vec n}
    (C : Chart s p v) (D : Chart t q v) (hp : ∀ i ∈ s, eval v (p i) = 0)
    (hq : ∀ i ∈ t, eval v (q i) = 0) (he : C.prime = D.prime)

include hp hq he in
private theorem Chart.vanishing_le {r : ℕ} (φ : Vec n → Mat r) (G : Set (Mat r)) (l j : ℕ) :
    Jets.vanishing (Jets.pullback G l (φ ∘ C.c)) j ≤ Jets.vanishing (Jets.pullback G l (φ ∘ D.c)) j := by
  let K := C.q ∘ D.c
  have ha : AnalyticAt ℂ K 0 := C.back.comp_of_eq D.analytic D.center
  have h₀ : K 0 = 0 := (congrArg C.q D.center).trans C.zero
  have ht : Tendsto K (𝓝 0) (𝓝 0) := h₀ ▸ ha.continuousAt.tendsto
  have hD : Tendsto D.c (𝓝 0) (𝓝 v) := by simpa only [D.center] using D.analytic.continuousAt.tendsto
  have hr : C.c ∘ K =ᶠ[𝓝 0] D.c := by
    filter_upwards [hD.eventually C.recovers,D.eventually_locus hq] with x h hx
    rw [← he] at hx
    exact h (fun i hi => sub_eq_zero.mpr ((hx _ (C.row_mem hp hi)).trans (hp i hi).symm))
  have hk : (fun t => ‖K t‖) =O[𝓝 0] fun t => ‖t‖ := by
    simpa only [h₀,sub_zero] using ha.differentiableAt.isBigO_sub.norm_left.norm_right
  intro w hw
  have hh : Jets.pullback G l (φ ∘ C.c) w ∘ K =ᶠ[𝓝 0] Jets.pullback G l (φ ∘ D.c) w := by
    filter_upwards [hr] with x h
    change C.c (K x) = D.c x at h
    classical
    let A := fun T : Mat r => (if h : T ∈ G then
      (LinearMap.proj (⟨T,h⟩ : G)).comp (Jets.groupPolynomials G l).subtype else 0) w
    change A ((φ (C.c (K x)))⁻¹ * φ (C.c 0)) = A ((φ (D.c x))⁻¹ * φ (D.c 0))
    rw [h,C.center,D.center]
  exact (((Jets.mem_vanishing.mp hw).comp_tendsto ht).trans (hk.pow j)).congr' hh .rfl

include hp hq he in
theorem Chart.vanishing_eq {r : ℕ} (φ : Vec n → Mat r) (G : Set (Mat r)) (l j : ℕ) :
    Jets.vanishing (Jets.pullback G l (φ ∘ C.c)) j = Jets.vanishing (Jets.pullback G l (φ ∘ D.c)) j :=
  le_antisymm (C.vanishing_le D hp hq he φ G l j) (D.vanishing_le C hq hp he.symm φ G l j)

end ZilberPink.Precision.Locus
