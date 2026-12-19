import ZilberPink.RealSamplingTangent
import ZilberPink.GenericGridReturn

/-!
# Coordinate extrema on a low real locus force constancy on its complex prime
-/

namespace ZilberPink.Precision.Locus.MaximalSystem

open Filter Coordinates MvPolynomial PrimeChart Separation
open scoped Topology
noncomputable section

variable {n : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {x : ℕ → Vec n} (N : MaximalSystem L u x)

theorem constant_of_tangent_zero (hu : Tendsto u (L : Filter ℕ) atTop) (i : Fin n)
    (ht : ∀ᶠ a in (L : Filter ℕ), ∀ v ∈ zariskiTangent (N.prime a) (x a), v i = 0) :
    ∀ᶠ a in (L : Filter ℕ), ∀ w ∈ PrimeChart.locus (N.prime a), w i = x a i := by
  let j : Fin 1 ↪ Fin n := ⟨fun _ => i,fun _ _ _ => Subsingleton.elim _ _⟩
  let z := fun a => x a ∘ j
  obtain ⟨M⟩ := exists_maximalSystem hu z
  filter_upwards [ht,N.exact_tangent_projection j M hu,M.system.zero,
    M.exact_projection_mem N j hu (.of_forall fun _ => rfl)] with a ht he hz hm w hw
  let B := M.chart a
  have hh (v : Vec (dimension M.s)) : v = 0 := by
    apply B.immersed
    rw [map_zero]
    have hd : (fderiv ℂ B.c 0) v ∈ zariskiTangent (M.prime a) (z a) := by
      rw [show M.prime a = B.prime from rfl,B.zariskiTangent_eq hz]
      exact ⟨v,rfl⟩
    rw [← he] at hd
    obtain ⟨u,hu,he⟩ := hd
    rw [← he]
    exact funext fun _ => ht _ hu
  let p : JetRing 1 := X 0 - C (x a i)
  have hp : p ∈ (M.prime a).asIdeal := by
    change ∀ᶠ v in 𝓝 0, eval (B.c v) p = 0
    refine .of_forall fun v => ?_
    rw [hh v,B.center]
    simp [p,z,j]
  have hv := hw _ (hm p hp)
  rw [eval_rename] at hv
  simpa [p,j,sub_eq_zero] using hv

theorem constant_of_real_max (hu : Tendsto u (L : Filter ℕ) atTop)
    (hx : ∀ᶠ a in (L : Filter ℕ), star (x a) = x a) (i : Fin n)
    (hm : ∀ᶠ a in (L : Filter ℕ), ∀ᶠ w in 𝓝 (x a),
      w ∈ PrimeChart.locus (N.prime a) → star w = w → (w i).re ≤ (x a i).re) :
    ∀ᶠ a in (L : Filter ℕ), ∀ w ∈ PrimeChart.locus (N.prime a), w i = x a i :=
  N.constant_of_tangent_zero hu i (N.tangent_zero_of_real_max hu hx i hm)

theorem SeparatedAt.of_singleton (hu : Tendsto u (L : Filter ℕ) atTop)
    (he : ∀ᶠ a in (L : Filter ℕ), ∀ w ∈ PrimeChart.locus (N.prime a), w = x a) :
    N.SeparatedAt 0 x := by
  obtain ⟨y,hy⟩ := N.exists_separatedAt_zero hu
  have hh : y =ᶠ[(L : Filter ℕ)] x := (he.and hy.mem).mono fun _ h => h.1 _ h.2
  exact ⟨.of_forall fun a => (N.chart a).center_mem,
    fun i => (hy.moderate i).congr (hh.mono fun _ h => congrFun h i),
    fun q hq hn => hy.detects q hq (hn.congr (hh.mono fun a h => congrArg (fun w => eval w (q a)) h.symm))⟩

end
end ZilberPink.Precision.Locus.MaximalSystem
