import ZilberPink.GenericGridPrime
import ZilberPink.BoxHilbertBand

/-!
# Separated representatives of the same moving prime at subpower cost
-/

namespace ZilberPink.Precision.Locus.MaximalSystem

open Filter Coordinates MvPolynomial PrimeChart GenericGrid
open scoped Topology
noncomputable section

variable {n : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {x y : ℕ → Vec n}
variable (N : MaximalSystem L u x) (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    {j : Fin (dimension N.s) ↪ Fin n} {v : ℕ → Vec (dimension N.s)} {R : ℕ → ℝ} {W : ℕ → Set (Vec n)}

private theorem choose_lift {p : ℕ → Vec n → Prop} (h : ∀ᶠ a in (L : Filter ℕ), ∃ y, p a y) :
    ∃ y : ℕ → Vec n, ∀ᶠ a in (L : Filter ℕ), p a (y a) := by
  classical
  let y := fun a => if h : ∃ z, p a z then h.choose else 0
  exact ⟨y,h.mono fun a ha => by rw [show y a = ha.choose from dif_pos ha]; exact ha.choose_spec⟩

include hu in
theorem exists_separatedAt_in (hv : ∀ i, Moderate L u g (fun a => v a i))
    (hR : ∀ᶠ a in (L : Filter ℕ), 0 < R a) (hr : Moderate L u g (fun a => ((R a)⁻¹ : ℂ)))
    (hw : ∀ᶠ a in (L : Filter ℕ), Metric.ball (v a) (R a) ⊆
      (fun y : Vec n => y ∘ j) '' (W a ∩ PrimeChart.locus (N.prime a))) :
    ∃ y, N.SeparatedAt g y ∧ ∀ᶠ a in (L : Filter ℕ), y a ∈ W a ∧ dist (y a ∘ j) (v a) < R a := by
  obtain ⟨z,hz,he⟩ := exists_uniform hu hR hr hv
  obtain ⟨y,hy⟩ := choose_lift ((hz.and hw).mono fun a h => h.2 (show z a ∈ Metric.ball (v a) (R a) from h.1))
  refine ⟨y,N.separatedAt_of_uniform hu he (hy.mono fun _ h => ⟨h.1.2,h.2⟩),?_⟩
  filter_upwards [hy,hz] with a hy hz
  exact ⟨hy.1.1,by rw [show y a ∘ j = z a from hy.2]; exact hz⟩

include hu in
theorem exists_separatedAt_over (hj : ∀ᶠ a in (L : Filter ℕ),
    (PrimeSpectrum.comap (rename j).toRingHom (N.prime a)).asIdeal = ⊥)
    (hv : ∀ i, Moderate L u g (fun a => v a i)) (hR : ∀ᶠ a in (L : Filter ℕ), 0 < R a)
    (hr : Moderate L u g (fun a => ((R a)⁻¹ : ℂ))) :
    ∃ y, N.SeparatedAt g y ∧ ∀ᶠ a in (L : Filter ℕ), dist (y a ∘ j) (v a) < R a := by
  obtain ⟨z,hz,he⟩ := exists_uniform hu hR hr hv
  obtain ⟨y,hy⟩ := choose_lift (N.uniform_fiber_nonempty hu j he hj)
  refine ⟨y,N.separatedAt_of_uniform hu he hy,?_⟩
  filter_upwards [hy,hz] with a hy hz
  rw [hy.2]
  exact hz

theorem exists_separatedAt_zero (h : Tendsto u (L : Filter ℕ) atTop) : ∃ y, N.SeparatedAt 0 y := by
  obtain ⟨j,hj,-⟩ := N.exists_low_projection h
  obtain ⟨y,hy,-⟩ := N.exists_separatedAt_over (g:=0) ⟨le_rfl,h⟩ hj (v:=fun _ => 0) (R:=fun _ => 1)
    (fun _ => moderate_zero L u 0) (.of_forall fun _ => zero_lt_one) (by simpa using moderate_one L u 0)
  exact ⟨y,hy⟩

theorem exists_recentered_coarseBox (h : Tendsto u (L : Filter ℕ) atTop) :
    ∃ (y : ℕ → Vec n) (M : MaximalSystem L u y), N.SeparatedAt 0 y ∧ N.prime =ᶠ[(L : Filter ℕ)] M.prime ∧
      ∀ r : ℕ → ℕ, Subpower L r u → ∃ (j : Fin (dimension M.s) ↪ Fin n) (D : ℕ → ℕ),
        Subpower L D u ∧ ∀ᶠ a in (L : Filter ℕ), Nonempty (M.CoarseBox j a (r a) (D a)) := by
  obtain ⟨y,hy⟩ := N.exists_separatedAt_zero h
  obtain ⟨M⟩ := exists_maximalSystem h y
  refine ⟨y,M,hy,hy.prime h M,fun r hr => ?_⟩
  obtain ⟨j,_,D,hd,he⟩ := M.exists_coarseBox h hy.moderate hy.gap hr
  exact ⟨j,D,hd,he⟩

end
end ZilberPink.Precision.Locus.MaximalSystem
