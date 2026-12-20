import ZilberPink.PermutedIdealLocal
import ZilberPink.PermutedIdealVisible
import ZilberPink.PermutedIdealHorizontal

/-!
# A rational ternary ideal of the moving Lie algebra has a varying highest line

In every marking the line is holomorphic, has index one and moves
projectively off isolated points. The ideal need not be invariant
under individual loops.
-/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted

open Matrix Coordinates Set Function Filter
open scoped Topology
noncomputable section

open AffineLine
variable {P : Finset ℂ} {r : ℕ} {V : Variation (model P) r}
    {z : Space P} (D : V.MonodromySplit (smooth P) z) (J : LieIdeal ℂ (D.movingLie ℂ))

open PlaneVariation PuncturedLine
variable (L : Block D.s) (hJ : IsAtom J) (he : L.image = D.idealCoordinates J)
    {i : Space P} {a : Fin 3 → ℤ} {H : ℂ → Mat 3}

include hJ he in
theorem block_fixed_step
    (hf : ∀ᶠ t in 𝓝 (coord i), line P t ∈ D.moving.variation.patch i ∧
      L.atFrame D.moving.variation i a (H t) t)
    {v : Vec 3} (hv : ∀ᶠ t in 𝓝 (coord i), v ∈ step a (H t) 0) : v = 0 := by
  apply L.section_injective
  rw [mulVec_zero]
  apply eq_zero_of_fixed_step D J L hJ he (i:=i) ⟨v,rfl⟩
  refine (near_coord (hf.and hv)).mono fun x hx => ?_
  have hb := (D.moving.variation.polarized _ _ hx.1.1).basis
  have h := hx.1.2.2.2.maps_step hx.1.2.1.basis hb 0 hx.2
  rwa [line_coord] at h

include hJ he in
theorem block_has_positive
    (hf : ∀ᶠ t in 𝓝 (coord i), line P t ∈ D.moving.variation.patch i ∧
      L.atFrame D.moving.variation i a (H t) t) : ∃ j, 0 < a j := by
  by_contra! hn
  have hm (j : Fin 3) : 0 ≤ a j := by
    obtain ⟨k,hk⟩ := hf.self_of_nhds.2.1.exists_complement j
    have := hn k
    omega
  have ht : ∀ᶠ t in 𝓝 (coord i), (1 : Vec 3) ∈ step a (H t) 0 := by
    filter_upwards [hf] with t h
    apply (mem_step_iff _ _ (isUnit_iff_ne_zero.mpr h.2.1.basis) _ _).mpr
    exact fun k hk => (hk (hm k)).elim
  exact one_ne_zero (block_fixed_step D J L hJ he hf ht)

include hJ he in
theorem live_near (hk : ∀ u ∈ D.idealCoordinates J.killingCompl, L.proj.q.mulVec u = 0)
    (i : Space P) (hQ : ∀ u v, pairing L.Q u v =
      pairing (D.moving.variation.Q i) (L.proj.sectionMap.mulVec u) (L.proj.sectionMap.mulVec v)) :
    ∀ᶠ t in 𝓝[≠] (coord i), ∃ v, L.Live D.moving.variation i v t := by
  obtain ⟨a,H,hf⟩ := exists_local_frame D J L hJ he hk i hQ
  obtain ⟨j,hj⟩ := block_has_positive D J L hJ he hf
  have hu (k : Fin 3) : a k ≤ a j := by
    by_cases h : k = j
    · rw [h]
    exact (others_nonpositive hf.self_of_nhds.2.1 hj h).trans hj.le
  have hb : ∀ᶠ t in 𝓝 (coord i), HorizontalAt 0 a L.Q H t := by
    filter_upwards [hf.eventually_nhds,(PathCover.isOpen_punctured P).eventually_mem (coord_notMem i)]
      with t ht ht'
    exact horizontal_at ht' ht
  obtain ⟨v,ha,hn,hs⟩ := exists_analytic_column hb j
  have hp : ∀ᶠ t in 𝓝 (coord i), v t ∈ piece a (H t) (a j) := hs.mono fun _ h => highest_piece hu h
  have hm : ∀ᶠ t in 𝓝[≠] (coord i), ∀ c : ℂ, deriv v t ≠ c • v t := by
    refine moving_ray ha hn fun hc => hn (block_fixed_step D J L hJ he hf ?_)
    filter_upwards [hp,hc] with t ht ht'
    obtain ⟨c,he⟩ := ht'
    rw [he]
    exact piece_le_step hj.le (FiniteMonodromy.columns_smul ht c)
  have hc : ∀ᶠ t in 𝓝 (coord i), L.atFrame D.moving.variation i a (H t) t ∧
      v t ≠ 0 ∧ v t ∈ piece a (H t) (a j) := by
    filter_upwards [hf,ha.continuousAt.eventually_ne hn,hp] with t h₁ h₂ h₃
    exact ⟨h₁.2,h₂,h₃⟩
  filter_upwards [hm,hb.filter_mono nhdsWithin_le_nhds,ha.eventually_analyticAt.filter_mono nhdsWithin_le_nhds,
    hs.eventually_nhds.filter_mono nhdsWithin_le_nhds,hc.eventually_nhds.filter_mono nhdsWithin_le_nhds]
    with t ht hpol hv hstep hpiece
  obtain ⟨hj',hshape⟩ := shape_of_moving_column hj hpol hv hpiece.self_of_nhds.2.1 hstep ht
  rw [hj'] at hpiece
  have hh := hpiece.self_of_nhds
  refine ⟨v,a,H,⟨hpol.1,hshape,hv,hh.2.1,hh.2.2,ht,?_⟩,hpiece⟩
  exact hpiece.mono fun _ h => h.1.1.orthogonal _ _ _ _ h.2.2 h.2.2 (by omega)

end
end ZilberPink.Fuchsian.SpinSquare.Permuted
