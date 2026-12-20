import ZilberPink.PermutedIdealFrame
import ZilberPink.HiggsGermFrame
import ZilberPink.SpinInnerMoving

/-! Transversality descends to a local ternary summand, independently of monodromy. -/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted

open Matrix Coordinates Set Function Filter
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

open AffineLine PuncturedLine PlaneVariation
variable {P : Finset ℂ} {r : ℕ} {W : Variation (model P) r} {L : Block r} {i : Space P}
    {a : Fin 3 → ℤ} {H : ℂ → Mat 3} {x : ℂ}

theorem horizontal_at (hx : x ∉ P)
    (hf : ∀ᶠ t in 𝓝 x, line P t ∈ W.patch i ∧ L.atFrame W i a (H t) t) :
    HorizontalAt 0 a L.Q H x := by
  let f := line P ∘ center x
  have he := (tendsto_center x).eventually hf
  obtain ⟨S,hS⟩ := W.transversality i 1 f ((line_curve P) x hx).plot (he.mono fun _ h => h.1)
  refine ⟨hf.self_of_nhds.2.1,hS.exists_of_summand L.proj.q L.proj.sectionMap L.proj.right_inv ?_ ?_⟩
  · have h := he.self_of_nhds
    exact h.2.2.2.maps_step h.2.1.basis (W.polarized _ _ h.1).basis
  filter_upwards [he] with t ht
  exact ⟨ht.2.1.basis,ht.2.2.1.maps_step (W.polarized _ _ ht.1).basis ht.2.1.basis⟩

theorem exists_analytic_column {Q : Square 3 ℚ}
    (hh : ∀ᶠ t in 𝓝 x, HorizontalAt 0 a Q H t) (j : Fin 3) :
    ∃ v : ℂ → Vec 3, AnalyticAt ℂ v x ∧ v x ≠ 0 ∧ ∀ᶠ t in 𝓝 x, v t ∈ step a (H t) (a j) := by
  obtain ⟨F,ha,_,he⟩ := HiggsGerm.exists_frame hh
  refine ⟨fun t => (F t).col j,analyticAt_pi_iff.mpr fun k =>
    analyticAt_pi_iff.mp (analyticAt_pi_iff.mp ha k) j,?_,?_⟩
  · intro h
    exact he.self_of_nhds.1 (det_eq_zero_of_column_eq_zero j fun k => congrFun h k)
  filter_upwards [he] with t ht
  rw [←ht.2]
  exact column_mem_step _ _ _

theorem others_nonpositive {Q : Square 3 ℚ} {B : Mat 3} (hb : Polarized 0 a Q B)
    {j : Fin 3} (hj : 0 < a j) {k : Fin 3} (hk : k ≠ j) : a k ≤ 0 := by
  obtain ⟨τ,hτ⟩ := JointCusp.StepFrame.complementary a hb
  have hu := hτ k
  have hv := hτ j
  have he := τ.injective.ne hk
  by_contra! hn
  have huj : τ k ≠ j := by intro h; rw [h] at hu; omega
  have huk : τ k ≠ k := by intro h; rw [h] at hu; omega
  have hvj : τ j ≠ j := by intro h; rw [h] at hv; omega
  have hvk : τ j ≠ k := by intro h; rw [h] at hv; omega
  omega

theorem highest_piece {j : Fin 3} (hj : ∀ k, a k ≤ a j)
    {B : Mat 3} {v : Vec 3} (hv : v ∈ step a B (a j)) : v ∈ piece a B (a j) := by
  obtain ⟨u,hu,he⟩ := hv
  exact ⟨u,fun k hk => hu k (fun h => hk (le_antisymm (hj k) h)),he⟩

theorem positive_column {j : Fin 3} (hj : ∀ k ≠ j, a k ≤ 0) {p : ℤ} (hp : 0 < p)
    {B : Mat 3} {v : Vec 3} (hv : v ∈ step a B p) : ∃ c : ℂ, v = c • B.col j := by
  obtain ⟨u,hu,rfl⟩ := hv
  refine ⟨u j,?_⟩
  funext k
  change ∑ l, B k l * u l = u j * B k j
  rw [Finset.sum_eq_single j, mul_comm]
  · intro l _ hl
    rw [hu l (not_le.mpr ((hj l hl).trans_lt hp)),mul_zero]
  simp

theorem shape_of_moving_column {Q : Square 3 ℚ} {j : Fin 3} (hj : 0 < a j)
    (hh : HorizontalAt 0 a Q H x) {v : ℂ → Vec 3} (ha : AnalyticAt ℂ v x) (hn : v x ≠ 0)
    (ht : ∀ᶠ t in 𝓝 x, v t ∈ step a (H t) (a j)) (hm : ∀ c : ℂ, deriv v x ≠ c • v x) :
    a j = 1 ∧ Shape a := by
  have hb (k) (hk : k ≠ j) := others_nonpositive hh.1 hj hk
  have he : a j = 1 := by
    by_contra h
    obtain ⟨b,hb'⟩ := positive_column hb hj ht.self_of_nhds
    obtain ⟨c,hc⟩ := positive_column hb (show 0 < a j-1 by omega) (HiggsGerm.derivative hh ha ht)
    have hbn : b ≠ 0 := by intro h'; exact hn (by rw [hb',h',zero_smul])
    exact hm (c/b) (by rw [hc,hb',smul_smul,div_mul_cancel₀ _ hbn])
  have hhi (k) : a k ≤ 1 := by
    by_cases hk : k = j
    · rw [hk,he]
    exact le_trans (hb k hk) zero_le_one
  refine ⟨he,fun k => ?_,hhi,⟨j,he⟩⟩
  obtain ⟨l,hl⟩ := hh.1.exists_complement k
  have := hhi l
  omega

end
end ZilberPink.Fuchsian.SpinSquare.Permuted
