import ZilberPink.GramVolumeBridge

namespace ZilberPink.GramVolume

open Set Function Filter
open scoped Topology
noncomputable section

open GramLeak Matrix FrameTaylor CauchyGate RiemannCover
open scoped ComplexOrder MatrixOrder
variable {I : Type} [Fintype I] [DecidableEq I] {G : Type} [Group G] [Fintype G]

theorem accuracy (ρ : G →* Equiv.Perm I) (X : Frame I)
    {d : ℕ} {T : Matrix (Modes I d ⊕ Modes I d) (Modes I d ⊕ Modes I d) ℂ}
    (hT : ∀ Z, Parallel ρ Z → leak T (double (copies d Z)) (double (copies d Z)) = logVol T) :
    |leak T (double (copies d X)) (double (copies d X)) - logVol T| ≤ 2*d*overhead ρ X X := by
  refine abs_le.mpr ⟨?_,by linarith only [bridge_double ρ X X hT]⟩
  obtain ⟨Z,hZ,hh,he⟩ := exists_anchor ρ X
  have hc := change_frame T (double (copies d Z)) (double (copies d X)) (double (copies d Z)) (double (copies d X))
  rw [identity_double,identity_double,hT Z hZ] at hc
  have hd : (0:ℝ) ≤ 2*d := by positivity
  have hx := mul_le_mul_of_nonneg_left (leak_to_larger hh) hd
  have hy := mul_le_mul_of_nonneg_left (leak_from_anchor ρ X X he) hd
  unfold overhead
  linarith only [hc,hx,hy]

theorem gate_accuracy {P : Finset ℂ} {n : ℕ} {M : Model P n}
    {D : ArithmeticFrame.Deck M G} {h : M.IsArithmetic}
    (A : ArithmeticFrame.Frame D h) (ρ : G →* Equiv.Perm I) (X : Frame I)
    (s t : List (Step M I)) (hs : ∀ i ∈ s, i.ideal ∈ range ρ) (ht : ∀ i ∈ t, i.ideal ∈ range ρ)
    (d l : ℕ) :
    let U := gate (product A ρ d l s) (product A ρ d l t)
    let Z := double (copies d X)
    |leak U Z Z - logVol U| ≤ 2*d*overhead ρ X X := by
  refine accuracy ρ X fun F hF => ?_
  have hb (i : Step M I) (hi : i.ideal ∈ range ρ) : Commute (i.ideal⁻¹.permMatrix ℂ) (gram F) := by
    obtain ⟨g,hg⟩ := hi
    rw [← hg]
    exact hF g
  exact (parallel_gate A ρ d l F hF s t (fun i hi => hb i (hs i hi)) (fun i hi => hb i (ht i hi))).2

end
end ZilberPink.GramVolume
