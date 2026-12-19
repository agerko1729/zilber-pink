import ZilberPink.GramVolumeWords

namespace ZilberPink.GramRadius

open Set Function Filter
open scoped Topology
noncomputable section

open GramField PathCover Energy
variable {P : Finset ℂ} {w : punctured P}

theorem exists_centered {D : Disk} (hs : D.region ⊆ punctured P) (hc : D.center = w.val) :
    ∃ T : Patch (Total.proj (z := w)), T.disk = D ∧ T.chart.lift T.disk.center = PathCover.point w := by
  obtain ⟨B,hB⟩ := exists_diskLift (puncturedCover P w).cover hs (p := PathCover.point w) hc.symm
  exact ⟨⟨D,B⟩,rfl,hB⟩

/-- Radius errors are incurred only at the two ends of a word. -/
theorem word_bound (T : Patch (Total.proj (z := w))) (S : Finset (FundamentalGroup (punctured P) w)) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ (f : Total w → ℝ) (E c : ℝ), 0 ≤ E → Bounded Total.proj f E →
      (∀ g, |T.mean (f ∘ deck g) - f (deck g (PathCover.point w))| ≤ c) →
      ∀ v : List (FundamentalGroup (punctured P) w), (∀ a ∈ v, a ∈ S) →
        |f (deck v.prod (PathCover.point w))-f (PathCover.point w)| ≤ v.length*L*E+2*c := by
  classical
  let C := puncturedCover P w
  let Q := fun g : FundamentalGroup (punctured P) w => (⟨T.disk,C.translate T.chart g⟩ : Patch C.proj)
  choose L hL h using fun g => linked C.cover (isOpen_punctured P) (Q g) T
  let A := ∑ g ∈ S, L g
  refine ⟨A,Finset.sum_nonneg (fun i _ => hL i),fun f E c hE hf hc v hv => ?_⟩
  let u := fun b : FundamentalGroup (punctured P) w => T.mean (f ∘ deck b)
  have hj (g b : FundamentalGroup (punctured P) w) (hg : g ∈ S) : |u (g*b)-u b| ≤ A*E := by
    have hh : Bounded Total.proj (f ∘ deck b) E :=
      GramVolume.bounded_comp (continuous_deck b) (fun _ => rfl) hf
    have he : u (g*b) = (Q g).mean (f ∘ deck b) := by
      unfold u Patch.mean
      simp only [Function.comp_apply,deck_mul]
      rfl
    rw [he]
    exact (h g (f ∘ deck b) E hh).trans
      (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun a _ => hL a) hg) hE)
  have ha : |u v.prod-u 1| ≤ v.length*A*E := by
    induction v with
    | nil => simp
    | cons g v ih =>
      have hu := hj g v.prod (hv g (by simp))
      have ht := ih (fun i hi => hv i (List.mem_cons_of_mem _ hi))
      simp only [List.prod_cons,List.length_cons,Nat.cast_succ]
      refine (abs_sub_le _ (u v.prod) _).trans ((add_le_add hu ht).trans_eq ?_)
      ring
  have hb := hc 1
  rw [deck_one] at hb
  have hd := hc v.prod
  dsimp only [u] at ha
  exact abs_le.mpr ⟨by linarith only [(abs_le.mp ha).1,(abs_le.mp hb).1,(abs_le.mp hd).2],
    by linarith only [(abs_le.mp ha).2,(abs_le.mp hb).2,(abs_le.mp hd).1]⟩

end
end ZilberPink.GramRadius
