import ZilberPink.FaceGrowthPencil

/-!
# Removing the tallest face from a tube of logarithmic parameters

Moving a whole maximal face down to the next height leaves fewer
coordinates strictly below the maximum.
-/

namespace ZilberPink.Coordinates.JointCusp

open Filter Matrix Set

noncomputable section

variable {k : ℕ}

structure Box (z : Vec k) (b t R : ℝ) : Prop where
  low : ∀ i, b ≤ (z i).im
  high : ∀ i, (z i).im ≤ t
  attained : ∃ i, (z i).im = t
  width : ∀ i, |(z i).re| ≤ R

def below (z : Vec k) (t : ℝ) : Finset (Fin k) := Finset.univ.filter fun i => (z i).im < t

@[simp] theorem mem_below {z : Vec k} {t : ℝ} {i : Fin k} : i ∈ below z t ↔ (z i).im < t := by simp [below]

namespace Box

variable {z : Vec k} {b t R : ℝ} (h : Box z b t R)
include h

theorem height : b ≤ t := by
  obtain ⟨i,_⟩ := h.attained
  exact (h.low i).trans (h.high i)

theorem enlarge {b' R' : ℝ} (hb : b' ≤ b) (hR : R ≤ R') : Box z b' t R' :=
  ⟨fun i => hb.trans (h.low i),h.high,h.attained,fun i => (h.width i).trans hR⟩

theorem norm_le (hb : 0 ≤ b) (i : Fin k) : ‖z i‖ ≤ R + t := by
  have hh := Complex.norm_le_abs_re_add_abs_im (z i)
  rw [abs_of_nonneg (hb.trans (h.low i))] at hh
  exact hh.trans (add_le_add (h.width i) (h.high i))

theorem step (hb : 0 < b) (hne : (below z t).Nonempty) :
    ∃ (I : Finset (Fin k)) (u : Vec k) (s : ℝ), I.Nonempty ∧ b ≤ s ∧ s < t ∧
      (∀ i, if i ∈ I then 0 ≤ (u i).im else 0 < (u i).im) ∧ rayAt I u ((t:ℂ)*Complex.I) = z ∧
      ∀ x : ℂ, x.im = s → |x.re| ≤ 1 → Box (rayAt I u x) b s (R+1) ∧
        (below (rayAt I u x) s).card < (below z t).card := by
  classical
  let I := (below z t)ᶜ
  let u := fun i => if i ∈ I then ((z i).re:ℂ) else z i
  obtain ⟨j,hj,hh⟩ := Finset.exists_max_image (below z t) (fun i => (z i).im) hne
  let s := (z j).im
  have hI (i) : i ∈ I ↔ (z i).im = t := by
    simp only [I,Finset.mem_compl,mem_below,not_lt]
    exact ⟨fun h' => le_antisymm (h.high i) h',fun he => he.ge⟩
  obtain ⟨i,hi⟩ := h.attained
  have hne' : I.Nonempty := ⟨i,(hI i).mpr hi⟩
  refine ⟨I,u,s,hne',h.low j,mem_below.mp hj,?_,?_,?_⟩
  · intro l
    by_cases hl : l ∈ I
    · simp [u,hl]
    simpa [u,hl] using hb.trans_le (h.low l)
  · funext l
    by_cases hl : l ∈ I
    · rw [rayAt_apply,if_pos hl,show u l = _ from if_pos hl,← (hI l).mp hl]
      exact Complex.re_add_im _
    simp [rayAt_apply,u,hl]
  intro x hx hx'
  let v := rayAt I u x
  have he (l) (hl : l ∈ I) : v l = ((z l).re:ℂ) + x := by simp [v,rayAt_apply,u,hl]
  have he' (l) (hl : l ∉ I) : v l = z l := by simp [v,rayAt_apply,u,hl]
  have hmax (l) (hl : l ∈ I) : (v l).im = s := by simp [he l hl,hx]
  have he'' (l) (hl : l ∉ I) : l ∈ below z t := by simpa only [I,Finset.mem_compl,not_not] using hl
  have hbox : Box v b s (R+1) := by
    refine ⟨?_,?_,⟨i,hmax i ((hI i).mpr hi)⟩,?_⟩
    · intro l
      by_cases hl : l ∈ I
      · rw [hmax l hl]; exact h.low j
      rw [he' l hl]; exact h.low l
    · intro l
      by_cases hl : l ∈ I
      · exact (hmax l hl).le
      rw [he' l hl]; exact hh l (he'' l hl)
    intro l
    by_cases hl : l ∈ I
    · rw [he l hl,Complex.add_re,Complex.ofReal_re]
      exact (abs_add_le _ _).trans (add_le_add (h.width l) hx')
    rw [he' l hl]; exact (h.width l).trans (lt_add_one _).le
  have hsub : below v s ⊆ below z t := by
    intro l hl
    exact he'' l fun hi => (mem_below.mp hl).ne (hmax l hi)
  refine ⟨hbox,Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub,?_⟩)⟩
  change below v s ≠ below z t
  intro heq
  have hu := mem_below.mp (heq.symm ▸ hj)
  rw [he' j (by simpa only [I,Finset.mem_compl,not_not] using hj)] at hu
  exact (lt_irrefl s) hu

end Box
end
end ZilberPink.Coordinates.JointCusp
