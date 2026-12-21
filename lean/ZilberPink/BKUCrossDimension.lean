import ZilberPink.BKUCrossProjection
import ZilberPink.BKUCrossLine
import ZilberPink.UFFiberDimension

/-!
# Counting coordinates after a pair relation

A joint fiber has bounded dimension when every subvariety
on which all coordinates are constant has bounded dimension.
On a curve dominating two punctured lines either coordinate
can be deleted without changing that bound.
-/

namespace ZilberPink.Coordinates.LineProduct

open AffineLine Set
noncomputable section
open Classical
variable {B : ModelObj} {w : ℤ} {Z Y : Subvariety B.X}
    {S : Finset (Axis B w)} {k : ℤ}

def FiberBound (S : Finset (Axis B w)) (Y : Subvariety B.X) (k : ℤ) : Prop :=
  ∀ Z ≤ Y, (∀ a ∈ S, ¬ a.varies Z) → sdim Z ≤ k

theorem FiberBound.mono (hf : FiberBound S Y k) (hz : Z ≤ Y) : FiberBound S Z k :=
  fun T ht => hf T (ht.trans hz)

theorem FiberBound.dimension (hf : FiberBound S Y k) : sdim Y ≤ k + S.card := by
  induction S using Finset.induction_on generalizing Y with
  | empty => simpa using hf Y le_rfl (by simp)
  | @insert a S ha ih =>
    obtain ⟨x, hx⟩ := Y.isIrreducible.1
    let F := inside (ProjectiveModel.fiberIn a.f Y (a.f x))
    have hm := sdim_strictMono B.smooth.1
    have hl (Z : Subvariety B.X) (hz : Z ∈ F) : Z ≤ Y := fun _ hu => (hz hu).1
    obtain ⟨T, ht, _⟩ := exists_maximal_above sdim F (sdim Y)
      (fun _ h => hm.monotone (hl _ h)) (fun _ _ _ _ h => hm h)
      (show ZilberPink.point x ∈ F from singleton_subset_iff.mpr ⟨hx, rfl⟩)
    have hT : FiberBound S T k := by
      intro Z hz hv
      apply hf Z (hz.trans (hl _ ht.1))
      intro b hb
      rcases Finset.mem_insert.mp hb with rfl | hb
      · rintro ⟨u, hu, v, hv', hn⟩
        exact hn ((ht.1 (hz hu)).2.trans (ht.1 (hz hv')).2.symm)
      exact hv b hb
    have h₁ := ih hT
    have h₂ := a.regular.fiber_dim ht
    have h₃ : sdim (a.regular.imageClosure Y) ≤ 1 :=
      ((sdim_strictMono (smooth a.P).1).monotone (le_whole _)).trans_eq (sdim_whole _)
    rw [Finset.card_insert_of_notMem ha]
    omega

/-- The first coordinate cannot vary alone inside this pair
correspondence. -/
def Axis.Depends (a b : Axis B w) (Z : Subvariety B.X) : Prop :=
  ∀ T ≤ Z, a.varies T → b.varies T

theorem Axis.depends_of_curve (a b : Axis B w)
    (hd : sdim ((a.pair_regular b).imageClosure Z) = 1) (hv : b.varies Z) : a.Depends b Z := by
  intro T ht ha
  have h₁ := ((model a.P).regular_fst (model b.P)).sdim_imageClosure_le ((a.pair_regular b).imageClosure T)
  rw [a.fst_image, (a.varies_iff T).mp ha, sdim_whole] at h₁
  have he : (a.pair_regular b).imageClosure T = (a.pair_regular b).imageClosure Z := by
    have hl : (a.pair_regular b).imageClosure T ≤ (a.pair_regular b).imageClosure Z :=
      closure_mono (image_mono ht)
    by_contra hn
    have hh := sdim_strictMono ((model a.P).smooth_segre (model b.P) (smooth a.P) (smooth b.P)).1
      (lt_of_le_of_ne hl hn)
    omega
  apply (b.varies_iff T).mpr
  rw [← a.snd_image, he, a.snd_image]
  exact (b.varies_iff Z).mp hv

theorem FiberBound.erase (hf : FiberBound S Z k) {a b : Axis B w} (hb : b ∈ S) (hn : a ≠ b)
    (hd : a.Depends b Z) : FiberBound (S.erase a) Z k := by
  intro T ht hv
  apply hf T ht
  intro c hc
  by_cases he : c = a
  · subst c
    exact fun hh => hv b (Finset.mem_erase.mpr ⟨hn.symm, hb⟩) (hd T ht hh)
  exact hv c (Finset.mem_erase.mpr ⟨he, hc⟩)

end
end ZilberPink.Coordinates.LineProduct
