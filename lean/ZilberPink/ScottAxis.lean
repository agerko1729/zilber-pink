import ZilberPink.YDRotation
import ZilberPink.YXStrip
import Mathlib.Data.Finset.Sort

/-!
# Ordering the punctures by projection onto an oriented real line
-/

namespace ZilberPink.Scott

open Set Function Filter Energy.Cut
open scoped Topology

theorem exists_axis (P : Finset ℂ) :
    ∃ (A : Axis) (h : ℝ), 0 < A.a.re ∧ 0 < h ∧
      ∀ p ∈ P, ∀ q ∈ P, p ≠ q → h ≤ |A.x p - A.x q| := by
  classical
  let Q := insert 0 (insert 1 P)
  have hd : ∀ᶠ t : ℝ in 𝓝 0, ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → t ≤ dist x y := by
    refine (eventually_all_finite Q.finite_toSet).mpr fun x _ =>
      (eventually_all_finite Q.finite_toSet).mpr fun y _ => ?_
    by_cases he : x = y
    · exact Eventually.of_forall fun _ h => (h he).elim
    exact (eventually_lt_nhds (dist_pos.mpr he)).mono fun _ h _ => h.le
  have hz : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,ht,hq⟩ := (hz.and
    (hd.filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨a,ha,h⟩ := Energy.exists_separating_rotation Q ht hq
  let d := t / (16 * ((Q.card : ℝ)+1)^2)
  have hp : 0 < d := by unfold d; positivity
  have hn : a.re ≠ 0 := by
    have h' := hp.trans_le (h 1 (by simp [Q]) 0 (by simp [Q]) one_ne_zero)
    simpa only [mul_one,mul_zero,Complex.zero_re,sub_zero,abs_pos] using h'
  have hs : P ⊆ Q := fun _ h => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h)
  rcases lt_or_gt_of_ne hn with h₀ | h₁
  · refine ⟨⟨-a,by simp [ha]⟩,d,by simpa using h₀,hp,fun p hp' q hq' he => ?_⟩
    change d ≤ |(-a*p).re - (-a*q).re|
    rw [neg_mul,neg_mul,Complex.neg_re,Complex.neg_re,neg_sub_neg,abs_sub_comm]
    exact h _ (hs hp') _ (hs hq') he
  exact ⟨⟨a,ha⟩,d,h₁,hp,fun p hp' q hq' he => h _ (hs hp') _ (hs hq') he⟩

theorem exists_order (P : Finset ℂ) (A : Axis) (hi : InjOn A.x (P : Set ℂ)) :
    ∃ p : Fin P.card → ℂ, range p = P ∧ StrictMono (A.x ∘ p) := by
  classical
  let Q := P.image A.x
  have he : Q.card = P.card := Finset.card_image_of_injOn hi
  let e := Q.orderIsoOfFin he
  choose p hp h using fun i => Finset.mem_image.mp (e i).property
  refine ⟨p,?_,fun i j hij => ?_⟩
  · apply Subset.antisymm
    · rintro _ ⟨i,rfl⟩
      exact hp i
    intro y hy
    obtain ⟨i,hi'⟩ := e.surjective ⟨A.x y,Finset.mem_image_of_mem _ hy⟩
    exact ⟨i,hi (hp i) hy ((h i).trans (congrArg Subtype.val hi'))⟩
  change A.x (p i) < A.x (p j)
  rw [h,h]
  exact e.strictMono hij

end ZilberPink.Scott
