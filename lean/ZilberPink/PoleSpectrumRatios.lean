import ZilberPink.SpectrumCoverSpacing

/-!
# Encoding a positive scalar by two auxiliary real sites
-/

namespace ZilberPink.ScottMotion.RealSites.PoleData

open Set Function Coordinates Cardinal
noncomputable section

variable {P Q : Finset ℂ} {D : ℝ}

private theorem pair_exists {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∃ x ∈ Ioo 0 b, ¬ IsAlgebraic ℚ (x:ℂ) ∧ ¬ IsAlgebraic ℚ ((a*x^2:ℝ):ℂ) := by
  let S := {x : ℝ | IsAlgebraic ℚ (x:ℂ)}
  have hc : S.Countable := (Algebraic.countable ℚ ℂ).preimage Complex.ofReal_injective
  have ht : ¬ Ioo 0 b ⊆ S ∪ (fun t => Real.sqrt (t/a)) '' S :=
    fun h => hb.not_ge (Real.Ioo_countable_iff.mp ((hc.union (hc.image _)).mono h))
  obtain ⟨x,hx,he⟩ := not_subset.mp ht
  refine ⟨x,hx,fun h => he (.inl h),fun h => he (.inr ⟨a*x^2,h,?_⟩)⟩
  change Real.sqrt (a*x^2/a) = x
  rw [mul_div_cancel_left₀ _ ha.ne',Real.sqrt_sq hx.1.le]

def Config (D : ℝ) (P : Finset ℂ) : Prop := InUnit P ∧ Spaced D P

private def Room (D : ℝ) (P : Finset ℂ) (x : ℝ) : Prop :=
  0 < x ∧ ∀ z ∈ P, 0 < z.re → x < D * z.re

private theorem Room.exists_radius (P : Finset ℂ) (hD : 0 < D) : ∃ x, Room D P x := by
  induction P using Finset.induction_on with
  | empty => exact ⟨1,zero_lt_one,by simp⟩
  | @insert z P _ ih =>
    obtain ⟨x,hx,he⟩ := ih
    by_cases hp : 0 < z.re
    · refine ⟨min x (D*z.re/2),lt_min hx (by positivity),?_⟩
      intro y hy hv
      rcases Finset.mem_insert.mp hy with rfl|ht
      · exact (min_le_right _ _).trans_lt (half_lt_self (mul_pos hD hv))
      exact (min_le_left _ _).trans_lt (he _ ht hv)
    refine ⟨x,hx,fun y hy hv => ?_⟩
    rcases Finset.mem_insert.mp hy with rfl|ht
    · exact (hp hv).elim
    exact he _ ht hv

private theorem Room.smaller {u v : ℝ} (h : Room D P v) (hu : 0 < u) (hv : u ≤ v) :
    Room D P u :=
  ⟨hu,fun z hz hp => hv.trans_lt (h.2 z hz hp)⟩

variable {x a : ℝ}

private theorem Room.small (h : Room D P x) (hd : D ≤ 1) {z : ℂ} (hz : z ∈ P) (hp : 0 < z.re) :
    x < z.re :=
  (h.2 z hz hp).trans_le (mul_le_of_le_one_left hp.le hd)

private theorem Room.fresh (h : Room D P x) (hd : D ≤ 1) : (x:ℂ) ∉ P :=
  fun hx => lt_irrefl x (h.small hd hx h.1)

private theorem Room.insert (h : Room D P x) (hD : 0 < D) (hd : D ≤ 1)
    (ha : ¬ IsAlgebraic ℚ (x:ℂ)) (hp : Config D P) : Config D (insert (x:ℂ) P) := by
  have hx : x < 1 := h.small hd hp.1.1.2.1 zero_lt_one
  refine ⟨⟨⟨Finset.mem_insert_of_mem hp.1.1.1,Finset.mem_insert_of_mem hp.1.1.2.1,?_,?_⟩,?_⟩,?_⟩
  · intro z hz
    rcases Finset.mem_insert.mp hz with rfl|ht
    · rfl
    exact hp.1.1.2.2.1 z ht
  · intro z hz hy
    rcases Finset.mem_insert.mp hz with rfl|ht
    · exact (ha hy).elim
    exact hp.1.1.2.2.2 z ht hy
  · intro z hz
    rcases Finset.mem_insert.mp hz with rfl|ht
    · exact ⟨h.1.le,hx.le⟩
    exact hp.1.2 z ht
  intro u hu v hv hl
  rcases Finset.mem_insert.mp hu with rfl|hu <;> rcases Finset.mem_insert.mp hv with rfl|hv
  · exact (lt_irrefl _ hl).elim
  · exact h.2 v hv (h.1.trans hl)
  · have he : u.re ≤ 0 := le_of_not_gt (fun hn => hl.not_gt (h.small hd hu hn))
    exact he.trans_lt (mul_pos hD h.1)
  exact hp.2 _ hu _ hv hl

theorem Config.encode_ratio (hp : Config D P) (hD : 0 < D) (hd : D ≤ 1) (ha : 0 < a) :
    ∃ Q : Finset ℂ, P ⊆ Q ∧ Config D Q ∧ P.card < Q.card ∧
      ∃ u ∈ Q, ∃ v ∈ Q, u ≠ 0 ∧ v ≠ 0 ∧ u / v^2 = (a:ℂ) := by
  obtain ⟨b,hb⟩ := Room.exists_radius P hD
  obtain ⟨x,⟨hx,ht⟩,hc,hf⟩ := pair_exists ha (lt_min hb.1 (div_pos hD ha))
  have hn := hb.smaller hx (lt_min_iff.mp ht).1.le
  let y := a*x^2
  have hy : 0 < y := mul_pos ha (pow_pos hx _)
  have he : y < D*x := by
    have hu := (lt_div_iff₀ ha).mp (lt_min_iff.mp ht).2
    simpa only [y,pow_two,mul_comm x a,mul_assoc] using mul_lt_mul_of_pos_right hu hx
  have hv := hn.smaller hy ((he.le.trans (mul_le_of_le_one_left hx.le hd)))
  let S := insert (x:ℂ) P
  have hh : Room D S y := by
    refine ⟨hy,fun z hz hu => ?_⟩
    rcases Finset.mem_insert.mp hz with rfl|hz
    · exact he
    exact hv.2 z hz hu
  let T := insert (y:ℂ) S
  have hs : P ⊆ S := Finset.subset_insert _ _
  have hk : S ⊆ T := Finset.subset_insert _ _
  have hg : P.card < S.card := by simp [S,hn.fresh hd]
  have hxn : (x:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hx.ne'
  refine ⟨T,hs.trans hk,hh.insert hD hd hf (hn.insert hD hd hc hp),hg.trans_le (Finset.card_le_card hk),
    y,Finset.mem_insert_self ..,x,hk (Finset.mem_insert_self ..),Complex.ofReal_ne_zero.mpr hy.ne',hxn,?_⟩
  simp only [y,Complex.ofReal_mul,Complex.ofReal_pow,mul_div_cancel_right₀ _ (pow_ne_zero 2 hxn)]

end
end ZilberPink.ScottMotion.RealSites.PoleData
