import ZilberPink.FineSample
import ZilberPink.FineUniform

/-!
# Transfer of a strict height saving to an inverse sheet

No restriction on the dimension is needed when a
point with the required cost on the projection
has already been supplied.
-/

namespace ZilberPink.Precision.Locus

open Filter Metric Coordinates Separation MvPolynomial
open scoped Topology
noncomputable section

variable {n : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {x : ℕ → Vec n}
    (N : MaximalSystem L u x)


namespace MaximalSystem

variable {j : Fin (dimension N.s) ↪ Fin n} {κ : ℝ}

theorem FineSheet.lift_arithmeticCost {N : MaximalSystem L u x} {a c d h : ℕ} {R : ℝ}
    {j : Fin (dimension N.s) ↪ Fin n} (F : N.FineSheet a j R) (hh : N.RelativeLift a j R c)
    {t : Vec (dimension N.s)} (ht : t ∈ ball (x a ∘ j) R) (hp : ArithmeticCost t d h) :
    ArithmeticCost (F.lift t) (d*c) (c*(1+h)) := by
  obtain ⟨E,hE,hg,he,hd,h⟩ := hp
  letI := hE
  have eq := F.projects _ ht
  have hx (i) : F.lift t (j i) ∈ E := by rw [show F.lift t (j i) = t i from congrFun eq i]; exact he _
  obtain ⟨J,hJ,hei,hv,hc,hm⟩ := hh E (F.lift t) (F.mem_locus ht) (eq.symm ▸ ht) hx
  refine ⟨J,hJ,hg.trans hei,hv,hc.trans (Nat.mul_le_mul_right _ hd),?_⟩
  intro K hK hi v he
  apply hm K hi v he
  exact h K (hei.trans hi) (v ∘ j) (by rw [← Function.comp_assoc,he,eq])

variable (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop) (hm : ∀ i, Moderate L u g (fun a => x a i))
    (hj : IndependentResidue L u g (fun a => x a ∘ j)) (hκ : g < κ)
    (hF : ∀ᶠ a in (L : Filter ℕ), Nonempty (N.FineSheet a j (fineRadius u κ a)))

include hu hm hj hκ hF in
theorem exists_strict_return_of_projection {e : ℝ} (he : e < κ)
    (h : ∀ᶠ a in (L : Filter ℕ), ∃ (t : Vec (dimension N.s)) (d h : ℕ),
      t ∈ ball (x a ∘ j) (fineRadius u κ a) ∧ ArithmeticCost t d h ∧ (d:ℝ)*(1+h) ≤ fineScale u e a) :
    ∃ (y : ℕ → Vec n) (d h : ℕ → ℕ) (ε : ℝ), N.FineReturn κ j y ∧ 0 < ε ∧
      ∀ᶠ a in (L : Filter ℕ), ArithmeticCost (y a) (d a) (h a) ∧ (d a:ℝ)*(1+h a) ≤ (fineScale u κ a)^(1-ε) := by
  classical
  obtain ⟨c,hc,hc'⟩ := N.exists_relativeLift hu hm hj hκ
  have hs := hc.mul ((subpower_const hu.2 1).add hu.2 hc)
  obtain ⟨q,he',hq⟩ := exists_between he
  let ε := 1-q/κ
  have hk := hu.1.trans_lt hκ
  have hε : 0 < ε := sub_pos.mpr ((div_lt_one hk).mpr hq)
  let B := fun a (y : Vec n) (d h : ℕ) => N.OverFine κ j a y ∧ ArithmeticCost y d h ∧
    (d:ℝ)*(1+h) ≤ (fineScale u κ a)^(1-ε)
  have hw (a) : ∃ y d h, (∃ y d h, B a y d h) → B a y d h := by
    by_cases h : ∃ y d h, B a y d h
    · obtain ⟨y,d,h,h'⟩ := h
      exact ⟨y,d,h,fun _ => h'⟩
    exact ⟨0,0,0,fun h' => (h h').elim⟩
  choose y d ht hw using hw
  have hv : ∀ᶠ a in (L : Filter ℕ), B a (y a) (d a) (ht a) := by
    filter_upwards [hF,hc',h,hu.2.eventually (eventually_gt_atTop 0),
      (subpower_iff_rpow hu.2).mp hs _ (sub_pos.mpr he')] with a hF hl h hu hb
    apply hw
    obtain ⟨F⟩ := hF
    obtain ⟨t,d,h,ht,ha,hp⟩ := h
    refine ⟨F.lift t,d*c a,c a*(1+h),⟨F,t,ht,rfl⟩,F.lift_arithmeticCost hl ht ha,?_⟩
    have hu' : (0:ℝ) < u a := Nat.cast_pos.mpr hu
    push_cast at hb ⊢
    calc
      _ ≤ (c a:ℝ)*(1+c a)*((d:ℝ)*(1+h)) := by
        nlinarith only [show (0:ℝ) ≤ c a * d * h by positivity]
      _ ≤ (u a:ℝ)^(q-e) * (u a:ℝ)^e := mul_le_mul hb hp (by positivity) (by positivity)
      _ = _ := by
        rw [← Real.rpow_add hu',sub_add_cancel,fineScale,← Real.rpow_mul hu'.le]
        congr 1
        dsimp [ε]
        field_simp
        ring
  exact ⟨y,d,ht,ε,hv.mono fun _ h => h.1,hε,hv.mono fun _ h => h.2⟩

end MaximalSystem
end
end ZilberPink.Precision.Locus
