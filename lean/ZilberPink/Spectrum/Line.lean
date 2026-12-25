import ZilberPink.Spectrum.ModularMidpoint
import Mathlib.Data.Finset.Max
import ZilberPink.Spectrum.Families
import ZilberPink.Spectrum.Transport

/-!
# Finite subsets of the unit segment

Start with the two endpoints. Insert each new position between the
last one and the right endpoint. The triangle inequality through
these two old positions determines every new distance.
-/

namespace ZilberPink.Spectrum.Tensor
noncomputable section
variable (K : Type*) [Field K]

theorem wire_bool : (wire false true : Tensor Bool K) = 2 := by
  change ofRaw (Raw.wire false true) = ofRaw (Raw.diagonal 2)
  apply eq_iff.mpr
  refine Raw.same_of_eval (fun _ => Equiv.refl (Fin 2)) fun l => ?_
  change Bool → Fin 2 → K at l
  change (Raw.wire false true).eval l = (Raw.diagonal 2).eval l
  have hs (a : Fin 2) (i : Bool) : Raw.spread false true a i = a := by
    cases i <;> rfl
  rw [Raw.eval_wire, Raw.eval_diagonal]
  simp only [hs]

theorem wireDist_bool (f : Tensor Bool K →+* ℝ) : wireDist f false true = 1 := by
  rw [wireDist, wire_bool, map_ofNat, div_self (Real.log_pos (by norm_num : (1:ℝ) < 2)).ne']

variable [NumberField K]

private def Realizes (S : Finset ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (_ : Nontrivial ι)
    (f : Tensor ι K →+* ℝ) (i : ℝ → ι), MonotoneMap blocked f ∧
      ∀ x ∈ S, ∀ y ∈ S, wireDist f (i x) (i y) = |x-y|

private theorem endpoints : Realizes K {1, 0} := by
  obtain ⟨f, hf⟩ := exists_modular (ι := Bool) (K := K)
  refine ⟨Bool, inferInstance, inferInstance, inferInstance, f, fun x => decide (x = 1), hf, ?_⟩
  have hr := wireDist_bool K f
  have hl : wireDist f true false = 1 := by rw [wireDist, wire_symm true false, ← wireDist, hr]
  have hs (p : Bool) : wireDist f p p = 0 := by simp [wireDist, wire_self]
  simp [hr, hl, hs]

private theorem insert_next {S : Finset ℝ} {a x : ℝ}
    (ha : a ∈ S) (hmax : ∀ y ∈ S, y ≤ a) (ha' : a < 1) (hax : a ≤ x) (hx : x ≤ 1)
    (h : Realizes K (insert 1 S)) : Realizes K (insert x (insert 1 S)) := by
  obtain ⟨ι, hι, dι, nι, f, i, hf, hi⟩ := h
  have h1 : 1 ∈ insert 1 S := Finset.mem_insert_self ..
  have h₀ : a ∈ insert 1 S := Finset.mem_insert_of_mem ha
  have hd : wireDist f (i a) (i 1) = 1-a := by
    rw [hi _ h₀ _ h1, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr ha'.le)]
  have hp : i a ≠ i 1 := by
    intro he
    rw [he, hi _ h1 _ h1, sub_self, abs_zero] at hd
    linarith
  let t := (x-a)/(1-a)
  have ht : 0 ≤ t := div_nonneg (sub_nonneg.mpr hax) (sub_nonneg.mpr ha'.le)
  have ht' : t ≤ 1 := (div_le_one (sub_pos.mpr ha')).mpr (sub_le_sub_right hx a)
  obtain ⟨g, hg, _, hold, hl, hr⟩ := modular_interpolate f hf hp t ht ht'
  have he : t * (1-a) = x-a := div_mul_cancel₀ _ (sub_pos.mpr ha').ne'
  rw [hd, he] at hl
  rw [hd, sub_mul, one_mul, he, sub_sub_sub_cancel_right] at hr
  have laws := wireDist_laws g (fun _ _ h => hg _ _ (blocked_of_le h))
  have sym (u v) := (laws u v u).2.2.1
  have tri (u v z) := (laws u v z).2.2.2
  have hnew (y : ℝ) (hy : y ∈ insert 1 S) : wireDist g none (some (i y)) = |x-y| := by
    rcases Finset.mem_insert.mp hy with rfl | hy'
    · rw [hr, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hx)]
    have hy₀ := hmax y hy'
    have upper := tri none (some (i a)) (some (i y))
    have lower := tri (some (i 1)) none (some (i y))
    rw [hl, hold, hi _ h₀ _ hy, abs_of_nonneg (sub_nonneg.mpr hy₀)] at upper
    rw [hold, hi _ h1 _ hy, abs_of_nonneg (sub_nonneg.mpr (hy₀.trans ha'.le)),
      sym (some (i 1)) none, hr] at lower
    rw [abs_of_nonneg (sub_nonneg.mpr (hy₀.trans hax))]
    linarith
  refine ⟨Option ι, inferInstance, inferInstance, inferInstance, g,
    fun y => if y = x then none else some (i y), hg, fun y hy z hz => ?_⟩
  by_cases ey : y = x <;> by_cases ez : z = x
  · simp [ey, ez, (laws none none none).2.1]
  · simpa [ey, ez] using hnew z ((Finset.mem_insert.mp hz).resolve_left ez)
  · simpa [ey, ez, sym (some (i y)) none, abs_sub_comm y x] using
      hnew y ((Finset.mem_insert.mp hy).resolve_left ey)
  · simp only [if_neg ey, if_neg ez, hold]
    exact hi _ ((Finset.mem_insert.mp hy).resolve_left ey) _ ((Finset.mem_insert.mp hz).resolve_left ez)

theorem modular_segment (S : Finset ℝ)
    (h : ∀ x ∈ S, x ∈ Set.Icc (0:ℝ) 1) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (_ : Nontrivial ι)
      (f : Tensor ι K →+* ℝ) (i : ℝ → ι), MonotoneMap blocked f ∧
        ∀ x ∈ S, ∀ y ∈ S, wireDist f (i x) (i y) = |x-y| := by
  have h' : Realizes K (insert 1 (insert 0 S)) := by
    induction S using Finset.induction_on_max with
    | empty => simpa using endpoints K
    | insert x S hlt ih =>
      have hx := h x (Finset.mem_insert_self ..)
      let A := insert (0:ℝ) S
      have hn : A.Nonempty := ⟨0, Finset.mem_insert_self ..⟩
      let a := A.max' hn
      have ha : a ∈ A := A.max'_mem hn
      have hb : a ≤ x ∧ a < 1 := by
        rcases Finset.mem_insert.mp ha with he | he
        · rw [he]; exact ⟨hx.1, zero_lt_one⟩
        exact ⟨(hlt _ he).le, (hlt _ he).trans_le hx.2⟩
      rw [Finset.insert_comm 0 x, Finset.insert_comm 1 x]
      exact insert_next K ha (A.le_max' · ·) hb.2 hb.1 hx.2
        (ih fun y hy => h y (Finset.mem_insert_of_mem hy))
  obtain ⟨ι, hι, dι, nι, f, i, hf, hi⟩ := h'
  exact ⟨ι, hι, dι, nι, f, i, hf, fun x hx y hy => hi x (by simp [hx]) y (by simp [hy])⟩

end
end ZilberPink.Spectrum.Tensor

/-!
## A compatible modular spectrum on the real line

Rescale each finite collection into the unit interval. Its
widths are fixed by the placement, so compactness glues all
the configurations simultaneously.
-/

namespace ZilberPink.Spectrum
open Tensor
noncomputable section

def Config.positions (C : Config ℝ) : Finset ℝ := Finset.univ.image C.point

theorem Config.occupied (C : Config ℝ) : C.positions.Nonempty :=
  Finset.univ_nonempty.image _

def Config.span (C : Config ℝ) : ℝ :=
  C.positions.max' C.occupied - C.positions.min' C.occupied

variable (K : Type*) [Field K] [NumberField K]

private theorem finite_line (S : Finset ℝ) :
    ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (_ : Nontrivial ι)
      (f : Tensor ι K →+* ℝ) (i : ℝ → ι) (v : ℝ), MonotoneMap blocked f ∧ 0 < v ∧
      ∀ x ∈ S, ∀ y ∈ S, wireDist f (i x) (i y) = v⁻¹ * |x-y| := by
  let T := insert 0 S
  have hT : T.Nonempty := ⟨0, by simp [T]⟩
  let a := T.min' hT
  let b := T.max' hT
  let v := b-a+1
  have hv : 0 < v := by
    have : a ≤ b := T.min'_le _ (T.max'_mem hT)
    unfold v
    linarith
  let φ := fun x : ℝ => (x-a)/v
  have hφ : ∀ x ∈ S.image φ, x ∈ Set.Icc (0:ℝ) 1 := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    have hy' : y ∈ T := Finset.mem_insert_of_mem hy
    exact ⟨div_nonneg (sub_nonneg.mpr (T.min'_le _ hy')) hv.le,
      (div_le_one hv).mpr (by have : y ≤ b := T.le_max' _ hy'; unfold v; linarith)⟩
  obtain ⟨ι, hf, hd, hn, f, i, hm, hi⟩ := modular_segment K (S.image φ) hφ
  refine ⟨ι, hf, hd, hn, f, i ∘ φ, v, hm, hv, fun x hx y hy => ?_⟩
  rw [Function.comp_apply, Function.comp_apply,
    hi _ (Finset.mem_image_of_mem φ hx) _ (Finset.mem_image_of_mem φ hy)]
  rw [show φ x - φ y = (x-y)/v by unfold φ; ring, abs_div, abs_of_pos hv, div_eq_inv_mul]

/-- The span multiplies the natural logarithm of a normalized
spectral point. One family realizes every finite list, with
regrouping and repeated positions allowed. -/
theorem exists_modular_line : Nonempty (ModularFamily K Config.span) := by
  classical
  apply family_of_local
  intro a
  let S := a.biUnion Config.positions
  obtain ⟨ι, hf, hd, hn, f, i, v, hm, hv, h⟩ := finite_line K S
  letI := hf
  letI := hd
  letI := hn
  refine ⟨ι, hf, hd, hn, f, i, v, hm, fun C hC => ?_⟩
  have hh : C.positions ⊆ S := fun _ hx => Finset.mem_biUnion.mpr ⟨C, hC, hx⟩
  have ht := width_line f (fun _ _ l => hm _ _ (blocked_of_le l)) i v⁻¹ C.positions C.occupied
    (fun x hx y hy => h x (hh hx) y (hh hy))
  rw [← Finset.image_image]
  change C.span = v * width f (C.positions.image i)
  rw [ht, ←mul_assoc, mul_inv_cancel₀ hv.ne', one_mul]
  rfl

end
end ZilberPink.Spectrum
