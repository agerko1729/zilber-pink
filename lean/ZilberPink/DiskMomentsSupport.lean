import ZilberPink.DiskMomentsEffective

/-!
# A supporting functional positive on all integral polynomial tests

Powers and products suffice for the required rational convex combinations.
-/

namespace ZilberPink.Precision.DiskMoments

open Coordinates DiskObstruction
noncomputable section

variable {n : ℕ} {f : Vec n → ℝ} {u v w a b c : ℝ}

private theorem coefficients {D E A B : ℝ} (hd : 0 < D) (he : 0 < E) (hB : 0 ≤ B)
    (h : B/E < A/D) :
    ∃ k l : ℕ, 0 < k ∧ k*D ≤ l*E ∧ (l:ℝ)*B ≤ k*A := by
  have hg : 0 < A-D/E*B := by
    rw [sub_pos,div_mul_eq_mul_div,div_lt_iff₀ he]
    linarith [(div_lt_div_iff₀ he hd).mp h]
  obtain ⟨k,hk⟩ := exists_nat_gt (B/(A-D/E*B))
  let l := ⌈(k:ℝ)*D/E⌉₊
  have hp : 0 < k := Nat.cast_pos.mp ((div_nonneg hB hg.le).trans_lt hk)
  refine ⟨k,l,hp,(div_le_iff₀ he).mp (Nat.le_ceil _),?_⟩
  have h₁ : (l:ℝ) ≤ k*(D/E)+1 := by rw [← mul_div_assoc]; exact (Nat.ceil_lt_add_one (by positivity)).le
  linarith only [(div_lt_iff₀ hg).mp hk,mul_le_mul_of_nonneg_right h₁ hB]

private theorem left_bound (hf : ∀ z, f z ≤ 1) (hn : ¬ Effective f v b)
    (h : Effective f u a) (hu : u < v) : (b-a)/(v-u) ≤ 1 := by
  rw [div_le_one (sub_pos.mpr hu)]
  by_contra! h'
  refine hn (h.mono fun z => ?_)
  linarith [mul_le_mul_of_nonneg_left (hf z) (sub_nonneg.mpr hu.le)]

private theorem right_bound (hf : ∀ z, 0 ≤ f z) (hn : ¬ Effective f v b)
    (h : Effective f w c) (hw : v ≤ w) : b ≤ c := by
  by_contra! h'
  refine hn (h.mono fun z => ?_)
  linarith [mul_le_mul_of_nonneg_right hw (hf z)]

private theorem slope_bound (hf : ∀ z, 0 ≤ f z) (hn : ¬ Effective f v b)
    (h₁ : Effective f u a) (hu : u < v) (h₂ : Effective f w c) (hw : v < w) :
    (b-a)/(v-u) ≤ (c-b)/(w-v) := by
  by_contra! h
  obtain ⟨k,l,hk,hp,hq⟩ := coefficients (sub_pos.mpr hu) (sub_pos.mpr hw)
    (sub_nonneg.mpr (right_bound hf hn h₂ hw.le)) h
  refine hn (h₁.combine h₂ (l:=l) hk fun z => ?_)
  linarith only [mul_le_mul_of_nonneg_right hp (hf z),hq]

def Positive (f : Vec n → ℝ) (M ρ : ℝ) : Prop :=
  0 ≤ M ∧ 0 ≤ ρ ∧ ρ ≤ 1 ∧ ∀ v b, Effective f v b → v*ρ ≤ M+b

theorem exists_positive (hf : ∀ z, f z ∈ Set.Icc 0 1) (hn : ¬ Effective f v b) :
    ∃ M ρ : ℝ, Positive f M ρ ∧ M + b = v*ρ := by
  let S := {s : ℝ | s = 0 ∨ ∃ u a, Effective f u a ∧ u < v ∧ s = (b-a)/(v-u)}
  have h₀ : 0 ∈ S := Or.inl rfl
  have hS : S.Nonempty := ⟨0,h₀⟩
  have h₁ : 1 ∈ upperBounds S := by
    rintro _ (rfl|⟨u,a,h,hu,rfl⟩)
    · exact zero_le_one
    exact left_bound (fun z => (hf z).2) hn h hu
  have hb : BddAbove S := ⟨1,h₁⟩
  let ρ := sSup S
  let M := v*ρ-b
  have he (u a : ℝ) (h : Effective f u a) : u*ρ ≤ M+a := by
    unfold M
    rcases lt_trichotomy u v with hu|rfl|hu
    · have ht : (b-a)/(v-u) ≤ ρ := le_csSup hb (Or.inr ⟨u,a,h,hu,rfl⟩)
      linarith only [(div_le_iff₀ (sub_pos.mpr hu)).mp ht]
    · linarith [right_bound (fun z => (hf z).1) hn h le_rfl]
    have ht : ρ ≤ (a-b)/(u-v) := by
      refine csSup_le hS ?_
      rintro _ (rfl|⟨w,c,h',hw,rfl⟩)
      · exact div_nonneg (sub_nonneg.mpr (right_bound (fun z => (hf z).1) hn h hu.le)) (by linarith)
      exact slope_bound (fun z => (hf z).1) hn h' hw h hu
    linarith only [(le_div_iff₀ (sub_pos.mpr hu)).mp ht]
  exact ⟨M,ρ,⟨by simpa using he 0 0 (effective_zero f),le_csSup hb h₀,csSup_le hS h₁,he⟩,sub_add_cancel _ _⟩

end
end ZilberPink.Precision.DiskMoments
