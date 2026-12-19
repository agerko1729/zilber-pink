import ZilberPink.TransvectionPatch
import ZilberPink.TransvectionIndex
import ZilberPink.LegendrePeriod

/-!
# The ordinary index of an affine elliptic parameter
-/

namespace ZilberPink.Legendre.Parameter

open Set Function Filter Coordinates AffineLine RiemannCover.Inertia
open scoped Topology
noncomputable section

variable {P : Finset ℂ} {A : Parameter (model P)}

def Affine (A : Parameter (model P)) : Prop :=
  ∃ a b : ℂ, a ≠ 0 ∧ ∀ x, A.f x = a * coord x + b

theorem shifted_affine (c : ℂ) (h₀ : c ∈ P) (h₁ : c+1 ∈ P) :
    (shifted P c h₀ h₁).Affine :=
  ⟨1,-c,one_ne_zero,fun _ => by simp [shifted,sub_eq_add_neg]⟩

theorem sheet_available {a b : ℂ} (ha : a ≠ 0) (hf : ∀ x, A.f x = a * coord x + b) (z : ℂ) :
    ∃ i, A.sheet i = Patch.pick z := by
  let w := fun n : ℕ => (z + (n:ℂ)*Complex.I - b) / a
  have he (n : ℕ) : a * w n + b = z + (n:ℂ)*Complex.I := by
    unfold w
    rw [mul_div_cancel₀ _ ha,sub_add_cancel]
  have hi : Injective w := by
    intro n m h
    have hh := congrArg (fun t => a*t+b) h
    change a*w n+b = a*w m+b at hh
    rw [he,he] at hh
    exact Nat.cast_injective (mul_right_cancel₀ Complex.I_ne_zero (add_left_cancel hh))
  have hs : ∃ n, w n ∉ P := by
    by_contra! hn
    exact infinite_range_of_injective hi (P.finite_toSet.subset (range_subset_iff.mpr hn))
  obtain ⟨n,hn⟩ := hs
  refine ⟨of (w n) hn,?_⟩
  change Patch.pick (A.f _) = _
  rw [hf,show coord (of (w n) hn) = w n from rfl,he]
  simp [Patch.pick]

theorem patch_of_affine {a b z : ℂ} (ha : a ≠ 0) (hf : ∀ x, A.f x = a * coord x + b)
    (h₀ : a*z+b ≠ 0) (h₁ : a*z+b ≠ 1) :
    ∃ i, ∀ᶠ t in 𝓝 z, ∀ h : t ∉ P, of t h ∈ A.variation.patch i := by
  obtain ⟨i,hi⟩ := sheet_available ha hf (a*z+b)
  have hm : a*z+b ∈ (A.sheet i).region := by rw [hi]; exact Patch.covers h₀ h₁
  have hc : Continuous (fun t : ℂ => a*t+b) := by fun_prop
  have ht : ∀ᶠ t in 𝓝 z, ∀ h : t ∉ P, of t h ∈ A.variation.patch i := by
    filter_upwards [(hc.tendsto z).eventually ((A.sheet i).isOpen.mem_nhds hm)] with t hh h
    change A.f (of t h) ∈ (A.sheet i).region
    rw [hf]
    exact hh
  exact ⟨i,ht⟩

theorem Affine.index (h : A.Affine) (x : Space P) : 2 ≤ rigidityIndex A.variation x := by
  classical
  obtain ⟨a,b,ha,hf⟩ := h
  let S : Finset (Option ℂ) := {none,some (-b/a),some ((1-b)/a)}
  have hs : S.card ≤ 3 := by
    have h₁ := Finset.card_insert_le (none : Option ℂ) {some (-b/a),some ((1-b)/a)}
    have h₂ := Finset.card_insert_le (some (-b/a)) {some ((1-b)/a)}
    simp only [Finset.card_singleton] at h₂
    unfold S
    omega
  apply rigidityIndex_of_three A.variation S hs
  intro q _ hn
  cases q with
  | none => exact False.elim (hn (by simp [S]))
  | some z =>
    have h₀ : a*z+b ≠ 0 := by
      intro he
      apply hn
      have hu : z = -b/a := (eq_div_iff ha).mpr (by linear_combination he)
      simp [S,hu]
    have h₁ : a*z+b ≠ 1 := by
      intro he
      apply hn
      have hu : z = (1-b)/a := (eq_div_iff ha).mpr (by linear_combination he)
      simp [S,hu]
    obtain ⟨i,ht⟩ := patch_of_affine ha hf h₀ h₁
    unfold localCodimension
    rw [meridian_one_of_patch A.variation ht (exists_model_meridian x (some z)).choose_spec,Scott.codim_one]

end
end ZilberPink.Legendre.Parameter
