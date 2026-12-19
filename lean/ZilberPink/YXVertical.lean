import ZilberPink.YXCut
import ZilberPink.YXSweep

/-!
# Sections over vertical cuts by two lifted homotopies
-/

namespace ZilberPink.Energy.Cut.Axis

open Set unitInterval Hermitian

variable (A : Axis) {P : Finset ℂ} {s h : ℝ}

theorem level_safe (hh : ∀ p ∈ P, s * A.y p < s * h) (x : ℝ) : A.point x h ∈ A.safe P s := by
  intro p hp
  right
  rw [A.y_point]
  exact hh p hp

theorem slide_safe (hh : ∀ p ∈ P, s * A.y p < s * h) {z : ℂ}
    (hz : z ∈ A.safe P s) (t : I) :
    A.point (A.x z) ((1 - t.val) * h + t.val * A.y z) ∈ A.safe P s := by
  intro p hp
  rw [A.x_point, A.y_point]
  rcases hz p hp with hk | hk
  · exact .inl hk
  right
  have hm := hh p hp
  have h₀ := t.property.1
  have h₁ := t.property.2
  rcases le_total (s * h) (s * A.y z) with he | he
  · nlinarith only [hm, mul_nonneg h₀ (sub_nonneg.mpr he)]
  · nlinarith only [hk, mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr he)]

variable {F Ω : Type*} [TopologicalSpace Ω] (X : FlatCover F Ω)

theorem exists_sheet (he : X.base = (P : Set ℂ)ᶜ) (hh : ∀ p ∈ P, s * A.y p < s * h)
    {p : Ω} (hp : X.z p ∈ A.safe P s) :
    ∃ B : Sheet X, B.region = A.safe P s ∧ B.lift (X.z p) = p := by
  let V := A.safe P s
  have hu : V ⊆ X.base := he.symm ▸ A.safe_avoids P s
  obtain ⟨q, hq⟩ := X.onto ⟨A.point 0 h, hu (A.level_safe hh 0)⟩
  let H := fun w : I × V => A.point (w.1.val * A.x w.2.val) h
  let K := fun w : I × V => A.point (A.x w.2.val) ((1 - w.1.val) * h + w.1.val * A.y w.2.val)
  have hx : Continuous (fun w : I × V => A.x w.2.val) :=
    A.continuous_x.comp (continuous_subtype_val.comp continuous_snd)
  have hy : Continuous (fun w : I × V => A.y w.2.val) :=
    A.continuous_y.comp (continuous_subtype_val.comp continuous_snd)
  have ht : Continuous (fun w : I × V => w.1.val) := continuous_subtype_val.comp continuous_fst
  have hH : Continuous H := A.continuous_point (ht.mul hx) continuous_const
  have hK : Continuous K :=
    A.continuous_point hx (((continuous_const.sub ht).mul continuous_const).add (ht.mul hy))
  have he₀ (v : V) : H (0, v) = X.z q := by
    have hk := congrArg Subtype.val hq
    change X.z q = A.point 0 h at hk
    simp [H, hk]
  obtain ⟨f, hf, hf'⟩ := X.sweep hH (fun _ => hu (A.level_safe hh _))
    (f := fun _ => q) continuous_const he₀
  have he₁ (v : V) : K (0, v) = X.z (f v) := by rw [hf']; simp [K, H]
  obtain ⟨g, hg, hg'⟩ := X.sweep hK (fun w => hu (A.slide_safe hh w.2.property w.1)) hf he₁
  have he₂ (v : V) : X.z (g v) = v.val := by rw [hg']; simp [K]
  exact X.sheet_of_section (A.open_safe P s) hg he₂ hp

end ZilberPink.Energy.Cut.Axis
