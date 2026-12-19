import ZilberPink.DiskLiftMass

/-!
# Local projective heights of finite tuples

Joining and taking products of tuples implements maximum and addition
of their local log heights. Each tuple here contains the constant one.
-/

namespace ZilberPink.Precision.DiskMoments

open Coordinates DiskObstruction Separation
noncomputable section

namespace FieldCover

namespace Heights
variable {R : Type}

inductive Form (R : Type) where
  | atom (x : R)
  | join (x y : Form R)
  | tensor (x y : Form R)

namespace Form

def value (φ : R → ℝ) : Form R → ℝ
  | atom x => Real.log (max 1 (φ x))
  | join a b => max (value φ a) (value φ b)
  | tensor a b => value φ a + value φ b

theorem nonneg (φ : R → ℝ) (h : Form R) : 0 ≤ value φ h := by
  induction h with
  | atom => exact Real.log_nonneg (le_max_left _ _)
  | join _ _ h₁ _ => exact le_max_of_le_left h₁
  | tensor _ _ h₁ h₂ => exact add_nonneg h₁ h₂

variable [Monoid R]

open scoped Classical in
def entries : Form R → Finset R
  | atom x => {1,x}
  | join a b => entries a ∪ entries b
  | tensor a b => Finset.image₂ (· * ·) (entries a) (entries b)

theorem one_mem (h : Form R) : 1 ∈ entries h := by
  classical
  induction h with
  | atom => simp [entries]
  | join _ _ h₁ _ => exact Finset.mem_union_left _ h₁
  | tensor _ _ h₁ h₂ => exact Finset.mem_image₂.mpr ⟨1,h₁,1,h₂,one_mul _⟩

theorem greatest (φ : R → ℝ) (hn : ∀ x, 0 ≤ φ x) (ho : φ 1 = 1)
    (hm : ∀ x y, φ (x*y) = φ x * φ y) (h : Form R) :
    IsGreatest (φ '' (h.entries : Set R)) (Real.exp (value φ h)) := by
  classical
  induction h with
  | atom x =>
    rw [value,Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_left _ _))]
    constructor
    · rcases le_total (φ x) 1 with h|h
      · exact ⟨1,by simp [entries],ho.trans (max_eq_left h).symm⟩
      exact ⟨x,by simp [entries],(max_eq_right h).symm⟩
    rintro _ ⟨y,hy,rfl⟩
    simp only [Finset.mem_coe,entries,Finset.mem_insert,Finset.mem_singleton] at hy
    rcases hy with rfl|rfl
    · rw [ho]; exact le_max_left _ _
    exact le_max_right _ _
  | join a b h₁ h₂ =>
    change IsGreatest _ (Real.exp (max (value φ a) (value φ b)))
    rw [Real.exp_monotone.map_max]
    constructor
    · rcases le_total (Real.exp (value φ b)) (Real.exp (value φ a)) with h|h
      · obtain ⟨x,hx,he⟩ := h₁.1
        exact ⟨x,Finset.mem_union_left _ hx,he.trans (max_eq_left h).symm⟩
      obtain ⟨x,hx,he⟩ := h₂.1
      exact ⟨x,Finset.mem_union_right _ hx,he.trans (max_eq_right h).symm⟩
    rintro _ ⟨x,hx,rfl⟩
    rcases Finset.mem_union.mp hx with hx|hx
    · exact le_max_of_le_left (h₁.2 ⟨_,hx,rfl⟩)
    exact le_max_of_le_right (h₂.2 ⟨_,hx,rfl⟩)
  | tensor a b h₁ h₂ =>
    rw [value,Real.exp_add]
    constructor
    · obtain ⟨x,hx,he⟩ := h₁.1
      obtain ⟨y,hy,hf⟩ := h₂.1
      exact ⟨x*y,Finset.mem_image₂.mpr ⟨x,hx,y,hy,rfl⟩,by rw [hm,he,hf]⟩
    rintro _ ⟨z,hz,rfl⟩
    obtain ⟨x,hx,y,hy,rfl⟩ := Finset.mem_image₂.mp hz
    rw [hm]
    exact mul_le_mul (h₁.2 ⟨_,hx,rfl⟩) (h₂.2 ⟨_,hy,rfl⟩) (hn _) (Real.exp_nonneg _)

end Form

end Heights
end FieldCover
end
end ZilberPink.Precision.DiskMoments
