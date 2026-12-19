import ZilberPink.RayDegreeFace
import ZilberPink.RayDegreeExcess

/-!
# Cancellation at one frozen face for every prescribed exponent on that face
-/

namespace ZilberPink.Coordinates.JointCusp.RayDegree

open Function Set Filter
open scoped Topology
noncomputable section

open Tower
variable {k : ℕ} {A : Type*} (S : Finset A) (p : A → Ex k) (c : A → ℂ)

def value (Y : Fin k → ℝ) : ℂ := ∑ a ∈ S, c a * (mon Y (p a) : ℂ)

def rays (Y : Fin k → ℝ) (I : Index k) (w : ℤ) (v : ℕ → ℝ) : Prop :=
  ∀ m : Fin k → ℕ, (∀ i, 0 < m i) → ∃ C : ℝ, ∀ᶠ n in atTop,
    ‖value S p c (along I Y (fun i => m i) (v n))‖ ≤ C * v n ^ w

variable {S p c} {Y : Fin k → ℝ} {I : Index k} {w : ℤ} {v : ℕ → ℝ}
  (hv : Tendsto v atTop atTop) (h : rays S p c Y I w v)
include hv h

theorem cancellation (b : Ex k) (hb : w < deg b I) :
    value (S.filter (fun a => cut I (p a) = b)) p c Y = 0 := by
  classical
  let d := fun a => deg (p a) I
  let f := fun a => c a * (mon Y (cut Iᶜ (p a)) : ℂ)
  have hg (m : Fin k → ℕ) (hm : ∀ i, 0 < m i) :
      ∑ a ∈ S with d a = deg b I, f a * (mon (fun i => m i) (cut I (p a)) : ℂ) = 0 := by
    obtain ⟨C,hC⟩ := h m hm
    apply homogeneous hv S _ d (C := C) _ hb
    simpa only [value,mon_along,Complex.ofReal_mul,Complex.ofReal_pow,← mul_assoc] using hC
  have hh := grid _ (fun a => cut I (p a)) f hg b
  have he : (S.filter (fun a => d a = deg b I)).filter (fun a => cut I (p a) = b) =
      S.filter (fun a => cut I (p a) = b) := by
    ext a
    simp only [Finset.mem_filter]
    refine ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,?_⟩,h.2⟩⟩
    rw [← h.2,cut_deg]
  rw [he] at hh
  rw [value,← zero_mul (mon Y b : ℂ),← hh,Finset.sum_mul]
  refine Finset.sum_congr rfl fun a ha => ?_
  rw [mon_split I Y (p a),Complex.ofReal_mul,← mul_assoc,(Finset.mem_filter.mp ha).2]
end
end ZilberPink.Coordinates.JointCusp.RayDegree
