import ZilberPink.RayDegreeGrid

/-!
# The degree and the restriction of a monomial along a face
-/

namespace ZilberPink.Coordinates.JointCusp.RayDegree

open Function Set Filter
open scoped Topology
noncomputable section

open Tower
variable {k : ℕ} {I J : Index k} {a b : Ex k}

def cut (I : Index k) (a : Ex k) : Ex k := fun i => if i ∈ I then a i else 0

def deg (a : Ex k) (I : Index k) : ℕ := ∑ i ∈ I, a i

theorem cut_le (h : cut J a = cut J b) (hi : I ⊆ J) : deg a I = deg b I :=
  Finset.sum_congr rfl fun i ht => by simpa only [cut,if_pos (hi ht)] using congrFun h i

theorem cut_deg (I : Index k) (a : Ex k) : deg (cut I a) I = deg a I :=
  Finset.sum_congr rfl fun _ hi => if_pos hi

theorem mon_cut (Y : Fin k → ℝ) (I : Index k) (a : Ex k) :
    mon Y (cut I a) = ∏ i ∈ I, Y i ^ a i := by
  simp [mon,cut,pow_ite]

def along (I : Index k) (Y M : Fin k → ℝ) (s : ℝ) : Fin k → ℝ :=
  fun i => if i ∈ I then M i * s else Y i

theorem mon_along (I : Index k) (Y M : Fin k → ℝ) (s : ℝ) (a : Ex k) :
    mon (along I Y M s) a = mon Y (cut Iᶜ a) * mon M (cut I a) * s ^ deg a I := by
  have he : mon (fun _ => s) (cut I a) = s ^ deg a I := by
    rw [mon_cut,Finset.prod_pow_eq_pow_sum]
    rfl
  rw [← he]
  simp only [mon,← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  by_cases h : i ∈ I <;> simp [along,cut,h,mul_pow]

theorem mon_split (I : Index k) (Y : Fin k → ℝ) (a : Ex k) :
    mon Y a = mon Y (cut Iᶜ a) * mon Y (cut I a) := by
  have he : along I Y Y 1 = Y := by ext i; simp [along]
  simpa only [he,one_pow,mul_one] using mon_along I Y Y 1 a
end
end ZilberPink.Coordinates.JointCusp.RayDegree
