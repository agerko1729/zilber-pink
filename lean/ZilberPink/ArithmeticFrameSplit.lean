import ZilberPink.ArithmeticFrameFunctions
import Mathlib.RepresentationTheory.Maschke
import Mathlib.RingTheory.SimpleModule.IsAlgClosed

namespace ZilberPink.ArithmeticFrame

open Set Function Filter
open scoped Topology
noncomputable section

namespace Split
open MonoidAlgebra

variable {n : ℕ} (d : Fin n → ℕ)

abbrev Product (R : Type) := ∀ i, Matrix (Fin (d i)) (Fin (d i)) R
abbrev Index := Σ i, Fin (d i) × Fin (d i)

variable {d} {R : Type} [Field R]

def read : Product d R ≃ₗ[R] (Index d → R) where
  toFun f j := f j.1 j.2.1 j.2.2
  invFun a j u v := a ⟨j,u,v⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def unit (i : Index d) : Product d R := read.symm (Pi.single i 1)

theorem expansion (A : Product d R) : ∑ i, read A i • unit i = A := by
  apply read.injective
  simp only [map_sum,map_smul,unit,LinearEquiv.apply_symm_apply]
  ext j
  simp [Pi.single_apply]

def inclusion (d : Fin n → ℕ) : Product d K →ₐ[K] Product d ℂ where
  toFun f i := (f i).map inc
  map_zero' := by ext; simp
  map_add' _ _ := by ext; simp
  map_one' := by funext i; exact Matrix.map_one _ (map_zero _) (map_one _)
  map_mul' _ _ := by funext i; exact Matrix.map_mul
  commutes' a := by
    ext i j k
    change inc ((algebraMap K (Matrix (Fin (d i)) (Fin (d i)) K) a) j k) =
      (algebraMap K (Matrix (Fin (d i)) (Fin (d i)) ℂ) a) j k
    by_cases h : j = k <;> simp [Matrix.algebraMap_eq_diagonal,h]

theorem inclusion_unit (j : Index d) : inclusion d (unit j) = unit j := by
  apply read.injective
  ext a
  change inc (read (unit j) a) = read (unit j) a
  simp only [unit,LinearEquiv.apply_symm_apply,Pi.single_apply]
  split <;> simp

variable (G : Type) [Group G] [Fintype G]

theorem exists_factors :
    ∃ (n : ℕ) (d : Fin n → ℕ), Nonempty (MonoidAlgebra K G ≃ₐ[K] Product d K) := by
  haveI : IsAlgClosure ℚ K := algebraicClosure.isAlgClosure ℚ ℂ
  haveI : IsAlgClosed K := IsAlgClosure.isAlgClosed ℚ
  haveI : NeZero (Nat.card G : K) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  obtain ⟨n,d,_,e⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed K (MonoidAlgebra K G)
  exact ⟨n,d,e⟩

variable {G} (e : MonoidAlgebra K G ≃ₐ[K] Product d K)

def rep : G →* Product d ℂ := (inclusion d).toMonoidHom.comp (e.toMonoidHom.comp (of K G))
def extend : MonoidAlgebra ℂ G →ₐ[ℂ] Product d ℂ := lift ℂ _ G (rep e)

omit [Fintype G] in
theorem extend_of (g : G) : extend e (of ℂ G g) = rep e g := lift_of _ _

omit [Fintype G] in
theorem compatible (x : MonoidAlgebra K G) :
    extend e (mapRingHom G inc x) = inclusion d (e x) := by
  change lift ℂ _ G (rep e) (mapRingHom G (algebraMap K ℂ) x) = _
  rw [lift_mapRingHom_algebraMap]
  have he : lift K _ G (rep e) = (inclusion d).comp e.toAlgHom := by
    apply (lift K _ G).symm.injective
    rw [Equiv.symm_apply_apply]
    rfl
  rw [he]
  rfl

end Split
end
end ZilberPink.ArithmeticFrame
