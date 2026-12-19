import ZilberPink.ArithmeticFrameSplit

namespace ZilberPink.ArithmeticFrame

open Set Function Filter
open scoped Topology
noncomputable section

open MonoidAlgebra Module
namespace Split

variable {n : ℕ} {d : Fin n → ℕ} {G : Type} [Group G]
    (e : MonoidAlgebra K G ≃ₐ[K] Product d K)

/-- All change-of-basis constants are algebraic. -/
def decode (A : Product d ℂ) : MonoidAlgebra ℂ G :=
  ∑ i : Index d, read A i • mapRingHom G inc (e.symm (unit i))

theorem decode_apply (A : Product d ℂ) (g : G) :
    (decode e A).coeff g = ∑ i, read A i * inc ((e.symm (unit i)).coeff g) := by
  simp [decode,coeff_sum,Finsupp.finsetSum_apply]
  exact Finset.sum_congr rfl fun i _ => congrArg (read A i * ·) (mapRingHom_apply inc (e.symm (unit i)) g)

theorem extend_decode (A : Product d ℂ) : extend e (decode e A) = A := by
  simp only [decode,map_sum,map_smul,compatible,AlgEquiv.apply_symm_apply,inclusion_unit,expansion]

variable [Fintype G]

theorem injective : Injective (extend e) := by
  have he : finrank ℂ (MonoidAlgebra ℂ G) = finrank ℂ (Product d ℂ) := by
    have ht := e.toLinearEquiv.finrank_eq
    rw [finrank_eq_card_basis (MonoidAlgebra.basis G K),(read (d := d) (R := K)).finrank_eq,
      finrank_pi] at ht
    rw [finrank_eq_card_basis (MonoidAlgebra.basis G ℂ),(read (d := d) (R := ℂ)).finrank_eq,
      finrank_pi]
    exact ht
  have hs : Surjective (extend e).toLinearMap := fun y => ⟨_,extend_decode e y⟩
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mpr hs

def factorHom (i : Fin n) : G →* Matrix (Fin (d i)) (Fin (d i)) ℂ where
  toFun g := rep e g i
  map_one' := by rw [map_one];rfl
  map_mul' _ _ := by rw [map_mul];rfl

omit [Fintype G] in
theorem factor_algebraic (i : Fin n) (g : G) (j k : Fin (d i)) :
    IsAlgebraic ℚ (factorHom e i g j k) :=
  mem_algebraicClosure_iff.mp (e (of K G g) i j k).property

end Split
end
end ZilberPink.ArithmeticFrame
