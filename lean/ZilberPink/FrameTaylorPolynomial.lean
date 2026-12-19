import ZilberPink.FrameTaylorPartial
import ZilberPink.FrameTaylorEquation
import ZilberPink.FrameTaylorField

namespace ZilberPink.FrameTaylor

open Set Function Filter
open scoped Topology
noncomputable section


open OrbitDescent.Jet

open ArithmeticFrame (K inc)
variable {S : Subring ℂ} {D : ℂ} {n : ℕ} {u v : ℂ → ℂ}

private theorem polynomial (hu : Prefix S D n u) (a : ℂ) (p : Polynomial K)
    (hp : ∀ i, a * inc (p.coeff i) ∈ S) :
    Prefix S D n (fun z => a * p.eval₂ inc (u z)) := by
  have he (z) : a * p.eval₂ inc (u z) = ∑ i ∈ p.support, (a * inc (p.coeff i)) * (u z)^i := by
    rw [Polynomial.eval₂_eq_sum,Polynomial.sum_def,Finset.mul_sum]
    simp only [mul_assoc]
  rw [funext he]
  exact Prefix.sum _ fun i _ => (Prefix.const (hp i)).mul (hu.pow i)

theorem Prefix.eval (hu : Prefix S D n u) (hv : Prefix S D n v) (a : ℂ) (p : Biv)
    (hp : ∀ i j, a * inc ((p.coeff i).coeff j) ∈ S) :
    Prefix S D n (fun z => a * place (u z) (v z) p) := by
  have he (z) : a * place (u z) (v z) p =
      ∑ i ∈ p.support, (a * (p.coeff i).eval₂ inc (u z)) * (v z)^i := by
    change a * p.eval₂ _ _ = _
    rw [Polynomial.eval₂_eq_sum,Polynomial.sum_def,Finset.mul_sum]
    simp only [mul_assoc,Polynomial.coe_eval₂RingHom]
  rw [funext he]
  exact Prefix.sum _ fun i _ => (polynomial hu a _ (hp i)).mul (hv.pow i)

def constants (p : Biv) : Finset K := insert 0
  (p.support.biUnion (fun i => (p.coeff i).support.image (p.coeff i).coeff))

theorem coeff_mem (p : Biv) (i j : ℕ) : (p.coeff i).coeff j ∈ constants p := by
  classical
  by_cases hi : i ∈ p.support
  · by_cases hj : j ∈ (p.coeff i).support
    · exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_image_of_mem _ hj⟩)
    rw [Polynomial.notMem_support_iff.mp hj]
    exact Finset.mem_insert_self _ _
  rw [Polynomial.notMem_support_iff.mp hi,Polynomial.coeff_zero]
  exact Finset.mem_insert_self _ _

theorem clear_equation (b : K) (p q : Biv) :
    ∃ (L : FieldOfConstants) (N : ℕ), NumberField L ∧ 0 < N ∧ (N:ℂ)*inc b ∈ integers L ∧
      (∀ i j, (N:ℂ) * inc ((p.coeff i).coeff j) ∈ integers L) ∧
      (∀ i j, (N:ℂ) * inc ((q.coeff i).coeff j) ∈ integers L) := by
  classical
  let T := insert b (constants p ∪ constants q)
  obtain ⟨L,N,hL,hN,h⟩ := finite_constants (T.image inc) (fun a ha => by
    obtain ⟨v,_,rfl⟩ := Finset.mem_image.mp ha
    exact mem_algebraicClosure_iff.mp v.property)
  have ht {v : K} (hv : v ∈ T) := h _ (Finset.mem_image_of_mem inc hv)
  exact ⟨L,N,hL,hN,ht (Finset.mem_insert_self ..),
    fun i j => ht (Finset.mem_insert_of_mem (Finset.mem_union_left _ (coeff_mem p i j))),
    fun i j => ht (Finset.mem_insert_of_mem (Finset.mem_union_right _ (coeff_mem q i j)))⟩

end
end ZilberPink.FrameTaylor
