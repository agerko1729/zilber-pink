import ZilberPink.DetectorWeight
import ZilberPink.RealLieArc

/-!
# Finite tensor orbits under nilpotent flows

A nilpotent exponential is polynomial in its complex parameter.
If the nonnegative integral powers of its value at one move a
tensor through a finite set, the entire complex flow fixes it.
-/

namespace ZilberPink.Coordinates.Tensor

open Set NormedSpace
open scoped Matrix.Norms.Frobenius

variable {r m k : ℕ}

private def Poly (f : ℂ → ℂ) : Prop := ∃ p : Polynomial ℂ, ∀ z, p.eval z = f z

private theorem Poly.const (a : ℂ) : Poly (fun _ => a) := ⟨Polynomial.C a, fun _ => Polynomial.eval_C⟩

private theorem Poly.mul {f g : ℂ → ℂ} (hf : Poly f) (hg : Poly g) : Poly (fun z => f z * g z) := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  exact ⟨p*q, fun z => by rw [Polynomial.eval_mul,hp,hq]⟩

private theorem Poly.prod {ι : Type*} [Fintype ι] {f : ι → ℂ → ℂ} (h : ∀ i, Poly (f i)) :
    Poly (fun z => ∏ i, f i z) := by
  choose p hp using h
  exact ⟨∏ i, p i,fun z => by simp_rw [Polynomial.eval_prod,hp]⟩

private theorem Poly.sum {ι : Type*} (S : Finset ι) {f : ι → ℂ → ℂ} (h : ∀ i, Poly (f i)) :
    Poly (fun z => ∑ i ∈ S, f i z) := by
  choose p hp using h
  exact ⟨∑ i ∈ S, p i,fun z => by simp_rw [Polynomial.eval_finsetSum,hp]⟩

private theorem Poly.constant_of_finite {f : ℂ → ℂ} (hf : Poly f)
    (h : (range (fun n : ℕ => f n)).Finite) (z : ℂ) : f z = f 0 := by
  obtain ⟨p,hp⟩ := hf
  have he : ∃ c, p = Polynomial.C c := by
    by_contra! hn
    have h' := h.biUnion fun c _ => Polynomial.finite_setOf_isRoot (sub_ne_zero.mpr (hn c))
    apply infinite_range_of_injective (Nat.cast_injective : Function.Injective (fun n : ℕ => (n : ℂ)))
    apply h'.subset
    rintro _ ⟨n,rfl⟩
    exact mem_iUnion₂.mpr ⟨f n,mem_range_self n,by simp [Polynomial.IsRoot,hp]⟩
  obtain ⟨c,rfl⟩ := he
  simp only [← hp,Polynomial.eval_C]

private theorem exp_poly {N : Mat r} (h : IsNilpotent N) (i j : Fin r) :
    Poly (fun z : ℂ => exp (z • N) i j) := by
  obtain ⟨n,hn⟩ := h
  have he (z : ℂ) : exp (z • N) = ∑ t ∈ Finset.range n, (t.factorial : ℂ)⁻¹ • (z ^ t • N ^ t) := by
    rw [exp_eq_tsum ℂ]
    simp only [smul_pow]
    apply tsum_eq_sum
    intro t ht
    rw [pow_eq_zero_of_le (le_of_not_gt (mt Finset.mem_range.mpr ht)) hn,smul_zero,smul_zero]
  simp_rw [he,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
  refine Poly.sum _ fun t => (Poly.const _).mul (?_ : Poly (fun z : ℂ => z ^ t * (N ^ t) i j))
  exact ⟨Polynomial.X ^ t * Polynomial.C ((N ^ t) i j),fun z => by rw [Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C]⟩

private theorem rho_poly {F : ℂ → Mat r} (h : ∀ i j, Poly (fun z => F z i j)) (s t : Word r m k) :
    Poly (fun z => rho m k (F z) s t) := by
  have hp (i j : Option (Fin r)) : Poly (fun z => pad (F z) i j) := by
    cases i <;> cases j
    · exact Poly.const _
    · exact Poly.const _
    · exact Poly.const _
    · exact h _ _
  unfold rho Plucker.power
  apply Poly.prod
  intro i
  unfold Stack.block
  split
  · exact Poly.prod fun j => hp _ _
  · exact Poly.const _

theorem fixed_exp_of_finite_powers {N : Mat r} (hN : IsNilpotent N) {v : Word r m k → ℂ}
    (hv : (range (fun t : ℕ => (rho m k (exp N ^ t)).mulVec v)).Finite) (z : ℂ) :
    (rho m k (exp (z • N))).mulVec v = v := by
  funext s
  let f := fun x : ℂ => (rho m k (exp (x • N))).mulVec v s
  have hp : Poly f := Poly.sum Finset.univ fun t => (rho_poly (exp_poly hN) s t).mul (Poly.const (v t))
  have he : (range (fun t : ℕ => f t)).Finite := by
    apply (hv.image (fun u => u s)).subset
    rintro _ ⟨t,rfl⟩
    refine ⟨_,mem_range_self t,?_⟩
    simp only [f,Nat.cast_smul_eq_nsmul ℂ,Matrix.exp_nsmul]
  simpa only [f,zero_smul,exp_zero,rho_one,Matrix.one_mulVec] using hp.constant_of_finite he z

end ZilberPink.Coordinates.Tensor
