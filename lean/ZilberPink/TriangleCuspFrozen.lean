import ZilberPink.TriangleCuspRelation

/-!
# One constant coordinate in a modular triple

For a denominator larger than the width, a nonzero polynomial in
the constant coordinate must vanish. Only finitely many constants
can occur this way.
-/

namespace ZilberPink.Legendre.TriangleCusp

open CM Coordinates Set Filter
open scoped Topology
noncomputable section

def freeze (c : ℂ) (v : Vec 3) : Vec 3 := ![v 0,v 1,c]

private def frozenWeight (S : Sheet) (i : Index) := S.n*i 0+i 1

private theorem frozen_limit (S T : Sheet) (c : ℂ) (i : Index) :
    Tendsto (fun z => q z ^ frozenWeight S i *
      ∏ j, freeze c (triple S.arg T.arg (ray S.n (-S.a) z)) j ^ i j) cusp (𝓝 (c^i 2)) := by
  have h₀ := (ray_limit S.pos (-S.a)).pow (i 0)
  have h₁ := (ray_limit Nat.zero_lt_one 0).pow (i 1)
  have hp : phase (-S.a) = 1 := by simpa only [Int.cast_neg] using phase_int (-S.a)
  have hh := (h₀.mul h₁).mul_const (c^i 2)
  rw [hp,show phase 0 = 1 by simp [phase],one_pow,one_pow,one_mul,one_mul] at hh
  refine hh.congr' (.of_forall fun z => ?_)
  dsimp only [frozenWeight]
  rw [Fin.prod_univ_three]
  change _ = _ * (Andre.j (ray S.n (-S.a) z)^i 0 * Andre.j (S.arg (ray S.n (-S.a) z))^i 1 * c^i 2)
  have he : S.arg (ray S.n (-S.a) z) = ray 1 0 z := by
    have hn : (S.n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr S.pos.ne'
    simp [ray,Sheet.arg,hn]
  rw [he]
  simp only [pow_add,pow_mul,mul_pow,pow_one]
  ring

theorem finite_frozen_correspondences (P : Pol) (hp : P ≠ 0) :
    ∃ D : Set ℂ, D.Finite ∧ ∀ (A : MatZ) (c : ℂ), 0 < A.det →
      (∀ v ∈ lifts (frac A) (frac A), MvPolynomial.eval (freeze c v) P = 0) →
      c ∈ D ∨ ∃ N, 0 < N ∧ N ≤ width P ∧ ∀ v ∈ lifts (frac A) (frac A), Correspondence N (v 0) (v 1) := by
  classical
  let F := P.support.powerset.filter (fun E => face P E ≠ 0)
  let D := ⋃ E ∈ F, {z : ℂ | (face P E).eval z = 0}
  have hd : D.Finite := F.finite_toSet.biUnion fun E hE =>
    Polynomial.finite_setOf_isRoot (Finset.mem_filter.mp hE).2
  refine ⟨D,hd,fun A c hA hP => ?_⟩
  obtain ⟨S,T,he⟩ := exists_common_cusp hA hA
  rw [he] at hP ⊢
  by_cases hs : S.n ≤ width P
  · refine Or.inr ⟨S.n,S.pos,hs,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    exact sheet_correspondence S hz
  have hz : ∀ᶠ z in cusp, MvPolynomial.eval (freeze c (triple S.arg T.arg (ray S.n (-S.a) z))) P = 0 := by
    filter_upwards [(ray_tendsto S.pos (-S.a)).eventually cusp_pos] with z hz
    exact hP _ ⟨_,hz,rfl⟩
  obtain ⟨E,he,hn,hw,hr⟩ := any_leading_face (frozen_limit S T c) hp hz
  have hu (i : Index) (hi : i ∈ E) : frozenWeight S i / S.n = i 0 := by
    have hh : 2 * max (i 1) (i 2) ≤ width P := Finset.le_sup (f:=fun i : Index => 2 * max (i 1) (i 2)) (he hi)
    rw [frozenWeight,Nat.mul_add_div S.pos,Nat.div_eq_of_lt (show i 1 < S.n by omega),add_zero]
  have hh : face P E ≠ 0 := by
    refine face_ne_zero he hn fun i hi j hj hn ht => hn ?_
    have h₀ : i 0 = j 0 := by rw [← hu i hi,← hu j hj,hw i hi j hj]
    have h₁ : i 1 = j 1 := by simpa only [frozenWeight,h₀,add_right_inj] using hw i hi j hj
    ext a
    fin_cases a
    · exact h₀
    · exact h₁
    exact ht
  exact Or.inl (mem_iUnion₂.mpr ⟨E,Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr he,hh⟩,hr⟩)

end
end ZilberPink.Legendre.TriangleCusp
