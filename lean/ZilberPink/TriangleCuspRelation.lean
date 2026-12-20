import ZilberPink.TriangleCuspSlopes
import ZilberPink.CMHeckeValues

/-!
# A finite list of pairwise correspondences on a modular hypersurface

Every modular triple, with all three arguments varying, contained in the
zero set of one nonzero polynomial satisfies a Hecke correspondence from
one finite list on at least one pair of coordinates.
-/

namespace ZilberPink.Legendre.TriangleCusp

open Set CM Coordinates
noncomputable section

def relationMatrix (S T : Sheet) : MatZ := !![S.n,T.a-S.a;0,T.n]

theorem relation_det (S T : Sheet) : (relationMatrix S T).det = (↑(S.n*T.n) : ℤ) := by
  simp [relationMatrix,Matrix.det_fin_two]

theorem relation_frac (S T : Sheet) (z : ℂ) :
    frac (relationMatrix S T) z = (slope S T : ℂ)*z + (shift S T : ℂ) := by
  simp [frac,row,relationMatrix,slope,shift]
  ring

theorem relation_arg (S T : Sheet) (z : ℂ) :
    (slope S T : ℂ)*S.arg z + (shift S T : ℂ) = T.arg z := by
  have hS : (S.n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr S.pos.ne'
  have hT : (T.n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr T.pos.ne'
  unfold slope shift Sheet.arg
  push_cast
  field_simp
  ring

private theorem relative_correspondence (S T s t : Sheet)
    (h : (slope s t,shift s t) = (slope S T,shift S T)) {z : ℂ} (hz : 0 < z.im) :
    Correspondence (s.n*t.n) (Andre.j (S.arg z)) (Andre.j (T.arg z)) := by
  obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
  exact ⟨S.arg z,S.upper hz,rfl,relationMatrix s t,relation_det s t,by
    rw [relation_frac,h₁,h₂,relation_arg]; rfl⟩

theorem sheet_correspondence (S : Sheet) {z : ℂ} (hz : 0 < z.im) :
    Correspondence S.n (Andre.j z) (Andre.j (S.arg z)) := by
  let t : Sheet := ⟨1,0,by decide,by decide,by decide⟩
  have h := relative_correspondence t S t S rfl hz
  simpa [Sheet.arg,t] using h

private def degree (c : ℚ × ℚ) : ℕ :=
  sInf {n | ∃ S T : Sheet, (slope S T,shift S T) = c ∧ S.n*T.n = n}

theorem finite_pair_correspondences (P : Pol) (hp : P ≠ 0) :
    ∃ D : Set ℕ, D.Finite ∧ ∀ A B : MatZ, 0 < A.det → 0 < B.det →
      (∀ v ∈ lifts (frac A) (frac B), MvPolynomial.eval v P = 0) →
      ∃ i j : Fin 3, i ≠ j ∧ ∃ N ∈ D, 0 < N ∧ ∀ v ∈ lifts (frac A) (frac B), Correspondence N (v i) (v j) := by
  obtain ⟨L,hL,h⟩ := finite_relative_sheets P hp
  refine ⟨Iic (width P) ∪ degree '' L,(finite_Iic _).union (hL.image _),fun A B hA hB hP => ?_⟩
  obtain ⟨S,T,he⟩ := exists_common_cusp hA hB
  rw [he] at hP ⊢
  by_cases hs : S.n ≤ width P
  · refine ⟨0,1,by decide,S.n,Or.inl hs,S.pos,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    exact sheet_correspondence S hz
  by_cases ht : T.n ≤ width P
  · refine ⟨0,2,by decide,T.n,Or.inl ht,T.pos,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    exact sheet_correspondence T hz
  let c := (slope S T,shift S T)
  have hc : c ∈ L := h S T (lt_of_not_ge hs) (lt_of_not_ge ht) hP
  have hm : ∃ s t : Sheet, (slope s t,shift s t) = c ∧ s.n*t.n = degree c :=
    Nat.sInf_mem (show {n : ℕ | ∃ s t : Sheet, (slope s t,shift s t) = c ∧ s.n*t.n = n}.Nonempty
      from ⟨_,S,T,rfl,rfl⟩)
  obtain ⟨s,t,hr,hd⟩ := hm
  refine ⟨1,2,by decide,s.n*t.n,Or.inr ⟨c,hc,hd.symm⟩,Nat.mul_pos s.pos t.pos,?_⟩
  rintro _ ⟨z,hz,rfl⟩
  exact relative_correspondence S T s t hr hz

end
end ZilberPink.Legendre.TriangleCusp
