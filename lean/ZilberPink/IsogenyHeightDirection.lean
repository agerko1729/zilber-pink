import ZilberPink.IsogenyHeightPlan

/-!
# Recovering the moving part of the grading in a controlled span

Three integral matrices span the traceless matrices on each
nonquadratic class. Intertwining forces the projections of a
joint Lie direction on this class once its primary projection
is known.
-/

namespace ZilberPink.Legendre.IsogenyHeight

open Coordinates CM
noncomputable section
open MatrixGroups UpperCharts Factors
open scoped Classical

variable {I : Type} {u : I → ℂ} {r : ℕ} {a : Fin r → ℤ} {H : Mat r} {b : ℕ}
    (P : Decomposition a H u) {g : I → SL(2,ℤ)} (W : Submodule ℂ (Mat r))

def supported (i : I) : Submodule ℂ (Mat r) where
  carrier := {T | T ∈ P.J ∧ T ∈ W ∧ ∀ j, ¬Related (u j) (u i) → (P.q j).l T = 0}
  zero_mem' := ⟨P.J.zero_mem,W.zero_mem,fun j _ => (P.q j).l.map_zero⟩
  add_mem' h k := ⟨P.J.add_mem h.1 k.1,W.add_mem h.2.1 k.2.1,fun j hj => by
    rw [map_add,h.2.2 j hj,k.2.2 j hj,add_zero]⟩
  smul_mem' c _ h := ⟨P.J.smul_mem c h.1,W.smul_mem c h.2.1,fun j hj => by
    rw [map_smul,h.2.2 j hj,smul_zero]⟩

private theorem traceless_mem (L : Submodule ℂ (Mat 2))
    (h : ∀ U : MatZ, Entries U 1 → (U.map (Int.castRingHom ℂ)).trace = 0 → U.map (Int.castRingHom ℂ) ∈ L)
    (X : Mat 2) (hx : X.trace = 0) : X ∈ L := by
  let f := Int.castRingHom ℂ
  let D : MatZ := !![1,0;0,-1]
  let A : MatZ := !![0,1;0,0]
  let B : MatZ := !![0,0;1,0]
  have hd : D.map f ∈ L := h D (by intro i j; fin_cases i <;> fin_cases j <;> norm_num [D])
    (by norm_num [Matrix.trace,Fin.sum_univ_two,D])
  have ha : A.map f ∈ L := h A (by intro i j; fin_cases i <;> fin_cases j <;> norm_num [A])
    (by norm_num [Matrix.trace,Fin.sum_univ_two,A])
  have hb : B.map f ∈ L := h B (by intro i j; fin_cases i <;> fin_cases j <;> norm_num [B])
    (by norm_num [Matrix.trace,Fin.sum_univ_two,B])
  have he : X = X 0 0 • D.map f + X 0 1 • A.map f + X 1 0 • B.map f := by
    simp [Matrix.trace,Fin.sum_univ_two] at hx
    ext j k
    fin_cases j <;> fin_cases k <;> simp [D,A,B,f,Matrix.smul_apply,Matrix.add_apply]
    linear_combination hx
  rw [he]
  exact L.add_mem (L.add_mem (L.smul_mem _ hd) (L.smul_mem _ ha)) (L.smul_mem _ hb)

theorem trace_grade (i : I) : ((P.q i).l (grade 1 a H)).trace = 0 := by
  rw [(P.compatible i).l_grade,grade,Matrix.trace_mul_comm,← mul_assoc,
    Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr (polarized (P.pos i)).basis),one_mul]
  norm_num [Matrix.trace,Fin.sum_univ_two,label]

def Represents (g : I → SL(2,ℤ)) (b : ℕ) : Prop :=
  ∀ T ∈ P.J, (∀ j l m, Entry ((modularChange (g j)).act ((P.q j).l T) l m) b) → T ∈ W

theorem class_grade [Finite I] {i : I} (hi : ¬QuadraticSlope (u i)) (he : primary u i = i)
    (hb : 1 ≤ b) (hg : Plans P g b) (hw : Represents P W g b) :
    ∃ X ∈ P.J, X ∈ W ∧ ∀ j, (P.q j).l X = if primary u j = i then (P.q j).l (grade 1 a H) else 0 := by
  let L := (supported P W i).map (P.q i).l
  have hh : (P.q i).l (grade 1 a H) ∈ L := by
    apply traceless_mem L _ _ (trace_grade P i)
    intro U hU hT
    obtain ⟨T,ht,hq,hs⟩ := P.isolate_traceless hi _ hT
    refine ⟨T,⟨ht,hw T ht ?_,hs⟩,hq⟩
    intro j l m
    by_cases hj : Related (u j) (u i)
    · apply (hg j).2 (P.related_active hi hj) T ht U hU _ l m
      rw [primary_eq u hj,he,hq]
    rw [hs j hj,RationalChange.act,mul_zero,zero_mul,Matrix.zero_apply]
    exact Entry.zero hb
  obtain ⟨X,⟨hx,hW,hs⟩,hq⟩ := hh
  refine ⟨X,hx,hW,fun j => ?_⟩
  split_ifs with h
  · have hj := primary_related u j
    rw [h] at hj
    obtain ⟨e,hm⟩ := hj
    have h₁ := P.lie_intertwines hm hx
    have h₂ := P.lie_intertwines hm (grade_mem_lie 1 a H P.basis)
    rw [hq,← h₂] at h₁
    simpa only [← mul_assoc,e.vl,one_mul] using congrArg (e.v * ·) h₁
  exact hs j (fun h' => h ((primary_eq u h').trans he))

end
end ZilberPink.Legendre.IsogenyHeight
