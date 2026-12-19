import ZilberPink.EllipticFactorDecomposition
import ZilberPink.FFBlockQuotient

/-!
# Direct sums and reindexing of elliptic factors
-/

namespace ZilberPink.Legendre.Factors.Decomposition

open Coordinates UpperCharts HodgeSum Function
noncomputable section

variable {I K : Type} {r s : ℕ} {a : Fin r → ℤ} {b : Fin s → ℤ} {A : Mat r} {B : Mat s}
    {u : I → ℂ} {v : K → ℂ}

def empty {a : Fin 0 → ℤ} {H : Mat 0} [IsEmpty I] (u : I → ℂ) : Decomposition a H u where
  basis := by simp
  pos := isEmptyElim
  q := isEmptyElim
  compatible := isEmptyElim
  filtration X _ := iff_of_true (by rw [Subsingleton.elim X 0]; exact (parabolicSpace _ _).zero_mem) isEmptyElim

def single [Nonempty I] {x : ℂ} (hx : 0 < x.im) : Decomposition label (splitting x) (fun _ : I => x) where
  basis := (polarized hx).basis
  pos _ := hx
  q _ := MTQuotient.identity 2
  compatible _ := MTQuotient.identity_compatible 1 label _
  filtration T _ := by
    have he : (MTQuotient.identity 2).l T = T := by simp [MTQuotient.identity,MTQuotient.l_apply]
    rw [he]
    exact ⟨fun h _ => h,fun h => h (Classical.choice inferInstance)⟩

def reindex (P : Decomposition a A u) (f : K → I) (hf : Surjective f) (h : ∀ i, v i = u (f i)) :
    Decomposition a A v where
  basis := P.basis
  pos i := by rw [h]; exact P.pos _
  q i := P.q (f i)
  compatible i := by rw [h]; exact P.compatible _
  filtration X hX := by
    rw [P.filtration X hX]
    simp only [h]
    exact ⟨fun he i => he (f i),fun he i => let ⟨j,hj⟩ := hf i; hj ▸ he j⟩

private theorem comp_eq {p : ℕ} (S : MTQuotient s p) (T : MTQuotient r s) (X : Mat r) :
    (S.comp T).l X = S.l (T.l X) := by simp only [MTQuotient.l_apply,MTQuotient.comp,Matrix.mul_assoc]

def plus (P : Decomposition a A u) (Q : Decomposition b B v) :
    Decomposition (Fin.append a b) (block A B) (Sum.elim u v) := by
  let L := projLeft r s
  let R := projRight r s
  have hl : L.Compatible 1 (Fin.append a b) (block A B) a A := by
    intro z _
    rw [torus_block _ _ _ P.basis Q.basis]
    exact project_left _ _
  have hr : R.Compatible 1 (Fin.append a b) (block A B) b B := by
    intro z _
    rw [torus_block _ _ _ P.basis Q.basis]
    exact project_right _ _
  have hd : (block A B).det ≠ 0 := by rw [block_det]; exact mul_ne_zero P.basis Q.basis
  let q := Sum.elim (fun i => (P.q i).comp L) (fun j => (Q.q j).comp R)
  refine ⟨hd,?_,q,?_,?_⟩
  · rintro (i | j)
    · exact P.pos i
    exact Q.pos j
  · rintro (i | j)
    · exact (P.compatible i).comp hl
    exact (Q.compatible j).comp hr
  intro X hX
  have he := eq_block_of_respects (hl.respects_lie hd hX) (hr.respects_lie hd hX)
  have hh : X ∈ parabolicSpace (Fin.append a b) (block A B) ↔
      L.l X ∈ parabolicSpace a A ∧ R.l X ∈ parabolicSpace b B := by
    nth_rw 1 [he]
    exact block_mem_parabolic a b A _ B _
  rw [hh,P.filtration _ (hl.maps_lie hd P.basis hX),Q.filtration _ (hr.maps_lie hd Q.basis hX)]
  simp only [Sum.forall,q,Sum.elim_inl,Sum.elim_inr,comp_eq]

end
end ZilberPink.Legendre.Factors.Decomposition
