import ZilberPink.SpinGraphEnd
import ZilberPink.SpinGraphShape

/-!
# Rational embedding of the ternary space into traceless endomorphisms
-/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Coordinates Set Function
noncomputable section

def pencilMap : Matrix (Fin (2*2)) (Fin 3) ℂ := fun i j =>
  EndHodge.pack (pencil (Pi.single j 1)) i

theorem pencilMap_apply (v : Vec 3) : pencilMap.mulVec v = EndHodge.pack (pencil v) := by
  funext k
  obtain ⟨i,j,rfl⟩ := EndHodge.exists_index (r:=2) k
  simp only [mulVec,dotProduct,Fin.sum_univ_three,pencilMap,EndHodge.pack_index]
  fin_cases i <;> fin_cases j <;> simp [pencil]

theorem pencilMap_map (σ : ℂ ≃+* ℂ) : pencilMap.map σ = pencilMap := by
  ext k l
  obtain ⟨i,j,rfl⟩ := EndHodge.exists_index (r:=2) k
  simp only [Matrix.map_apply,pencilMap,EndHodge.pack_index]
  fin_cases i <;> fin_cases j <;> fin_cases l <;> simp [pencil]

theorem pencilMap_star (v : Vec 3) : star (pencilMap.mulVec v) = pencilMap.mulVec (star v) := by
  simp only [pencilMap_apply]
  funext k
  obtain ⟨i,j,rfl⟩ := EndHodge.exists_index (r:=2) k
  simp only [Pi.star_apply,EndHodge.pack_index]
  fin_cases i <;> fin_cases j <;> simp [pencil]

theorem pencilMap_injective : Injective pencilMap.mulVec := by
  intro u v he
  simp only [pencilMap_apply] at he
  have hh := congrArg (EndHodge.unpack (r:=2)) he
  simp only [EndHodge.unpack_pack] at hh
  funext k
  fin_cases k
  · exact congrFun (congrFun hh 0) 1
  · exact congrFun (congrFun hh 1) 1
  exact neg_inj.mp (congrFun (congrFun hh 1) 0)

variable {Q : Square 3 ℚ} {a : Fin 3 → ℤ} {B : Mat 3} {τ : ℂ} {v : Vec 3}

theorem SplitForm.incidence (h : SplitForm Q)
    (hv : pairing Q (axis τ) v = 0) (hu : pairing Q v (axis τ) = 0) :
    incidence τ v = 0 := by
  obtain ⟨c,hc,he⟩ := h
  have ha : pairing Q (axis τ + v) (axis τ + v) = pairing Q (axis τ) (axis τ) + pairing Q v v := by
    rw [pairing_eq_dotProduct,mulVec_add,add_dotProduct,dotProduct_add,dotProduct_add]
    simp only [←pairing_eq_dotProduct,hv,hu,add_zero,zero_add]
  rw [he,he,he,←mul_add] at ha
  have hm := mul_left_cancel₀ hc ha
  simp [quad,axis] at hm
  unfold SpinSquare.incidence
  linear_combination hm

theorem SplitForm.pencil_steps (h : SplitForm Q) (hB : Polarized 0 a Q B)
    (ht : 0 < τ.im) (ha : axis τ ∈ piece a B 1) {p : ℤ} (hp : p ≤ 1)
    (hv : v ∈ piece a B p) :
    pencilMap.mulVec v ∈ step (EndHodge.label UpperCharts.label) (EndHodge.action (UpperCharts.splitting τ)) p := by
  rw [pencilMap_apply]
  refine pencil_step ht hp (fun hg => h.incidence (hB.orthogonal _ _ _ _ ha hv (by omega))
    (hB.orthogonal _ _ _ _ hv ha (by omega))) ?_
  intro he
  obtain ⟨c,hc,hh⟩ := h
  have hm := hB.orthogonal _ _ _ _ hv hv (by omega)
  rw [hh] at hm
  exact (mul_eq_zero.mp hm).resolve_left hc

theorem SplitForm.pencil_piece (h : SplitForm Q) (hB : Polarized 0 a Q B)
    (ht : 0 < τ.im) (ha : axis τ ∈ piece a B 1) {p : ℤ} (hp : p ≤ 1) (hl : -1 ≤ p)
    (hv : v ∈ piece a B p) :
    pencilMap.mulVec v ∈ piece (EndHodge.label UpperCharts.label) (EndHodge.action (UpperCharts.splitting τ)) p := by
  rw [(EndHodge.polarized (UpperCharts.polarized ht)).piece_iff_steps,pencilMap_star]
  exact ⟨h.pencil_steps hB ht ha hp hv,h.pencil_steps hB ht ha (by omega) (hB.realForm _ _ hv)⟩

end
end ZilberPink.Fuchsian.SpinSquare
