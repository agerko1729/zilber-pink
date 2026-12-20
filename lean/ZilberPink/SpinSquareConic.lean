import ZilberPink.SpinSquareTwist
import ZilberPink.RankThreeFlag

/-!
# The highest Hodge line of a polarized split ternary form
-/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Coordinates Set Function
noncomputable section

def SplitForm (Q : Square 3 ℚ) := ∃ c : ℂ, c ≠ 0 ∧ ∀ v, pairing Q v v = c * quad v

def Conic (v : Vec 3) : Prop := quad v = 0 ∧ v 2 ≠ 0 ∧ (v 1 / v 2).im ≠ 0

variable {Q : Square 3 ℚ} {w : ℤ} {a : Fin 3 → ℤ} {B : Mat 3}

theorem SplitForm.high (h : SplitForm Q) (hB : Polarized w a Q B) :
    ∃ j, w < 2*a j ∧ ∀ i, a i ≤ a j := by
  obtain ⟨j,_,hj⟩ := Finset.univ.exists_max_image a Finset.univ_nonempty
  have hm (i) : a i ≤ a j := hj _ (Finset.mem_univ _)
  refine ⟨j,?_,hm⟩
  by_contra! ht
  have he (i) : a i = a j := by
    obtain ⟨l,hl⟩ := hB.exists_complement i
    have := hm i
    have := hm l
    omega
  let v : Vec 3 := ![1,0,0]
  have hv : v ∈ piece a B (a j) := by
    refine ⟨B⁻¹.mulVec v,fun i hi => (hi (he i)).elim,?_⟩
    rw [mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hB.basis),one_mulVec]
  have hn : v ≠ 0 := fun h => one_ne_zero (congrFun h 0 : (1:ℂ) = 0)
  have hu := hB.positive _ _ hv hn
  have hs : star v = v := by funext i;fin_cases i <;> simp [v]
  obtain ⟨c,_,hc⟩ := h
  rw [hs,hc] at hu
  simp [quad,v] at hu

theorem SplitForm.real_null (h : SplitForm Q) {x : Vec 3} (he : star x = x) (hx : quad x = 0) (t : ℂ) :
    pairing Q (t • x) (star (t • x)) = 0 := by
  obtain ⟨c,_,hc⟩ := h
  rw [star_smul,he,pairing_eq_dotProduct,mulVec_smul,smul_dotProduct,dotProduct_smul,
    ←pairing_eq_dotProduct,hc,hx,mul_zero,smul_zero,smul_zero]

theorem SplitForm.conic (h : SplitForm Q) {v : Vec 3} (hq : quad v = 0)
    (hv : pairing Q v (star v) ≠ 0) : Conic v := by
  have hd : v 2 ≠ 0 := by
    intro he
    have hn : v 1 = 0 := by simpa [quad,he] using hq
    let x : Vec 3 := ![1,0,0]
    apply hv
    rw [show v = v 0 • x by funext i;fin_cases i <;> simp [x,he,hn]]
    exact h.real_null (by funext i;fin_cases i <;> simp [x]) (by simp [quad,x]) _
  refine ⟨hq,hd,fun he => hv ?_⟩
  let z := v 1 / v 2
  have hz : star z = z := Complex.conj_eq_iff_im.mpr he
  let x : Vec 3 := ![z^2,z,1]
  have ht : v = v 2 • x := by
    funext i
    fin_cases i
    · change v 0 = v 2 * (v 1 / v 2)^2
      field_simp
      exact sub_eq_zero.mp hq
    · exact (mul_div_cancel₀ _ hd).symm
    simp [x]
  rw [ht]
  exact h.real_null (by funext i;fin_cases i <;> simp [x,hz]) (by simp [quad,x]) _

theorem SplitForm.top (h : SplitForm Q) (hB : Polarized w a Q B) {j : Fin 3}
    (hw : w < 2*a j) (hj : ∀ i, a i ≤ a j) {v : Vec 3} (hv : v ∈ step a B (a j)) (hn : v ≠ 0) :
    Conic v := by
  obtain ⟨u,hu,he⟩ := hv
  have hi : v ∈ piece a B (a j) :=
    ⟨u,fun i h => hu i (fun h' => h (le_antisymm (hj i) h')),he⟩
  have ho := hB.orthogonal _ _ _ _ hi hi (by omega)
  have hp := hB.positive _ _ hi hn
  apply h.conic
  · obtain ⟨c,hc,hh⟩ := h
    rw [hh] at ho
    exact (mul_eq_zero.mp ho).resolve_left hc
  intro he
  simp [he] at hp

end
end ZilberPink.Fuchsian.SpinSquare
