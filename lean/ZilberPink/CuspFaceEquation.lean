import ZilberPink.CuspFaceForm
import ZilberPink.CuspGeneralField

/-!
# Algebraic equations for the algebraic zeros of a complex equation
-/

namespace ZilberPink.Legendre.CuspFace

open Filter Set Polynomial AtInfinity
open scoped Topology
noncomputable section

open CuspGeneral

def Algebraic (P : Bivar) : Prop := ∀ i, IsAlgebraic ℚ (coeff P i)

private theorem coeff_map₂ {B : Type} [CommRing B] (f : B →+* ℂ) (S : Polynomial (Polynomial B)) (i : ℕ × ℕ) :
    coeff (S.map (mapRingHom f)) i = f ((S.coeff i.1).coeff i.2) := by
  rw [coeff,coeff_map]
  change ((S.coeff i.1).map f).coeff i.2 = _
  rw [coeff_map]

theorem exists_algebraic {P : Bivar} (hp : P ≠ 0) :
    ∃ Q : Bivar, Q ≠ 0 ∧ Algebraic Q ∧ ∀ x y, IsAlgebraic ℚ x → IsAlgebraic ℚ y → value P x y = 0 → value Q x y = 0 := by
  let u := fun i : terms P => coeff P i.val
  obtain ⟨B,f,v,S,hv,hS⟩ := specialize_coefficients u (fun i => mem_terms.mp i.property) P
  let Q := S.map (mapRingHom f.toRingHom)
  have hQ (i) : coeff Q i = f ((S.coeff i.1).coeff i.2) := coeff_map₂ ..
  have hP (i) : coeff P i = ((S.coeff i.1).coeff i.2:ℂ) := by rw [← hS]; exact coeff_map₂ ..
  have he (i : terms P) : coeff Q i.val = f (v i) := by
    rw [hQ,show (S.coeff i.val.1).coeff i.val.2 = v i from Subtype.ext ((hP _).symm.trans (hv i).1.symm)]
  refine ⟨Q,?_,?_,?_⟩
  · obtain ⟨i,hi⟩ := nonempty_terms hp
    intro hz
    exact (hv ⟨i,hi⟩).2.1 (by rw [← he,hz]; simp [coeff])
  · intro i
    by_cases hi : i ∈ terms P
    · rw [show coeff Q i = f (v ⟨i,hi⟩) from he ⟨i,hi⟩]
      exact (hv _).2.2
    have hz := not_ne_iff.mp (mt mem_terms.mpr hi)
    rw [hQ,show (S.coeff i.1).coeff i.2 = 0 from Subtype.ext ((hP i).symm.trans hz),map_zero]
    exact isAlgebraic_zero
  intro x y hx hy h
  let X := algebraMap CuspGeneral.K B ⟨x,mem_algebraicClosure_iff.mpr hx⟩
  let Y := algebraMap CuspGeneral.K B ⟨y,mem_algebraicClosure_iff.mpr hy⟩
  let T := S.eval₂ (evalRingHom Y) X
  have ht (g : B →ₐ[CuspGeneral.K] ℂ) : g T = value (S.map (mapRingHom g.toRingHom)) x y := by
    change g.toRingHom _ = _
    rw [show T = S.eval₂ (evalRingHom Y) X from rfl,map_value]
    change value _ (g X) (g Y) = _
    simp only [X,Y,AlgHom.commutes]
    rfl
  have hh : T = 0 := Subtype.ext ((ht B.val).trans (by rwa [hS]))
  exact (ht f).symm.trans (hh ▸ map_zero f)

end
end ZilberPink.Legendre.CuspFace
