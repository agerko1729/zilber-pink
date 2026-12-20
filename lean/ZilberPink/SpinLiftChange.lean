import ZilberPink.SpinSquareTwist
import ZilberPink.ChosenQuotient

/-!
# Rational changes of coordinates in the spin representation
-/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Coordinates Set Function
noncomputable section

variable {r s : ℕ}

def changeOfMatrix (A : Square r ℚ) (h : A.det ≠ 0) : RationalChange r where
  l := A.map (algebraMap ℚ ℂ)
  v := A⁻¹.map (algebraMap ℚ ℂ)
  lv := by rw [←Matrix.map_mul,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h)];simp
  vl := by rw [←Matrix.map_mul,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h)];simp
  l_rat i j := ⟨_,rfl⟩
  v_rat i j := ⟨_,rfl⟩

private theorem map_entries {R : Type} [CommRing R] (f : R →+* ℂ)
    {F : Mat r → Mat s} {H : Square r R → Square s R}
    (hm : ∀ A, F (A.map f) = (H A).map f) {A : Mat r}
    (hA : ∀ i j, ∃ x : R, f x = A i j) (i j : Fin s) : ∃ x : R, f x = F A i j := by
  choose B hB using hA
  let C : Square r R := B
  have he : C.map f = A := Matrix.ext hB
  rw [←he,hm]
  exact ⟨_,rfl⟩

private def mapChange (F : Mat r → Mat s) (H : Square r ℚ → Square s ℚ)
    (ho : F 1 = 1) (hf : ∀ A B, F (A*B) = F A * F B)
    (hm : ∀ A, F (A.map (algebraMap ℚ ℂ)) = (H A).map (algebraMap ℚ ℂ)) :
    RationalChange r →* RationalChange s where
  toFun e :=
    { l := F e.l, v := F e.v
      lv := by rw [←hf,e.lv,ho]
      vl := by rw [←hf,e.vl,ho]
      l_rat := map_entries _ hm e.l_rat
      v_rat := map_entries _ hm e.v_rat }
  map_one' := RationalChange.eq_of_left_eq ho
  map_mul' a b := RationalChange.eq_of_left_eq (hf a.l b.l)

theorem twist_map {R : Type} [CommRing R] (f : R →+* ℂ) (A : Square 3 R) :
    twist (A.map f) = (twist A).map f := by
  have hd : (A.map f).det = f A.det := (f.map_det A).symm
  ext i j
  simp [twist,hd]

def squareChange : RationalChange 2 →* RationalChange 3 :=
  mapChange sym sym sym_one sym_mul (sym_map _)

def twistChange : RationalChange 3 →* RationalChange 3 :=
  mapChange twist twist twist_one twist_mul (twist_map _)

theorem square_integral {g : RationalChange 2} (h : g.integral) : (squareChange g).integral :=
  ⟨map_entries _ (sym_map (Int.castRingHom ℂ)) h.1,map_entries _ (sym_map (Int.castRingHom ℂ)) h.2⟩

theorem twist_integral {g : RationalChange 3} (h : g.integral) : (twistChange g).integral :=
  ⟨map_entries _ (twist_map (Int.castRingHom ℂ)) h.1,map_entries _ (twist_map (Int.castRingHom ℂ)) h.2⟩

theorem twist_conj (e g : RationalChange 3) :
    twistChange (e*g*e⁻¹) = e*twistChange g*e⁻¹ := by
  apply RationalChange.eq_of_left_eq
  change twist (e.act g.l) = e.l * twist g.l * e.v
  rw [twist,e.det_act,twist,mul_smul_comm,smul_mul_assoc]
  rfl

end
end ZilberPink.Fuchsian.SpinSquare
