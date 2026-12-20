import ZilberPink.CMRepresentatives
import ZilberPink.CMClassCRT

/-!
# A common choice of cusp for two primitive integral matrices

At each prime avoid the two kernels using one of three projective
directions. Two integral shears realize the choices simultaneously.
-/

namespace ZilberPink.Legendre.TriangleCusp

open CM MatrixGroups
noncomputable section

def PrimitiveMatrix (A : MatZ) : Prop := ∀ p : ℕ, p.Prime → ¬ ∀ i j, (p : ℤ) ∣ A i j

theorem exists_primitive {A : MatZ} (hA : 0 < A.det) :
    ∃ B : MatZ, 0 < B.det ∧ PrimitiveMatrix B ∧ frac B = frac A := by
  by_cases h : PrimitiveMatrix A
  · exact ⟨A,hA,h,rfl⟩
  unfold PrimitiveMatrix at h
  push Not at h
  obtain ⟨p,hp,h⟩ := h
  choose b hb using h
  let B : MatZ := b
  have he : A = (p : ℤ) • B := Matrix.ext hb
  have hd : A.det = (p : ℤ)^2 * B.det := by rw [he,Matrix.det_smul,Fintype.card_fin]
  have hB : 0 < B.det := pos_of_mul_pos_right (hd ▸ hA) (sq_nonneg _)
  have hlt : B.det < A.det := by
    have hh : 1 < (p : ℤ)^2 := one_lt_pow₀ (by exact_mod_cast hp.one_lt) (by decide)
    rw [hd]
    simpa using mul_lt_mul_of_pos_right hh hB
  have hf : frac B = frac A := by
    funext z
    have hr (i : Fin 2) : row A z i = (p : ℂ) * row B z i := by
      unfold row
      rw [hb i 0,hb i 1]
      push_cast
      ring
    rw [frac,frac,hr,hr,mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr hp.ne_zero)]
  obtain ⟨C,hC,hp',he'⟩ := exists_primitive hB
  exact ⟨C,hC,hp',he'.trans hf⟩
termination_by A.det.toNat
decreasing_by
  change B.det.toNat < A.det.toNat
  omega

private theorem prescribe (u : (p : ℕ) → ZMod p) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ∃ n : ℤ, ∀ p ∈ S, (n : ZMod p) = u p := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,by simp⟩
  | insert p S hp ih =>
    have h := hS p (Finset.mem_insert_self ..)
    letI : Fact p.Prime := ⟨h⟩
    have h' : ∀ q ∈ S, q.Prime := fun q hq => hS q (Finset.mem_insert_of_mem hq)
    obtain ⟨v,hv⟩ := ih h'
    let D : ℤ := ∏ q ∈ S, (q : ℤ)
    have hd : (D : ZMod p) ≠ 0 := by
      simp only [D,Int.cast_prod,Int.cast_natCast,Finset.prod_ne_zero_iff]
      intro q hq he
      exact hp ((Nat.prime_dvd_prime_iff_eq h (h' q hq)).mp ((ZMod.natCast_eq_zero_iff q p).mp he) ▸ hq)
    obtain ⟨t,ht⟩ := ZMod.intCast_surjective ((u p - (v : ZMod p)) / (D : ZMod p))
    refine ⟨v + t*D,fun q hq => ?_⟩
    rcases Finset.mem_insert.mp hq with rfl | hq
    · rw [Int.cast_add,Int.cast_mul,ht,div_mul_cancel₀ _ hd,add_sub_cancel]
    have he : (D : ZMod q) = 0 := by
      simp only [D,Int.cast_prod,Int.cast_natCast]
      exact Finset.prod_eq_zero hq (ZMod.natCast_self q)
    rw [Int.cast_add,Int.cast_mul,he,mul_zero,add_zero,hv q hq]

private def shear (u v : ℤ) : SL(2,ℤ) := ⟨!![1+u*v,v;u,1],by simp [Matrix.det_fin_two,mul_comm]⟩

private def avoids (A : MatZ) {p : ℕ} (u v : ZMod p) :=
  ¬ ∀ i, (A i 0 : ZMod p) * (1+u*v) + A i 1 * u = 0

private theorem two_directions {A : MatZ} (h : PrimitiveMatrix A) {p : ℕ} (hp : p.Prime) :
    (avoids A (p:=p) 0 0 ∨ avoids A (p:=p) 1 (-1)) ∧
    (avoids A (p:=p) 0 0 ∨ avoids A (p:=p) 1 0) ∧
    (avoids A (p:=p) 1 (-1) ∨ avoids A (p:=p) 1 0) := by
  let f (j : Fin 2) : Fin 2 → ZMod p := fun i => A i j
  have hh : f 0 ≠ 0 ∨ f 1 ≠ 0 := by
    by_contra! ht
    apply h p hp
    intro i j
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    fin_cases j
    · exact congrFun ht.1 i
    exact congrFun ht.2 i
  have h₀ : f 0 ≠ 0 → avoids A (p:=p) 0 0 := fun hn ht => hn (funext fun i => by simpa [f] using ht i)
  have h₁ : f 1 ≠ 0 → avoids A (p:=p) 1 (-1) := fun hn ht => hn (funext fun i => by simpa [f] using ht i)
  have h₂ : f 0 + f 1 ≠ 0 → avoids A (p:=p) 1 0 := fun hn ht => hn (funext fun i => by simpa [f] using ht i)
  by_cases ha : f 0 = 0
  · have hb := hh.resolve_left (not_not.mpr ha)
    exact ⟨Or.inr (h₁ hb),Or.inr (h₂ (by simpa [ha] using hb)),Or.inl (h₁ hb)⟩
  by_cases hb : f 1 = 0
  · exact ⟨Or.inl (h₀ ha),Or.inl (h₀ ha),Or.inr (h₂ (by simpa [hb] using ha))⟩
  exact ⟨Or.inl (h₀ ha),Or.inl (h₀ ha),Or.inl (h₁ hb)⟩

private theorem exists_residues {A B : MatZ} (ha : PrimitiveMatrix A) (hb : PrimitiveMatrix B) (p : ℕ) :
    ∃ u v : ZMod p, p.Prime → avoids A u v ∧ avoids B u v := by
  by_cases hp : p.Prime
  swap
  · exact ⟨0,0,fun h => (hp h).elim⟩
  obtain ⟨ha₁,ha₂,ha₃⟩ := two_directions ha hp
  obtain ⟨hb₁,hb₂,hb₃⟩ := two_directions hb hp
  by_cases h₁ : avoids A (p:=p) 0 0 ∧ avoids B (p:=p) 0 0
  · exact ⟨0,0,fun _ => h₁⟩
  by_cases h₂ : avoids A (p:=p) 1 (-1) ∧ avoids B (p:=p) 1 (-1)
  · exact ⟨1,-1,fun _ => h₂⟩
  exact ⟨1,0,fun _ => by tauto⟩

def CleanColumn (A : MatZ) := ∀ p : ℕ, p.Prime → ¬ ∀ i, (p : ℤ) ∣ A i 0

theorem exists_clean_columns {A B : MatZ} (ha : PrimitiveMatrix A) (hb : PrimitiveMatrix B)
    (hA : 0 < A.det) (hB : 0 < B.det) :
    ∃ g : SL(2,ℤ), CleanColumn (A * (g : MatZ)) ∧ CleanColumn (B * (g : MatZ)) := by
  choose u v huv using exists_residues ha hb
  let N := A.det.toNat + B.det.toNat
  let S := (Finset.range (N+1)).filter Nat.Prime
  have hS : ∀ p ∈ S, p.Prime := fun _ hp => (Finset.mem_filter.mp hp).2
  obtain ⟨s,hs⟩ := prescribe u S hS
  obtain ⟨t,ht⟩ := prescribe v S hS
  let g := shear s t
  have h (C : MatZ) (hc : 0 < C.det) (hl : C.det.toNat ≤ N)
      (he : ∀ p, p.Prime → avoids C (u p) (v p)) : CleanColumn (C * (g : MatZ)) := by
    intro p hp hd
    let M := C * (g : MatZ)
    have hh : (p : ℤ) ∣ M.det := by
      rw [Matrix.det_fin_two]
      exact dvd_sub (dvd_mul_of_dvd_left (hd 0) _) (dvd_mul_of_dvd_right (hd 1) _)
    rw [show M.det = C.det by rw [show M = C * (g : MatZ) from rfl,Matrix.det_mul,g.property,mul_one]] at hh
    have hh' := Int.le_of_dvd hc hh
    have hm : p ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hp⟩
    apply he p hp
    intro i
    have hz := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hd i)
    simpa [Matrix.mul_apply,Fin.sum_univ_two,g,shear,hs p hm,ht p hm] using hz
  exact ⟨g,h A hA (Nat.le_add_right ..) (fun p hp => (huv p hp).1),
    h B hB (Nat.le_add_left ..) (fun p hp => (huv p hp).2)⟩

end
end ZilberPink.Legendre.TriangleCusp
