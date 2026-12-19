import ZilberPink.OCFamily
import ZilberPink.AVEmbedding
import ZilberPink.FlagMatch

/-!
# An algebraic adapted basis for a filtration induced by a rational injection
-/

namespace ZilberPink.Coordinates

open Set MvPolynomial OrbitDescent
noncomputable section

variable {r s : ℕ} (E : IntegralEmbedding r s) (a : Fin r → ℤ) (b : Fin s → ℤ)

private theorem exists_adapted_matrix (B : Mat s) (hd : B.det ≠ 0)
    (hb : ∀ i j, a i < b j → (E.A * B) i j = 0) :
    ∃ F : Mat s, F.det ≠ 0 ∧ (∀ i j, a i < b j → (E.A * F) i j = 0) ∧
      ∀ i j, IsAlgebraic ℚ (F i j) := by
  let M : Matrix (Fin s) (Fin s) (MvPolynomial (Fin s × Fin s) ℂ) := fun i j => X (i,j)
  let L : Matrix (Fin r) (Fin s) (MvPolynomial (Fin s × Fin s) ℂ) := E.A.map C * M
  let U := {p | ∃ i j, a i < b j ∧ L i j = p}
  let T := projected (fun _ : Unit => id) (fun _ => U) (fun _ => M.det)
  let R (x : Fin s × Fin s → ℂ) : Mat s := fun i j => x (i,j)
  have he (x : Fin s × Fin s → ℂ) :
      x ∈ T ↔ (R x).det ≠ 0 ∧ ∀ i j, a i < b j → (E.A * R x) i j = 0 := by
    have hm : (eval x).mapMatrix M = R x := by ext; exact eval_X _
    have hl (i j) : eval x (L i j) = (E.A * R x) i j := by
      change eval x (∑ k, C (E.A i k) * X (k,j)) = _
      simp only [map_sum,map_mul,eval_C,eval_X]
      rfl
    have hh : eval x M.det = (R x).det := by rw [RingHom.map_det,hm]
    constructor
    · rintro ⟨_,y,⟨hy,hne⟩,hyx⟩
      change y = x at hyx
      subst y
      exact ⟨hh ▸ hne,fun i j hij => (hl i j) ▸ hy _ ⟨i,j,hij,rfl⟩⟩
    rintro ⟨hne,hz⟩
    refine ⟨(),x,⟨?_,hh.symm ▸ hne⟩,rfl⟩
    rintro _ ⟨i,j,hij,rfl⟩
    rw [hl,hz i j hij]
  have hs : Stable T := by
    intro σ x hx
    obtain ⟨hn,ht⟩ := (he x).mp hx
    apply (he _).mpr
    have hu : E.A.map σ.toRingHom = E.A := E.rational_A σ.toRingEquiv
    change (σ.toRingHom.mapMatrix (R x)).det ≠ 0 ∧ _
    refine ⟨by rwa [← RingHom.map_det,map_ne_zero],fun i j hij => ?_⟩
    change (E.A * (R x).map σ.toRingHom) i j = 0
    rw [← hu,← Matrix.map_mul,Matrix.map_apply,ht i j hij,map_zero]
  have hn : T.Nonempty := ⟨fun t => B t.1 t.2,(he _).mpr ⟨hd,hb⟩⟩
  obtain ⟨x,hx,hq⟩ := projected_algebraic _ _ _ hs hn
  exact ⟨R x,(he x).mp hx |>.1,(he x).mp hx |>.2,fun i j => hq (i,j)⟩

theorem IntegralEmbedding.exists_algebraic_flag (B : Mat s) (hd : B.det ≠ 0)
    (he : ∀ p, step b B p = E.A.mulVec ⁻¹' step a 1 p) :
    ∃ F : Mat s, F.det ≠ 0 ∧ (∀ i j, IsAlgebraic ℚ (F i j)) ∧ ∀ p, step b F p = step b B p := by
  have hm (v : Vec s) (p : ℤ) : v ∈ step b B p ↔ ∀ i, a i < p → E.A.mulVec v i = 0 := by
    rw [he,mem_preimage,mem_step_iff a 1 (by simp)]
    simp only [inv_one,Matrix.one_mulVec,not_le]
  have hb (i j) (hh : a i < b j) : (E.A * B) i j = 0 :=
    (hm _ _).mp (column_mem_step b B j) i hh
  obtain ⟨F,hF,hc,ha⟩ := exists_adapted_matrix E a b B hd hb
  have hg : flagMatch b B F = 0 := by
    funext ⟨i,j⟩
    change (if b i < b j then (B.adjugate * F) i j else 0) = 0
    by_cases hl : b i < b j
    · rw [if_pos hl]
      have hv : F.col j ∈ step b B (b j) := (hm _ _).mpr fun k => hc k j
      have hz := (mem_step_iff b B (isUnit_iff_ne_zero.mpr hd) _ _).mp hv i hl.not_ge
      change (B⁻¹ * F) i j = 0 at hz
      rw [Matrix.inv_def,Ring.inverse_eq_inv,Matrix.smul_mul,Matrix.smul_apply,smul_eq_mul] at hz
      exact (mul_eq_zero.mp hz).resolve_left (inv_ne_zero hd)
    exact if_neg hl
  exact ⟨F,hF,ha,fun p => ((flagMatch_eq_zero b hd hF).mp hg p).symm⟩

end
end ZilberPink.Coordinates
