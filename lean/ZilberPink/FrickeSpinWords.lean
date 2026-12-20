import ZilberPink.FrickeSpinRecursion
import ZilberPink.FrickeSpinOrthogonal

/-!
# Three algebraic traces suffice for a three-dimensional orthogonal representation
-/

namespace ZilberPink.Fuchsian.FrickeSpin

open Coordinates Matrix Set
noncomputable section

private theorem algebraic_trace {c : ℂ} {q : H} (hc : c^2 = 1) (hq : Quaternion.normSq q = 1) :
    IsAlgebraic ℚ (c • spin q).trace ↔ IsAlgebraic ℚ q.re := by
  have ha : IsAlgebraic ℚ c := IsAlgebraic.of_pow (n:=2) (by decide) (hc.symm ▸ isAlgebraic_one)
  have hb : IsAlgebraic ℚ (4:ℂ) := by
    rw [show (4:ℂ) = (1+1)*(1+1) by norm_num]
    exact (isAlgebraic_one.add isAlgebraic_one).mul (isAlgebraic_one.add isAlgebraic_one)
  rw [trace_smul,spin_trace,hq,smul_eq_mul]
  constructor
  · intro h
    apply IsAlgebraic.of_pow (n:=2) (by decide)
    have he : q.re^2 = ((c*(c*(4*q.re^2-1)))+1)*(4:ℂ)⁻¹ := by
      rw [← mul_assoc,← pow_two,hc,one_mul]
      ring
    rw [he]
    exact ((ha.mul h).add isAlgebraic_one).mul hb.inv
  exact fun h => ha.mul ((hb.mul (h.pow 2)).sub isAlgebraic_one)

private theorem lift_mul (c d : ℂ) (q p : H) :
    (c • spin q) * (d • spin p) = (c*d) • spin (q*p) := by
  rw [smul_mul_assoc,mul_smul_comm,smul_smul,spin_mul]

variable {G : Type*} [Group G] (ρ : G →* Mat 3) {a b : G}

private theorem lift_inv {c : ℂ} {q : H} (hc : c^2=1) (hq : Quaternion.normSq q=1) (he : ρ a = c • spin q) :
    ρ a⁻¹ = c • spin (star q) := by
  have hh : ρ a * (c • spin (star q)) = 1 := by
    rw [he,lift_mul,← pow_two,hc,one_smul,Quaternion.self_mul_star,hq,Quaternion.coe_one,spin_one]
  rw [← mul_one (ρ a⁻¹),← hh,← mul_assoc,← map_mul,inv_mul_cancel,map_one,one_mul]

private def Controlled (q p : H) (A : Mat 3) : Prop :=
  ∃ (c : ℂ) (u : H), c^2=1 ∧ Quaternion.normSq u=1 ∧ A=c • spin u ∧ Algebraic q p u

private theorem Controlled.step {q p u : H} {c : ℂ} {A : Mat 3}
    (h : Controlled q p A) (hc : c^2=1) (hu : Quaternion.normSq u=1)
    (hh : ∀ v, Algebraic q p v → Algebraic q p (v*u)) : Controlled q p (A * (c • spin u)) := by
  obtain ⟨d,v,hd,hv,rfl,he⟩ := h
  exact ⟨d*c,v*u,by rw [mul_pow,hd,hc,mul_one],by rw [map_mul,hv,hu,mul_one],lift_mul ..,hh v he⟩

theorem algebraic_words (ha : Lift (ρ a)) (hb : Lift (ρ b))
    (hu : IsAlgebraic ℚ (ρ a).trace) (hv : IsAlgebraic ℚ (ρ b).trace) (hw : IsAlgebraic ℚ (ρ (a*b)).trace)
    {g : G} (hg : g ∈ Subgroup.closure ({a,b} : Set G)) : IsAlgebraic ℚ (ρ g).trace := by
  obtain ⟨c,q,hc,hq,he⟩ := ha
  obtain ⟨d,p,hd,hp,hf⟩ := hb
  rw [he,algebraic_trace hc hq] at hu
  rw [hf,algebraic_trace hd hp] at hv
  rw [map_mul,he,hf,lift_mul,algebraic_trace (by rw [mul_pow,hc,hd,mul_one]) (by rw [map_mul,hq,hp,mul_one])] at hw
  have h₁ (u) (h : Algebraic q p u) := h.first hq hu
  have h₂ (u) (h : Algebraic q p u) := h.second hp hu hv hw
  have ht : Controlled q p (ρ g) := by
    refine Subgroup.closure_induction_right (p:=fun i _ => Controlled q p (ρ i)) ?_ ?_ ?_ hg
    · refine ⟨1,1,by simp,by simp,by simp [spin_one],?_⟩
      simpa only [Algebraic,one_mul,Quaternion.re_one] using And.intro (show IsAlgebraic ℚ (1:ℂ) from isAlgebraic_one) ⟨hu,hv,hw⟩
    · rintro i _ j (rfl|rfl) hi
      · rw [map_mul,he];exact hi.step hc hq h₁
      rw [map_mul,hf];exact hi.step hd hp h₂
    rintro i _ j (rfl|rfl) hi
    · rw [map_mul,lift_inv ρ hc hq he]
      exact hi.step hc (by rw [Quaternion.normSq_star,hq]) fun u h => h.star_step (h₁ u h) hu
    rw [map_mul,lift_inv ρ hd hp hf]
    exact hi.step hd (by rw [Quaternion.normSq_star,hp]) fun u h => h.star_step (h₂ u h) hv
  obtain ⟨c,u,hc,hu,he,h⟩ := ht
  rw [he,algebraic_trace hc hu]
  exact h.1

end
end ZilberPink.Fuchsian.FrickeSpin
