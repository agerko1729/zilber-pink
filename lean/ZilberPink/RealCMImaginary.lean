import ZilberPink.CMDominantGap
import ZilberPink.CMIndexGalois
import ZilberPink.AndreModularBranch

/-!
# A uniform bound on the imaginary part of singular moduli

If a singular modulus is nonreal, either it or its complex conjugate
is nonprincipal. In a reduced quadratic equation the leading
coefficient is then at least two.
-/

namespace ZilberPink.Legendre.RealCM

open CM Filter Set UpperHalfPlane ModularGroup
open scoped Topology
noncomputable section

private theorem half_height {z : ℂ} {n : ℕ} (hz : z ∈ Points n)
    (hn : Delta.J z ≠ Delta.J (principal n)) : 4*z.im ≤ Real.sqrt n := by
  obtain ⟨a,b,c,he⟩ := hz
  by_cases h : a = 1
  · subst a
    obtain ⟨k,hk⟩ := he.exists_principal_shift
    have hi := Delta.modular_J.frac (trans k) he.upper
    rw [frac_trans,hk] at hi
    exact (hn hi.symm).elim
  have ha : (2 : ℝ) ≤ a := by exact_mod_cast (show (2 : ℤ) ≤ a by have := he.pos; omega)
  rw [he.sqrt_eq]
  nlinarith only [ha,he.upper]

theorem imaginary_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ m : ℕ in atTop, ∀ x ∈ exceptional, discIndex x ≤ m →
      (jInvariant x).im ^ 2 ≤ C + 2*‖Andre.j (principal m)‖ := by
  obtain ⟨K,hK,hu,he⟩ := Delta.estimate_domain 768
  refine ⟨2*K+2*K^2,by positivity,?_⟩
  filter_upwards [he] with m he
  let A := Real.exp (Real.pi*Real.sqrt m/2)
  have hh : A^2 ≤ ‖Andre.j (principal m)‖ + K := by
    have ha : A^2 = Real.exp (Real.pi*Real.sqrt m) := by
      rw [pow_two,show A = Real.exp _ from rfl,←Real.exp_add]
      congr 1
      ring
    rw [ha]
    unfold Andre.j
    linarith only [(abs_le.mp he).1]
  have hsmall (x : ℂ) (hx : x ∈ exceptional) (hl : discIndex x ≤ m)
      (hn : jInvariant x ≠ Andre.j (principal (discIndex x))) : ‖jInvariant x‖ ≤ A + K := by
    let z := (Patch.pick x).value x
    have hz : z ∈ Points (discIndex x) := primitivePoints_subset _ (mem_discIndex hx).2
    let t : ℍ := ⟨z,points_upper hz⟩
    obtain ⟨g,hg⟩ := exists_smul_mem_fd t
    let u := g • t
    have hv : Delta.J u + 768 = jInvariant x :=
      (congrArg (fun a => a + 768) (Delta.modular_J.action g t)).trans (Delta.J_patch _ (Patch.covers hx.1 hx.2.1))
    have hp : (u : ℂ) ∈ Points (discIndex x) := by
      rw [show (u : ℂ) = frac g z from (frac_smul g t).symm]
      exact points_frac hz g
    have hd : 4*u.im ≤ Real.sqrt m := (half_height hp
      (fun he => hn (hv.symm.trans (congrArg (fun a => a + 768) he)))).trans (Real.sqrt_le_sqrt (Nat.cast_le.mpr hl))
    rw [←hv]
    apply (hu u hg).trans
    apply add_le_add_left
    apply Real.exp_le_exp.mpr
    nlinarith only [hd,Real.pi_pos]
  intro x hx hl
  by_cases h : (jInvariant x).im = 0
  · rw [h,zero_pow (by decide)]
    positivity
  have hs : ‖jInvariant x‖ ≤ A + K := by
    by_cases hn : jInvariant x = Andre.j (principal (discIndex x))
    swap
    · exact hsmall x hx hl hn
    let σ := starRingAut (R:=ℂ)
    have he : jInvariant (σ x) ≠ Andre.j (principal (discIndex (σ x))) := by
      rw [discIndex_stable hx,←hn,←map_jInvariant]
      intro he
      have hi := congrArg Complex.im he
      change -(jInvariant x).im = (jInvariant x).im at hi
      exact h (by linarith)
    have ht := hsmall _ (exceptional_stable hx σ) (by rwa [discIndex_stable hx]) he
    rw [←map_jInvariant] at ht
    change ‖star (jInvariant x)‖ ≤ _ at ht
    rwa [norm_star] at ht
  have ht := pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_im_le_norm _).trans hs) 2
  rw [sq_abs] at ht
  nlinarith only [hh,ht,sq_nonneg (A - K)]

end
end ZilberPink.Legendre.RealCM
