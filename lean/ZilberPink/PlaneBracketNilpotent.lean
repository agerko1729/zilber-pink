import ZilberPink.PlaneVariationTensor
import ZilberPink.HodgeResidueMap

/-! Invariance of a bilinear operation under the nilpotent and finite order parts of monodromy. -/

namespace ZilberPink.Coordinates.PlaneVariation.Operation

open Matrix NormedSpace HodgeMinors HodgeMinors.Residue LogPolynomial
noncomputable section

variable {d : ℕ} {A B T : Mat d} {J : Operation d}

def Preserves (J : Operation d) (A : Mat d) : Prop := ∀ v, J (A.mulVec v) * A = A * J v

theorem Preserves.mul (ha : J.Preserves A) (hb : J.Preserves B) : J.Preserves (A * B) := by
  intro v
  rw [← mulVec_mulVec,← mul_assoc,ha,mul_assoc,hb,mul_assoc]

theorem Preserves.inv (ha : J.Preserves A) (hn : A.det ≠ 0) : J.Preserves A⁻¹ := by
  intro v
  have hu := isUnit_iff_ne_zero.mpr hn
  have h := congrArg (fun M : Mat d => A⁻¹ * M * A⁻¹) (ha (A⁻¹.mulVec v))
  simpa only [mulVec_mulVec,mul_nonsing_inv _ hu,one_mulVec,mul_assoc,
    nonsing_inv_mul_cancel_left _ _ hu,mul_one] using h.symm

theorem Preserves.pow (ha : J.Preserves A) (n : ℕ) : J.Preserves (A^n) := by
  induction n with
  | zero => simp [Preserves]
  | succ n ih => rw [pow_succ]; exact ih.mul ha

theorem Preserves.drop (ha : J.Preserves A) (hn : A.det ≠ 0) (B : Mat d) (v : Vec d) :
    J.transform (B*A) v = J.transform B v := by
  have he (u : Vec d) : A * J (A⁻¹.mulVec u) * A⁻¹ = J u := by
    rw [← ha,mulVec_mulVec,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hn),one_mulVec,
      mul_assoc,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hn),mul_one]
  rw [transform,transform,Matrix.mul_inv_rev,← mulVec_mulVec,← mul_assoc,mul_assoc B,mul_assoc B,he]

private theorem poly_eq {f g : ℂ → ℂ}
    (hf : Form (fun _ z => f z)) (hg : Form (fun _ z => g z))
    (he : ∀ n : ℕ, f n = g n) (z : ℂ) : f z = g z := by
  obtain ⟨p,hp⟩ := hf
  obtain ⟨q,hq⟩ := hg
  let e := (Pi.evalRingHom (fun _ : ℂ => ℂ) 0).comp coefficients.subtype
  have h (u : ℂ) : (p.map e - q.map e).eval u = f u - g u := by
    rw [Polynomial.eval_sub,Polynomial.eval_map,Polynomial.eval_map]
    exact congrArg₂ (· - ·) (hp 0 u) (hq 0 u)
  have h₀ : p.map e - q.map e = 0 := by
    by_contra hn
    apply Set.infinite_range_of_injective (Nat.cast_injective : Function.Injective (fun n : ℕ => (n:ℂ)))
    apply (Polynomial.finite_setOf_isRoot hn).subset
    rintro _ ⟨n,rfl⟩
    simp only [Set.mem_setOf_eq,Polynomial.IsRoot,h,he,sub_self]
  exact sub_eq_zero.mp ((h z).symm.trans (by rw [h₀,Polynomial.eval_zero]))

theorem Preserves.nilphase (h : J.Preserves T) (D : HodgeMinors.Residue.Data T) (z : ℂ) :
    J.Preserves (phase D.N z) := by
  intro v
  have hv (u : Vec d) : u = ∑ i, u i • Pi.single i (1:ℂ) := by ext j; simp [Finset.sum_apply,Pi.single_apply]
  have hb (i j) : Form (fun _ t => (J ((phase D.N t).mulVec v)) i j) := by
    have he (t : ℂ) : (J ((phase D.N t).mulVec v)) i j =
        ∑ k, ((phase D.N t).mulVec v) k * J (Pi.single k 1) i j := by
      conv_lhs => rw [hv ((phase D.N t).mulVec v)]
      simp only [map_sum,map_smul,Matrix.sum_apply,Matrix.smul_apply,smul_eq_mul]
    simp_rw [he]
    exact Form.sum Finset.univ fun k =>
      (Form.sum Finset.univ fun l => (Frame.exp_nilpotent D.nilp k l).mul (Form.const (v l))).mul (Form.const _)
  ext i j
  refine poly_eq (f := fun t => (J ((phase D.N t).mulVec v) * phase D.N t) i j)
    (g := fun t => (phase D.N t * J v) i j) ?_ ?_ ?_ z
  · exact Form.sum Finset.univ fun k => (hb i k).mul (Frame.exp_nilpotent D.nilp k j)
  · exact Form.sum Finset.univ fun k => (Frame.exp_nilpotent D.nilp i k).mul (Form.const _)
  intro n
  simp only [phase,Nat.cast_smul_eq_nsmul ℂ,Matrix.exp_nsmul,D.pow_exp]
  rw [(h.pow D.m).pow n]

theorem Preserves.cyclic (h : J.Preserves T) (D : HodgeMinors.Residue.Data T) : J.Preserves D.S :=
  h.mul (h.nilphase D _)

end
end ZilberPink.Coordinates.PlaneVariation.Operation
