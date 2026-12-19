import ZilberPink.InducedTracePolynomial

/-!
# Induction from a subgroup of finite index preserves pointwise finiteness of traces
-/

namespace ZilberPink.Tannakian

open Arithmetic Polynomial Set Coordinates
noncomputable section

variable {G H K B : Type} [Group G] [Group H] [Field K] [CharZero K] {r s : ℕ}
    (f : H →* G) (hi : f.range.FiniteIndex)
    (ρ : B → G →* Square K s) (σ : B → H →* Square K r) (L : Matrix (Fin s) (Fin r) K)
    (hs : ∀ b, Generates (ρ b) L) (he : ∀ b x, ρ b (f x) * L = L * σ b x)
    (hf : (range fun b => matrixTrace (σ b)).Finite)

include hi hs he hf

theorem annihilator_of_induction (x : G) :
    ∃ p : Polynomial K, p ≠ 0 ∧ ∀ b, aeval (ρ b x) p = 0 := by
  letI := hi
  obtain ⟨F⟩ := exists_cosetFrames f.range
  let m := f.range.index.factorial
  have hm : 0 < m := Nat.factorial_pos _
  have hu (i : Fin F.q) : ∃ u : H, x^m * F.rep i = F.rep i * f u := by
    let a := F.rep i
    have ht : (a⁻¹*x*a)^m ∈ f.range := Subgroup.pow_mem_of_index_ne_zero_of_dvd hi.index_ne_zero _
      (fun _ hn hl => Nat.dvd_factorial hn hl)
    obtain ⟨u,h⟩ := ht
    have ha : SemiconjBy a (a⁻¹*x*a) x := by change a * (a⁻¹*x*a) = _; rw [← mul_assoc,mul_inv_cancel_left]
    exact ⟨u, by rw [h]; exact (ha.pow_right m).eq.symm⟩
  choose u hu using hu
  have h₁ : (Submodule.span K (range fun b => powerTrace 1 (σ b))).FG := by
    rw [show (fun b => powerTrace 1 (σ b)) = (fun b => matrixTrace (σ b)) from
      funext fun b => funext fun g => by simp only [powerTrace,matrixTrace,pow_one]]
    exact Submodule.fg_span hf
  choose p hp hq using fun i => power_annihilator σ zero_lt_one h₁ (u i)
  let q := ∏ i, p i
  have hn : q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hp i
  refine ⟨expand K m q,(expand_ne_zero hm).mpr hn,fun b => ?_⟩
  rw [expand_eq_comp_X_pow,aeval_comp,map_pow,aeval_X]
  refine (hs b).of_cosets f F (σ b) (he b) _ fun i => ?_
  have h (i : Fin F.q) : (ρ b x)^m * (ρ b (F.rep i) * L) = (ρ b (F.rep i) * L) * σ b (u i) := by
    rw [← Matrix.mul_assoc,← map_pow,← map_mul,hu,map_mul,Matrix.mul_assoc,he,Matrix.mul_assoc]
  rw [intertwine_polynomial (h i)]
  obtain ⟨v,hv⟩ := Finset.dvd_prod_of_mem p (Finset.mem_univ i)
  rw [show q = _ from hv,map_mul,hq i b,zero_mul,Matrix.mul_zero]

theorem finite_values_of_induction (x : G) : (range fun b => matrixTrace (ρ b) x).Finite := by
  obtain ⟨p,hp,hu⟩ := annihilator_of_induction f hi ρ σ L hs he hf x
  obtain ⟨T,hT,j,hj⟩ := Scott.finite_similarity (fun b => ρ b x) p hp hu
  haveI := hT
  choose a ha using fun i : range j => i.property
  refine (finite_range (fun i => (ρ (a i) x).trace)).subset ?_
  rintro _ ⟨b,rfl⟩
  let i : range j := ⟨j b,mem_range_self b⟩
  obtain ⟨Q,hQ,hQ'⟩ := hj (a i) b (ha i)
  exact ⟨i,Scott.trace_eq_of_similar hQ hQ'⟩

end
end ZilberPink.Tannakian
