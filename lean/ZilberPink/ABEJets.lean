import ZilberPink.ABETaylor

/-!
# Order filtration of a linear family of holomorphic functions

The order bound at the origin is expressed by growth. The
quotient by this subspace sees only the Taylor polynomial
through the preceding degree.
-/

namespace ZilberPink.Coordinates.Jets

open Asymptotics Filter Module MvPolynomial
open scoped Topology
noncomputable section

variable {d : ℕ} {Q : Type*} [AddCommGroup Q] [Module ℂ Q]

def vanishingGerms (d j : ℕ) : Submodule ℂ (Vec d → ℂ) where
  carrier := {f | f =O[𝓝 0] fun t => ‖t‖^j}
  zero_mem' := isBigO_zero _ _
  add_mem' := fun h h' => h.add h'
  smul_mem' := fun c _ h => h.const_smul_left c

def vanishing (F : Q →ₗ[ℂ] (Vec d → ℂ)) (j : ℕ) : Submodule ℂ Q :=
  (vanishingGerms d j).comap F

theorem mem_vanishing {F : Q →ₗ[ℂ] (Vec d → ℂ)} {j : ℕ} {v : Q} :
    v ∈ vanishing F j ↔ F v =O[𝓝 0] fun t => ‖t‖^j := Iff.rfl

def weight (F : Q →ₗ[ℂ] (Vec d → ℂ)) (n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range n, finrank ℂ (vanishing F (j+1))

theorem vanishing_antitone (F : Q →ₗ[ℂ] (Vec d → ℂ)) : Antitone (vanishing F) := by
  intro i j h v hv
  apply mem_vanishing.mpr
  apply (mem_vanishing.mp hv).trans
  apply IsBigO.of_bound'
  filter_upwards [Metric.ball_mem_nhds (0 : Vec d) zero_lt_one] with t ht
  simp only [norm_pow,norm_norm]
  exact pow_le_pow_of_le_one (norm_nonneg t) (mem_ball_zero_iff.mp ht).le h

theorem finrank_le_add_box [FiniteDimensional ℂ Q] (F : Q →ₗ[ℂ] (Vec d → ℂ))
    (ha : ∀ v, AnalyticAt ℂ (F v) 0) (j : ℕ) :
    finrank ℂ Q ≤ finrank ℂ (vanishing F (j+1)) + (j+1)^d := by
  let W := restrictDegree (Fin d) ℂ j
  let L : W →ₗ[ℂ] (Vec d → ℂ) := LinearMap.pi fun t => (aeval t).toLinearMap.comp W.subtype
  let U := vanishingGerms d (j+1)
  let A := U.mkQ.comp F
  let B := U.mkQ.comp L
  have hr : A.range ≤ B.range := by
    rintro _ ⟨v,rfl⟩
    obtain ⟨q,hq,he⟩ := exists_taylor (ha v) j
    let p : W := ⟨q,restrictTotalDegree_le_restrictDegree _ _ _ ((mem_restrictTotalDegree _ _ _).mpr hq)⟩
    refine ⟨p,?_⟩
    have h : F v - L p ∈ U := he
    rw [← Submodule.ker_mkQ U,LinearMap.mem_ker,map_sub,sub_eq_zero] at h
    exact h.symm
  have hk : A.ker = vanishing F (j+1) := by
    rw [show A = U.mkQ.comp F from rfl,LinearMap.ker_comp,Submodule.ker_mkQ]
    rfl
  have hb : finrank ℂ A.range ≤ (j+1)^d :=
    (Submodule.finrank_mono hr).trans ((LinearMap.finrank_range_le B).trans (finrank_restrictDegree_le d j))
  rw [← hk,← A.finrank_range_add_finrank_ker,add_comm]
  exact Nat.add_le_add_left hb _

end
end ZilberPink.Coordinates.Jets
