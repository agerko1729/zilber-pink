import ZilberPink.MNDescent
import ZilberPink.ScottIrreducible
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Descending an intertwiner of irreducible rational loop matrices
-/

namespace ZilberPink.Coordinates

noncomputable section

variable {r : ℕ} [NeZero r] {G : Type} [Group G] {ρ : G →* Mat r}

theorem scalar_of_irreducible_commutant (hi : Scott.Irreducible ρ)
    (A : Mat r) (ha : ∀ g, A * ρ g = ρ g * A) : ∃ c : ℂ, A = c • (1 : Mat r) := by
  let L : Module.End ℂ (Vec r) := A.mulVecLin
  obtain ⟨c,hc⟩ := L.exists_eigenvalue
  have ht : L.eigenspace c = ⊤ := by
    refine (hi (L.eigenspace c) ?_).resolve_left hc
    intro g x hx
    have he : A.mulVec x = c • x := Module.End.mem_eigenspace_iff.mp hx
    apply Module.End.mem_eigenspace_iff.mpr
    change A.mulVec ((ρ g).mulVec x) = c • (ρ g).mulVec x
    rw [Matrix.mulVec_mulVec,ha,← Matrix.mulVec_mulVec,he,Matrix.mulVec_smul]
  refine ⟨c,Matrix.ext_iff_mulVec.mpr fun x => ?_⟩
  rw [Matrix.smul_mulVec,Matrix.one_mulVec]
  exact Module.End.mem_eigenspace_iff.mp (show x ∈ L.eigenspace c from ht.ge Submodule.mem_top)

/-- The second family need not be a homomorphism. -/
theorem rational_of_irreducible_intertwiner (hi : Scott.Irreducible ρ) (τ : G → Mat r)
    (hr : ∀ (σ : ℂ ≃+* ℂ) g, (ρ g).map σ = ρ g)
    (hs : ∀ (σ : ℂ ≃+* ℂ) g, (τ g).map σ = τ g)
    {T : Mat r} (hT : T.det ≠ 0) (he : ∀ g, T * ρ g = τ g * T) :
    ∃ e : RationalChange r, ∃ c : ℂ, c ≠ 0 ∧ T = c • e.l := by
  let U : Submodule ℂ (Mat r) :=
    { carrier := {Y | ∀ g, Y * ρ g = τ g * Y}
      zero_mem' := fun g => by rw [zero_mul,mul_zero]
      add_mem' := fun hu hv g => by rw [add_mul,mul_add,hu g,hv g]
      smul_mem' := fun a _ h g => by rw [smul_mul_assoc,mul_smul_comm,h g] }
  have hu (σ : ℂ ≃+* ℂ) Y (hY : Y ∈ U) : Y.map σ ∈ U := by
    intro g
    rw [← hr σ g,← hs σ g,← Matrix.map_mul,← Matrix.map_mul,hY g]
  obtain ⟨e,he'⟩ := exists_rationalChange_of_submodule U hu he hT
  have hv (g : G) : e.v * τ g = ρ g * e.v := by
    calc
      _ = e.v * (τ g * e.l) * e.v := by rw [mul_assoc,mul_assoc,e.lv,mul_one]
      _ = _ := by rw [← he' g,← mul_assoc,e.vl,one_mul]
  obtain ⟨c,hc⟩ := scalar_of_irreducible_commutant hi (e.v * T) (fun g => by
    rw [mul_assoc,he,← mul_assoc,hv,mul_assoc])
  have heq : T = c • e.l := by
    calc
      _ = e.l * (e.v * T) := by rw [← mul_assoc,e.lv,one_mul]
      _ = _ := by rw [hc,mul_smul_comm,mul_one]
  refine ⟨e,c,?_,heq⟩
  intro h
  apply hT
  rw [heq,h,Matrix.det_smul,Fintype.card_fin,zero_pow (NeZero.ne r),zero_mul]

end
end ZilberPink.Coordinates
