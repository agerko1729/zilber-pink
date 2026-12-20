import ZilberPink.BoundaryFamilyTransport
import ZilberPink.FirstMonodromyComparison

/-!
# A matrix representation from the analytic continuation of a linear system
-/

namespace ZilberPink.Fuchsian.Infinitesimal

open Matrix Coordinates
open scoped Matrix.Norms.Frobenius
noncomputable section

variable {D : Set ℂ} {r : ℕ} {A : ℂ → Mat r} (ha : AnalyticOnNhd ℂ A D) (x : D)
    {L : Mat r} (hd : L.det ≠ 0)

def returnRep : FundamentalGroup D x →* Mat r where
  toFun g := L⁻¹ * (linearTable ha).loops x g L
  map_one' := by rw [map_one,Equiv.Perm.one_apply,nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr hd)]
  map_mul' g h := by
    obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
    change FundamentalGroup.fromPath (.mk γ) = g at hγ
    subst g
    rw [map_mul,Equiv.Perm.mul_apply,(linearTable ha).loops_apply,
      mul_assoc L⁻¹,← BoundaryFamily.move_mul,mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr hd)]

theorem returnRep_loop (γ : Path x x) :
    returnRep ha x hd (.fromPath (.mk γ)) = returnMatrix A γ L := (returnMatrix_eq_transport ha γ L).symm

theorem returnRep_trace (g : FundamentalGroup D x) :
    (returnRep ha x hd g).trace = (returnRep ha x (L := 1) (by simp) g).trace := by
  obtain ⟨γ,hγ⟩ := Path.Homotopic.Quotient.mk_surjective g.toPath
  change FundamentalGroup.fromPath (.mk γ) = g at hγ
  subst g
  have he := BoundaryFamily.move_mul ha γ 1 L
  rw [one_mul] at he
  rw [returnRep_loop,returnRep_loop,returnMatrix_eq_transport ha,returnMatrix_eq_transport ha,he,
    trace_mul_comm,mul_assoc,mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr hd),mul_one,inv_one,one_mul]

end
end ZilberPink.Fuchsian.Infinitesimal
