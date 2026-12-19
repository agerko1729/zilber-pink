import ZilberPink.GramRadiusAnchor
import ZilberPink.GramRadiusField

namespace ZilberPink.GramRadius

open Set Function Filter
open scoped Topology
noncomputable section

open Matrix Energy Energy.Hermitian GramLeak GramVolume GramField
variable {Ω G : Type} [TopologicalSpace Ω] [Group G] {C : FlatCover G Ω}
    {r : ℕ} {ρ : G →* Equiv.Perm (Fin r)} (H : FlatMetric C (rep ρ))

/-- At an invariant test matrix, the scalar observable is
independent of the lift of a base point. -/
theorem potential_eq {Z : Frame (Fin r)} (hZ : Parallel ρ Z) {x y : Ω} (h : C.proj x = C.proj y) :
    potential H (metric Z) x = potential H (metric Z) y := by
  obtain ⟨a,rfl⟩ := C.transitive x y h
  let F := (rep ρ) a
  have hu : Fᴴ * F = 1 := by change ((ρ a)⁻¹.permMatrix ℂ)ᴴ*(ρ a)⁻¹.permMatrix ℂ=1;simp [← permMatrix_mul]
  have hv : F * Fᴴ = 1 := by change (ρ a)⁻¹.permMatrix ℂ*((ρ a)⁻¹.permMatrix ℂ)ᴴ=1;simp [← permMatrix_mul]
  have hz := (parallel_dual Z hZ a).eq
  rw [gram_dual] at hz
  change F * metric Z = metric Z * F at hz
  have ht : Fᴴ * (H.value x+metric Z) * F = H.value (C.deck a x)+metric Z := by
    rw [mul_add,add_mul,mul_assoc Fᴴ (metric Z),← hz,← mul_assoc Fᴴ F,hu,one_mul,H.equivariant]
  unfold potential logdet
  rw [← ht,det_mul_comm,← mul_assoc,hv,one_mul]

end
end ZilberPink.GramRadius
