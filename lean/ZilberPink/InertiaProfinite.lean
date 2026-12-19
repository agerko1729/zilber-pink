import ZilberPink.InertiaComparison
import ZilberPink.InertiaPower
import Mathlib.Topology.Algebra.ClopenNhdofOne

/-!
# Conjugate cyclic subgroups in finite quotients of the loop group
-/

namespace ZilberPink.RiemannCover.Inertia

open Function Set Filter Polynomial
open scoped Topology
noncomputable section

open PathCover Trace

variable {P : Finset ℂ} {z : punctured P} {b : Place} (σ : baseAut z) {a d : Loops z}
    (ha : Meridian b a) (hd : Meridian (b.conjugate σ.val) d)

include ha hd

theorem finite_conjugate {H : Type} [Group H] [TopologicalSpace H] [DiscreteTopology H]
    [Finite H] (ρ : Completed z →* H) (hρ : Continuous ρ) :
    ∃ (k : ℕ) (v : H), k.Coprime (orderOf (ρ (eta _ d))) ∧
      SemiconjBy v (ρ (eta _ d)^k) (ρ (profiniteAction z σ (eta _ a))) :=
  conjugate_power_of_cosets fun K => fixed_points σ ha hd ρ hρ (H ⧸ K)

theorem mem_closure_conjugates (B : ℕ) (hB : B ≠ 0) :
    profiniteAction z σ (eta _ a) ∈ closure {w : Completed z | ∃ (k : ℕ) (v : Completed z),
      k.Coprime B ∧ w = v * eta _ d ^ k * v⁻¹} := by
  let y := profiniteAction z σ (eta _ a)
  refine mem_closure_iff.mpr fun U ho hy => ?_
  obtain ⟨K,hK⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (ho.preimage (continuous_const.mul continuous_id : Continuous (fun u => y*u)))
    (show y*1 ∈ U from (mul_one y).symm ▸ hy)
  let ρ := QuotientGroup.mk' K.toSubgroup
  haveI : DiscreteTopology (Completed z ⧸ K.toSubgroup) := QuotientGroup.discreteTopology K.isOpen
  haveI : Finite (Completed z ⧸ K.toSubgroup) := inferInstanceAs (Finite (Completed z ⧸ K.toOpenSubgroup.toSubgroup))
  obtain ⟨k,v,hk,hv⟩ := finite_conjugate σ ha hd ρ QuotientGroup.continuous_mk
  obtain ⟨l,hl,hle⟩ := adjust_power hk B hB
  obtain ⟨u,rfl⟩ := QuotientGroup.mk'_surjective K.toSubgroup v
  let w := u * eta _ d ^ l * u⁻¹
  have he : ρ w = ρ y := by
    change ρ u * ρ (eta _ d)^k = ρ y * ρ u at hv
    unfold w
    rw [map_mul,map_mul,map_inv,map_pow,hle,hv,mul_inv_cancel_right]
  refine ⟨w,?_,⟨l,u,hl,rfl⟩⟩
  have h := hK (QuotientGroup.eq.mp he.symm)
  change y * (y⁻¹*w) ∈ U at h
  rwa [mul_inv_cancel_left] at h

theorem class_function_eq {A : Type*} [TopologicalSpace A] [T2Space A] {f : Completed z → A}
    (hc : Continuous f) (he : ∀ u v, f (v*u*v⁻¹) = f u) {B : ℕ} (hB : B ≠ 0)
    (hp : ∀ k : ℕ, k.Coprime B → f (eta _ d ^ k) = f (eta _ d)) :
    f (profiniteAction z σ (eta _ a)) = f (eta _ d) := by
  refine closure_minimal ?_ (isClosed_eq hc continuous_const) (mem_closure_conjugates σ ha hd B hB)
  rintro _ ⟨k,v,hk,rfl⟩
  exact (he _ _).trans (hp k hk)

end
end ZilberPink.RiemannCover.Inertia
