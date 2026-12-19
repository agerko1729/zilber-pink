import ZilberPink.ScottChanges

/-!
# Intertwining spaces and their codimensions
-/

namespace ZilberPink.Scott

open Function Module

abbrev Mat (K : Type) (r : ℕ) := Matrix (Fin r) (Fin r) K

variable {K : Type} [Field K] {r : ℕ}
local notation "W" => Mat K r

noncomputable def commutator (A B : W) : W →ₗ[K] W :=
  LinearMap.mulLeft K A - LinearMap.mulRight K B

theorem mem_kernel {X A B : W} :
    X ∈ (commutator A B).ker ↔ A * X = X * B := sub_eq_zero

noncomputable def codim (A : W) : ℕ := finrank K (commutator A A).range

theorem rank_le_of_kernel (f g L : W →ₗ[K] W) (hi : Injective L)
    (hm : ∀ x ∈ g.ker, L x ∈ f.ker) : finrank K f.range ≤ finrank K g.range := by
  let T := (L.domRestrict g.ker).codRestrict f.ker (fun x => hm x x.property)
  have ht : Injective T := fun _ _ h => Subtype.ext (hi (congrArg Subtype.val h))
  have h₁ := LinearMap.finrank_le_finrank_of_injective ht
  have h₂ := f.finrank_range_add_finrank_ker
  have h₃ := g.finrank_range_add_finrank_ker
  omega

theorem rank_le_of_similarity {A B Q : W} (hQ : IsUnit Q) (h : A * Q = Q * B) :
    finrank K (commutator A B).range ≤ codim B := by
  refine rank_le_of_kernel _ _ (LinearMap.mulLeft K Q) (fun _ _ e => hQ.mul_left_cancel e) ?_
  intro x hx
  apply mem_kernel.mpr
  change A * (Q * x) = (Q * x) * B
  rw [← mul_assoc,h,mul_assoc,mem_kernel.mp hx,mul_assoc]

theorem codim_mono {A B : W} (h : ∀ X, B * X = X * B → A * X = X * A) :
    codim A ≤ codim B :=
  rank_le_of_kernel _ _ LinearMap.id injective_id
    (fun X hX => mem_kernel.mpr (h X (mem_kernel.mp hX)))

theorem exists_trace_form (f : W →ₗ[K] K) : ∃ Y : W, ∀ X, f X = (X * Y).trace := by
  let L : W →ₗ[K] (W →ₗ[K] K) := {
    toFun := fun Y => (Matrix.traceLinearMap (Fin r) K K).comp (LinearMap.mulRight K Y)
    map_add' := fun Y Z => LinearMap.ext fun X => by
      change (X * (Y + Z)).trace = (X * Y).trace + (X * Z).trace
      rw [mul_add,Matrix.trace_add]
    map_smul' := fun a Y => LinearMap.ext fun X => by
      change (X * (a • Y)).trace = a • (X * Y).trace
      rw [mul_smul_comm,Matrix.trace_smul] }
  have hi : Injective L := fun X Y h => Matrix.ext_iff_trace_mul_left.mpr (LinearMap.congr_fun h)
  obtain ⟨Y,rfl⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    Subspace.dual_finrank_eq.symm).mp hi f
  exact ⟨Y,fun _ => rfl⟩

end ZilberPink.Scott
