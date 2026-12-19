import ZilberPink.YAExtension

/-!
# Compatibility on the fixed low digits

Every pointed extension has the same values on the stabilizer.
At the first two digits the action there reduces to the identity.
-/

namespace ZilberPink.Trace.Markings
open Matrix SemidirectProduct
noncomputable section

variable {W F H D T Γ G : Type*} [Group W] [Group F] [TopologicalSpace F] [Group Γ] [Group G]
  [Fintype D] [DecidableEq D] [Fintype T] (M : Markings W F H D T Γ)
  (p : G →* M.kernel) (x : M.State) (m : ℕ)
  (L : SemidirectProduct F (M.stabilizer p x m) (M.acting p x m) →* Matrix D D (ZMod (2^m)))
  (h₁ : ∀ a, L (inl a) = (M.level m x).P a)
  (h₂ : ∀ g, FixesColumn M.e (L (inr g)))

include h₁ h₂ in
theorem extension_stabilizer (g : M.stabilizer p x m) :
    L (inr g) = (red m).mapMatrix (M.change (p (g : G)⁻¹) x : Matrix D D ℤ_[2]) := by
  have he : M.subst (p (g : G)⁻¹) = (M.acting p x m g).toMonoidHom := by
    dsimp [subst, acting]
    simp
  have h (a : F) : L (inr g) * (M.level m x).P a =
      (M.level m x).P (M.subst (p (g : G)⁻¹) a) * L (inr g) := by
    rw [he, ← h₁, ← h₁, ← map_mul, ← map_mul]
    congr 1
    change inr g * inl a = inl (M.acting p x m g a) * inr g
    rw [inl_aut, map_inv, inv_mul_cancel_right]
  change _ = (reduceUnit (red m) (M.change (p (g : G)⁻¹) x) : Matrix D D (ZMod (2^m)))
  rw [M.level_change]
  exact Matrix.ext fun i j => intertwiner_formula (reduce_normalized (red m) x.normalized)
    (h₂ g) h i j

include h₁ h₂ in
/-- In product coordinates this is the restriction of the initial
system with trivial action on the marked fiber at level two or four. -/
theorem extension_low {k : ℕ} (hk : k ≤ 2) (hm : k ≤ m)
    (a : F) (g : M.stabilizer p x m) :
    (ZMod.castHom (pow_dvd_pow 2 hm) (ZMod (2^k))).mapMatrix (L (inl a * inr g)) =
      (M.level k x).P a := by
  let r := ZMod.castHom (pow_dvd_pow 2 hm) (ZMod (2^k))
  have hr (A : Matrix D D ℤ_[2]) : r.mapMatrix ((red m).mapMatrix A) = (red k).mapMatrix A := by
    ext i j
    exact PadicInt.cast_toZModPow k m hm (A i j)
  have hc (v : M.kernel) : (red k).mapMatrix (M.change v x : Matrix D D ℤ_[2]) = 1 := by
    have h := M.change_mod_four v x
    have h' : (red 2).mapMatrix (M.change v x : Matrix D D ℤ_[2]) =
        (red 2).mapMatrix (1 : Matrix D D ℤ_[2]) := by rw [h,map_one]
    rw [← map_one (red k).mapMatrix]
    ext i j
    exact lower_precision hk (congrArg (fun C => C i j) h')
  rw [map_mul, map_mul, h₁, M.extension_stabilizer p x m L h₁ h₂]
  change r.mapMatrix ((red m).mapMatrix (x.full.P a)) *
    r.mapMatrix ((red m).mapMatrix (M.change (p (g : G)⁻¹) x : Matrix D D ℤ_[2])) = _
  rw [hr,hr,hc,mul_one]
  rfl

end
end ZilberPink.Trace.Markings
