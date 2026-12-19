import ZilberPink.SMIdentity
import ZilberPink.SMKernel

/-!
# Slice equations with a prescribed endomorphism filtration
-/

namespace ZilberPink.Coordinates.EndHodge

open Module
open scoped Matrix.Norms.Elementwise

variable {r s : ℕ} {w : ℤ} {a : Fin r → ℤ} {b : Fin s → ℤ}
    {B : Mat r} {C : Mat s} {P : MTQuotient (r*r) s} {G : Set (Mat r)}

private theorem exists_slice_tests (a : Fin r → ℤ) (b : Fin s → ℤ) (C : Mat s) (m : ℕ) :
    ∃ (n : ℕ) (L : (Mat r × (Vec m × Mat s)) →L[ℂ] Vec n), ∀ R v T, L (R,v,T) = 0 ↔
      (∀ i j, a j ≤ a i → R i j = 0) ∧ v = 0 ∧ T ∈ parabolicSpace b C := by
  let I := {ij : Fin r × Fin r // a ij.2 ≤ a ij.1}
  let A : Mat r →ₗ[ℂ] (I → ℂ) :=
    { toFun := fun S i => S i.val.1 i.val.2
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  let D := parabolicSpace b C
  let e := (finBasis ℂ ((I → ℂ) × (Vec m × (Mat s ⧸ D)))).equivFun
  let H := A.prodMap ((LinearMap.id : Vec m →ₗ[ℂ] Vec m).prodMap D.mkQ)
  refine ⟨_, LinearMap.toContinuousLinearMap (e.toLinearMap.comp H), fun R v T => ?_⟩
  change e (A R, v, D.mkQ T) = 0 ↔ _
  rw [e.map_eq_zero_iff]
  have ht : D.mkQ T = 0 ↔ T ∈ D := by rw [← LinearMap.mem_ker, Submodule.ker_mkQ]
  exact ⟨fun h => ⟨fun i j hij => congrFun (congrArg Prod.fst h) ⟨(i,j),hij⟩,
    congrArg (fun x => x.2.1) h, ht.mp (congrArg (fun x => x.2.2) h)⟩,
    fun h => Prod.ext (funext fun i => h.1 _ _ i.property) (Prod.ext h.2.1 (ht.mpr h.2.2))⟩

private theorem analytic_slice_tests {m n : ℕ} {f : Mat r → Vec m} (hf : AnalyticAt ℂ f 1)
    (J : Mat r →L[ℂ] Mat r) (hJ : J 1 = 1) (P : MTQuotient (r*r) s)
    (L : (Mat r × (Vec m × Mat s)) →L[ℂ] Vec n) :
    let g := fun R => L (R - 1, f (J R), P.l (action (J R)))
    AnalyticAt ℂ g 1 ∧ ∀ X, fderiv ℂ g 1 X = L (X, fderiv ℂ f 1 (J X), projectedAd P (J X)) := by
  let A := LinearMap.toContinuousLinearMap P.l
  have ha : AnalyticAt ℂ (action (r := r)) 1 := analytic_action_at (by simp)
  have hu := (hf.comp_of_eq (J.analyticAt _) hJ).prod
    ((A.analyticAt _).comp (ha.comp_of_eq (J.analyticAt _) hJ))
  refine ⟨(L.analyticAt _).comp ((analyticAt_id.sub analyticAt_const).prod hu), fun X => ?_⟩
  have h₁ : HasFDerivAt f (fderiv ℂ f 1) (J 1) := by rw [hJ]; exact hf.differentiableAt.hasFDerivAt
  have h₂ : HasFDerivAt action (fderiv ℂ action 1) (J 1) := by rw [hJ]; exact ha.differentiableAt.hasFDerivAt
  have hd := (h₁.comp 1 J.hasFDerivAt).prodMk (A.hasFDerivAt.comp 1 (h₂.comp 1 J.hasFDerivAt))
  have h₀ := (hasFDerivAt_id (𝕜 := ℂ) (1 : Mat r)).sub_const 1
  exact DFunLike.congr_fun (L.hasFDerivAt.comp 1 (h₀.prodMk hd)).fderiv X

theorem exists_subsystem_equations (hG : RationalGroup G) (hB : B.det ≠ 0) (hC : C.det ≠ 0)
    (hc : P.Compatible 0 (label a) (action B) b C)
    (ha : WeightZeroMap P.sectionMap b C (label a) (action B))
    (ht : hodgeTorus w a B ⊆ G) :
    ∃ (n : ℕ) (g : Mat r → Vec n), AnalyticAt ℂ g 1 ∧
      (finrank ℂ (fderiv ℂ g 1).ker : ℤ) ≤ Filtered.rank (parabolicSpace a B) (lieSpace hG) -
        Filtered.rank (parabolicSpace b C) (lieSpace (rational_pointGroup 0 b C hC)) ∧
      ∀ R, (∀ i j, a j ≤ a i → R i j = (1 : Mat r) i j) → B * R * B⁻¹ ∈ G →
        P.l (action (B * R * B⁻¹)) ∈ parabolicSpace b C → g R = 0 := by
  obtain ⟨m,f,hf,hf',hd⟩ := hG.exists_identity_equations
  obtain ⟨n,L,hL⟩ := exists_slice_tests a b C m
  let J := LinearMap.toContinuousLinearMap (sandwich B B⁻¹)
  have hJ : J 1 = 1 := by
    change B * 1 * B⁻¹ = _
    rw [mul_one, B.mul_nonsing_inv (isUnit_iff_ne_zero.mpr hB)]
  let g := fun R => L (R - 1, f (J R), P.l (action (J R)))
  obtain ⟨hg,hg'⟩ := analytic_slice_tests hf J hJ P L
  have hk (X) (hx : X ∈ (fderiv ℂ g 1).ker) := (hL _ _ _).mp ((hg' X).symm.trans hx)
  refine ⟨n, g, hg, finrank_le_orbit_increment hG hB hC hc ha ht _ (fun X h => (hk X h).1)
    (fun X h => hd (hk X h).2.1) (fun X h => (hk X h).2.2), ?_⟩
  intro R hR hm hp
  exact (hL _ _ _).mpr ⟨fun i j hij => sub_eq_zero.mpr (hR i j hij), hf' _ hm, hp⟩

end ZilberPink.Coordinates.EndHodge
