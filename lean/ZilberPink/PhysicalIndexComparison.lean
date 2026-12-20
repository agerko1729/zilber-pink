import ZilberPink.PhysicalIndexSimple
import ZilberPink.PhysicalIndexConjugate

/-!
# Positive residue index and comparisons with all conjugates

A split logarithmic system with irreducible monodromy
and positive index is uniquely determined among systems
of that profile by the local similarity classes.
-/

namespace ZilberPink.Fuchsian.Physical

open Matrix Coordinates PlaneFlag Infinitesimal LogDegree FilteredLine AffineLine Module
noncomputable section

variable {P : Finset ℂ} {r : ℕ} {d : Fin r → ℤ} {A B : ℂ → Mat r} {N M : PolMat r}

theorem cost_le (h : ∀ t, Similar (residues P d N t) (residues P d M t)) : cost P d N M ≤ cost P d N N := by
  choose T hd he using h
  let U := residues P d N
  let W := residues P d M
  let L : Edge P r →ₗ[ℂ] Edge P r :=
    { toFun := fun X => T*X
      map_add' := fun _ _ => mul_add ..
      map_smul' := fun _ _ => mul_smul_comm .. }
  have hl : (commutator U W).range ≤ (commutator U U).range.map L := by
    rintro _ ⟨X,rfl⟩
    let Y := fun t => (T t)⁻¹ * X t
    have hk : T*Y = X := by
      funext t
      exact mul_nonsing_inv_cancel_left _ _ (isUnit_iff_ne_zero.mpr (hd t))
    refine ⟨_,⟨Y,rfl⟩,?_⟩
    change T*(Y*U-U*Y) = X*U-W*X
    rw [mul_sub,← mul_assoc,← mul_assoc,hk,← show W*T = T*U from funext he,mul_assoc,hk]
  exact (Submodule.finrank_mono hl).trans (Submodule.finrank_map_le _ _)

def Positive (P : Finset ℂ) (A : ℂ → Mat r) (d : Fin r → ℤ) : Prop :=
  ∃ N, Clears P 1 N A ∧ Profile d (P.card-1) N ∧ cost P d N N < 2*(r*r)

variable {V : Variation (model P) r} (C : Realization V A) {z : Space P}

include C in
theorem comparison_of_similar (hi : Scott.Irreducible (V.piMatrices ((model P).point z)))
    (hn : Profile d (P.card-1) N) (hm : Profile d (P.card-1) M)
    (ha : Clears P 1 N A) (hb : Clears P 1 M B) (hc : cost P d N N < 2*(r*r))
    (hs : ∀ t, Similar (residues P d N t) (residues P d M t)) :
    ∃ F, Horizontal P A B F ∧ ∀ t ∉ P, (F t).det ≠ 0 :=
  exists_horizontal C hi hn hm ha hb ((cost_le hs).trans_lt hc)

include C in
theorem comparison_conjugate (hi : Scott.Irreducible (V.piMatrices ((model P).point z)))
    (hn : NormalSplit P A d) (hp : ∀ t ∈ P, IsAlgebraic ℚ t)
    (h : Positive P A d) (σ : ArithmeticAut) :
    ∃ F, Horizontal P A (conjugate σ A) F ∧ ∀ t ∉ P, (F t).det ≠ 0 := by
  obtain ⟨N,ha,hN,hc⟩ := h
  exact comparison_of_similar C hi hN (profile_map hN σ) ha (clears_map ha hp σ) hc (similar_map hn ha hN hp σ)

end
end ZilberPink.Fuchsian.Physical
