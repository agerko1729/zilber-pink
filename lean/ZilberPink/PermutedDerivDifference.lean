import ZilberPink.PermutedDerivJets

/-!
# The discrepancy difference is a derivation

Subtracting the linearizations at two centers cancels
the velocities of the structure coefficients. What
remains in the flat frame is the Leibniz rule.
-/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted

open Set Matrix Coordinates Filter Infinitesimal PlaneVariation
open scoped Topology Matrix.Norms.Frobenius
noncomputable section
variable {r : ℕ} {P : Finset ℂ} {δ : ArithmeticDerivation} {x : ℂ}
    {F B : ℂ → Mat r} {J : Operation r} {b : StructureMatrices r}

def Derives (J : Operation r) (E : Mat r) := ∀ u, E * J u = J (E.mulVec u) + J u * E

theorem Linearized.derives {T U V E : Mat r} (h : Linearized J δ b x T U) (k : Linearized J δ b x T V)
    (ht : T.det ≠ 0) (he : U - V = T * E) (hp : ∀ u, T * J u = operation b x (T.mulVec u) * T) :
    Derives J E := by
  have hc (i : Fin r) : E * J (Pi.single i 1) = J (E.mulVec (Pi.single i 1)) + J (Pi.single i 1) * E := by
    let u : Vec r := Pi.single i 1
    have hu : (U - V) * J u =
        operation b x ((U - V).mulVec u) * T + operation b x (T.mulVec u) * (U - V) := by
      dsimp only [u]
      rw [sub_mul,Matrix.sub_mulVec,map_sub,sub_mul,mul_sub]
      simp only [mulVec_single_one]
      have hl := h i
      have hr := k i
      rw [add_mul] at hl hr
      rw [eq_sub_of_add_eq hl,eq_sub_of_add_eq hr]
      abel
    rw [he,← mulVec_mulVec,← hp,← mul_assoc (operation _ _ _),← hp,mul_assoc,mul_assoc,← mul_add] at hu
    exact ((isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr ht)).mul_left_cancel hu
  intro v
  have hv : v = ∑ i, v i • Pi.single i (1:ℂ) := by ext j; simp [Finset.sum_apply,Pi.single_apply]
  rw [hv]
  simp only [map_sum,map_smul,mulVec_sum,mulVec_smul,Matrix.mul_sum,Matrix.sum_mul,mul_smul_comm,
    smul_mul_assoc,hc,smul_add,Finset.sum_add_distrib]

theorem discrepancy_derives (hb : ∀ i, Regular P (b i)) (hx : x ∉ P)
    (hf : ∀ᶠ t in 𝓝 x, Preserves J b F t) (hk : ∀ᶠ t in 𝓝 x, Sample δ F B t) :
    ∀ᶠ t in 𝓝 x, Derives J (discrepancy δ F B t - discrepancy δ F B x) := by
  have he := linearized_near hb hx hf hk.self_of_nhds
  filter_upwards [he,hf.eventually_nhds,hk,P.finite_toSet.isClosed.isOpen_compl.eventually_mem hx] with t ht hp hs hn
  have hi := (linearized_near hb hn hp hs).self_of_nhds
  refine hi.derives ht hs.det ?_ hp.self_of_nhds
  rw [transportJet,transportJet,mul_sub]
  abel

end
end ZilberPink.Fuchsian.SpinSquare.Permuted
