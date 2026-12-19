import ZilberPink.WeilHarmonicSection
import ZilberPink.WeilHarmonicCut
import ZilberPink.WeilHarmonicDifferential

/-!
# The holomorphic derivative of a splitting operator

On the p-th summand, every diagonal function of the grading has
the same infinitesimal lowering map, multiplied by the difference
of its values at p and p-1.
-/

namespace ZilberPink.Coordinates.WeilHarmonic

open Matrix Filter Set Function Energy.Dirichlet PuncturedLine SplitAnalytic
open scoped Matrix.Norms.Frobenius Topology ComplexOrder

noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {B : ℂ → Mat r} {x : ℂ}

theorem exists_lower (h : ∀ᶠ z in 𝓝 x, HorizontalAt w a Q B z)
    {p : ℤ} {v : Vec r} (hv : v ∈ piece a (B x) p) :
    ∃ u ∈ piece a (B x) (p-1), ∀ s : ℤ → ℂ,
      (W hol (fun z => op a (B z) s) x).mulVec v = (s p - s (p-1)) • u := by
  have hB := h.self_of_nhds.1
  obtain ⟨f,hf,hv',hstep,hd⟩ := exists_section h (piece_le_step le_rfl hv)
  obtain ⟨g,hg,hg',hopp,_⟩ := exists_section h (piece_le_step le_rfl (hB.realForm _ _ hv))
  have hgs : (star ∘ g) x = v := by simp [hg']
  have hs : Smooth f x := hf.eventually_analyticAt.mono fun _ ht => ht.restrictScalars.contDiffAt
  have ht : W hol f x ∈ step a (B x) (p-1) := by
    rw [(W_holomorphic hf.differentiableAt).1]
    obtain ⟨u,hu,he⟩ := hd
    exact ⟨(2:ℂ) • u,fun i hi => by simp [hu i hi],by rw [mulVec_smul,he]⟩
  refine ⟨_,hodgeComponent_mem a (B x) (W hol f x) (p-1),fun s => ?_⟩
  let T := fun z => op a (B z) s
  let R := fun z => op a (B z) (cap s p)
  have hT : Smooth T x := smooth_op h s
  have hR : Smooth R x := smooth_op h (cap s p)
  have he := W_eigen hR hs hol (c := s p) (by
    filter_upwards [h,hstep] with z hz hz'
    exact cap_step hz.1.basis s hz')
  rw [hv'] at he
  have ho := W_eigen (hT.sub hR) (W_antiholomorphic hg).1 hol (c := 0) (by
    filter_upwards [h,hopp] with z hz hz'
    change (op a (B z) s - op a (B z) (cap s p)).mulVec (star (g z)) = _
    rw [sub_mulVec,cap_opposite hz.1 s hz',sub_self,zero_smul])
  rw [W_sub _ hT hR,hgs,(W_antiholomorphic hg).2,smul_zero,mulVec_zero,sub_zero,
    sub_mulVec,sub_eq_zero] at ho
  exact ho.trans (he.trans (cap_defect hB.basis s ht))

end
end ZilberPink.Coordinates.WeilHarmonic
