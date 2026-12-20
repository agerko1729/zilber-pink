import ZilberPink.ClosedFamilyPlane
import ZilberPink.DriftLieNormalizer
import ZilberPink.DriftLiePersist
import ZilberPink.GradingProjectorDrop

/-!
# A moving field derivation and the point Lie normalizer

If the field discrepancy normalizes the point Lie algebra, its
rational projector persists. This forces maximal orbit dimension.
-/

namespace ZilberPink.Fuchsian.SpinSquare

open Matrix Coordinates Filter Set Function Infinitesimal
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {r n : ℕ} {δ : ArithmeticDerivation} {F : ℂ → Mat r} {x : ℂ}

open AffineLine PlaneVariation Permuted
variable {P : Finset ℂ} {W : Variation (model P) r} {i : Space P}

open EndHodge GradingProjector

private theorem rational_pack {M : Mat r} (h : ∀ σ : ℂ ≃+* ℂ, M.map σ = M) :
    star (pack M) = pack M ∧ δ ∘ pack M = 0 := by
  have hr (i : Fin (r*r)) : ∃ q : ℚ, (q:ℂ) = pack M i := by
    obtain ⟨k,l,rfl⟩ := exists_index i
    rw [pack_index]
    exact rational_of_fixed (fun σ => congrFun (congrFun (h σ) k) l)
  constructor
  · ext i
    obtain ⟨q,hq⟩ := hr i
    change star (pack M i) = pack M i
    simp [←hq]
  ext i
  obtain ⟨q,hq⟩ := hr i
  change δ (pack M i) = 0
  rw [←hq]
  exact δ.kills (isAlgebraic_algebraMap q)

theorem Sample.rank_of_normalizes (h : Sample δ F (fun _ => 0) (coord i))
    (ha : ∀ᶠ t in 𝓝 (coord i), AtSite W i F t) (hd : δ (coord i) ≠ 0)
    (hz : discrepancy δ F (fun _ => 0) (coord i) ∈ lie (normalizer (W.pointLieSpace i))) :
    W.pointOrbitRank i = W.data.a (whole (Space P)) := by
  refine le_antisymm ((W.domain_isGreatest _).2 ⟨i,mem_univ _,rfl⟩) (le_of_not_gt fun hl => ?_)
  have hB := W.polarized i i (W.covers i)
  let G := rational_pointGroup W.weight W.label (W.H i i) hB.basis
  have hg := grade_mem_lie W.weight W.label (W.H i i) hB.basis
  have hr := GradingLie.rational_lie G
  have hc := GradingLie.closed_lie G
  obtain ⟨T,hT⟩ := exists_projector_lie hB hr hc hg
  let U := W.endomorphisms.endomorphisms
  let v := pack T.val
  have he : vector 1 T.val = Tensor.singleWord v := by rw [vector,one_smul]
  have hv : v ∈ piece U.label (U.H i i) 0 := by
    have hh := (balanced_vector (EndHodge.polarized hB) one_ne_zero T.val).mpr hT
    rw [he] at hh
    exact (balanced_single (U.polarized i i (U.covers i)).basis v).mp hh
  have hm := commute_ad_of_normalizer hB T hz
  obtain ⟨hv',hd'⟩ := rational_pack (δ:=δ) T.rational
  have hk : (discrepancy δ (EndHodge.action ∘ (EndHodge.action ∘ F)) (fun _ => 0) (coord i)).mulVec v
      + δ ∘ v = 0 := by
    rw [h.endomorphisms.discrepancy_end,h.discrepancy_end,show v = pack T.val from rfl,
      ad_mulVec_pack,hm.eq,sub_self,hd',add_zero]
    rfl
  have hu := h.endomorphisms.endomorphisms.real_persists (W:=U) rfl (h.endomorphisms.end_site (h.end_site ha))
    hd hv' hv ⟨0,hk.trans (zero_smul _ _).symm⟩
  apply no_persistence (B:=ClosedFamily.plane P) (V:=W) (Y:=whole _) (mem_univ i) hr hc hg hl T one_ne_zero
  refine (hu.and (U.openPatch i i (U.covers i))).mono fun y hy _ => ?_
  rw [he]
  exact (balanced_single (U.polarized i y hy.2).basis v).mpr hy.1

end
end ZilberPink.Fuchsian.SpinSquare
