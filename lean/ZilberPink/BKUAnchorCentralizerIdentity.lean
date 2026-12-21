import ZilberPink.BKUAnchorCentralizerSplit
import ZilberPink.BKUAnchorMonodromyRank

/-!
# The two contributions to the generic orbit dimension

At every marking the orbit dimension is the sum of the
monodromy contribution and the contribution of its centralizer
in the generic Lie algebra. Their negative Hodge components
are disjoint. This identity needs no arithmetic base.
-/

namespace ZilberPink.Coordinates.Variation

open Set

variable {B : ModelObj} {r : ℕ} (V : Variation B.M r) (z : B.X)

private theorem conjugate_mem_monodromyCentralizer {T X : Mat r}
    (hT : T ∈ normalizer (lieSpace (V.rational_algebraicMonodromy z)))
    (hx : X ∈ V.monodromyCentralizer z) :
    T * X * T⁻¹ ∈ V.monodromyCentralizer z := by
  intro A hA
  have hu := isUnit_iff_ne_zero.mpr hT.1
  have ha := (inv_mem_normalizer hT).2 A hA
  rw [T.nonsing_inv_nonsing_inv hu] at ha
  have he := congrArg (fun S : Mat r => T * S * T⁻¹) (hx _ ha).eq
  change A * (T * X * T⁻¹) = (T * X * T⁻¹) * A
  simpa only [mul_assoc, T.mul_nonsing_inv_cancel_left _ hu, T.mul_nonsing_inv hu, mul_one] using he

theorem generic_lie_eq_monodromy_sup_centralizer :
    lieSpace (V.rational_genericGroup B.smooth z) =
      lieSpace (V.rational_algebraicMonodromy z) ⊔
        (lieSpace (V.rational_genericGroup B.smooth z) ⊓ V.monodromyCentralizer z) := by
  have hh := V.lie_algebraicMonodromy_le B.smooth z
  refine le_antisymm (fun A hA => V.mem_monodromy_sup_centralizer B.smooth z hh hA ?_)
    (sup_le hh inf_le_left)
  exact fun T hT => V.monodromy_bracket_mem z (V.normalMonodromy_smooth B.smooth z) hA hT

/-- Additivity still holds after intersecting the centralizer with
an arbitrary subspace, including a larger generic Lie algebra. -/
theorem rank_monodromy_sup_centralizer (G : Submodule ℂ (Mat r)) :
    let F := parabolicSpace V.label (V.H z z)
    let H := lieSpace (V.rational_algebraicMonodromy z)
    let C := G ⊓ V.monodromyCentralizer z
    Filtered.rank F (H ⊔ C) = Filtered.rank F H + Filtered.rank F C := by
  let F := parabolicSpace V.label (V.H z z)
  let H := lieSpace (V.rational_algebraicMonodromy z)
  let C := G ⊓ V.monodromyCentralizer z
  obtain ⟨W⟩ := exists_weights V.label
  let p := negative V.weight (V.H z z) W
  have hb := (V.polarized z z (V.covers z)).basis
  have hk : p.ker = F := negative_ker W hb
  have hn (t : ℂ) (ht : t ≠ 0) : torusOperator V.weight V.label (V.H z z) t ∈ normalizer H :=
    (V.rational_algebraicMonodromy z).groupNormalizer_le (V.normalMonodromy_smooth B.smooth z
      (V.torus_subset_genericGroup z (torusOperator_mem _ _ _ hb ht)))
  have hs (L : Submodule ℂ (Mat r))
      (hl : ∀ T ∈ normalizer H, ∀ A ∈ L, T * A * T⁻¹ ∈ L) : L.map p ≤ L := by
    rintro _ ⟨A, hA, rfl⟩
    unfold p
    rw [negative_apply]
    apply L.sum_mem
    intro k _
    apply L.smul_mem
    change torusOperator V.weight V.label (V.H z z) (W.z k) * A *
      torusOperator V.weight V.label (V.H z z) (W.z k)⁻¹ ∈ L
    rw [← torusOperator_inverse _ _ hb (W.valid k)]
    exact hl _ (hn _ (W.valid k)) A hA
  have hd : Disjoint (H.map p) (C.map p) := by
    apply (V.disjoint_monodromyCentralizer z B.smooth (B.M.fixedPart B.smooth)).mono
    · exact hs H (fun _ h => h.2)
    · exact (Submodule.map_mono (show C ≤ V.monodromyCentralizer z from inf_le_right)).trans
        (hs _ (fun _ h _ hA => V.conjugate_mem_monodromyCentralizer z h hA))
  have he (L : Submodule ℂ (Mat r)) : Filtered.rank F L = Module.finrank ℂ (L.map p) := by
    have h := Filtered.map_add_kernel p L
    rw [hk] at h
    unfold Filtered.rank
    omega
  change Filtered.rank F (H ⊔ C) = Filtered.rank F H + Filtered.rank F C
  rw [he, he, he, Submodule.map_sup]
  have h := Submodule.finrank_sup_add_finrank_inf_eq (H.map p) (C.map p)
  rw [hd.eq_bot, finrank_bot, add_zero] at h
  omega

theorem domain_eq_monodromy_add_centralizer :
    let F := parabolicSpace V.label (V.H z z)
    V.data.a (whole B.X) = Filtered.rank F (lieSpace (V.rational_algebraicMonodromy z)) +
      Filtered.rank F (lieSpace (V.rational_genericGroup B.smooth z) ⊓ V.monodromyCentralizer z) := by
  let G := lieSpace (V.rational_genericGroup B.smooth z)
  let F := parabolicSpace V.label (V.H z z)
  exact (V.domain_eq_generic_rank z).trans ((congrArg (Filtered.rank F)
    (V.generic_lie_eq_monodromy_sup_centralizer z)).trans (V.rank_monodromy_sup_centralizer z G))

end ZilberPink.Coordinates.Variation
