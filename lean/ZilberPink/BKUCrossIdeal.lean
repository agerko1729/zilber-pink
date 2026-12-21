import ZilberPink.BKUDualGraph
import ZilberPink.BKUAnchorSimpleNormal
import ZilberPink.BKUCrossMonodromy

/-!
# Subdirect ideals in a perfect Lie algebra of block matrices

If an ideal projects onto both summands, every bracket
modulo the ideal can be computed using two representatives
supported on opposite blocks. Hence every bracket lies
in the ideal. This allows the larger Lie algebra itself
to have relations between the blocks.
-/

namespace ZilberPink.Coordinates

open Set HodgeSum Transvection
noncomputable section

theorem DualLie.eq_of_subdirect_ideal {r s : ℕ} {G : Set (Mat (s+r))} (hG : RationalGroup G)
    {J : Submodule ℂ (Mat (s+r))} (hle : J ≤ lieSpace hG)
    (hp : derivedSpan G = lieSpace hG)
    (hi : ∀ A ∈ lieSpace hG, ∀ C ∈ J, A * C - C * A ∈ J)
    (hl : ∀ A ∈ lieSpace hG, ∃ C ∈ J, ∃ X : Mat r, A - C = block (0 : Mat s) X)
    (hr : ∀ A ∈ lieSpace hG, ∃ C ∈ J, ∃ X : Mat s, A - C = block X (0 : Mat r)) :
    J = lieSpace hG := by
  refine hle.antisymm ?_
  rw [← hp]
  apply Submodule.span_le.mpr
  rintro _ ⟨A, hA, B, hB, rfl⟩
  obtain ⟨C, hC, X, hX⟩ := hl A hA
  obtain ⟨D, hD, Y, hY⟩ := hr B hB
  have he : (A-C)*(B-D) = (B-D)*(A-C) := by
    rw [hX,hY,block_mul,block_mul,zero_mul,mul_zero,mul_zero,zero_mul]
  have hh : A*B-B*A = (A*D-D*A) - ((B-D)*C-C*(B-D)) := by
    simp only [sub_mul, mul_sub] at he ⊢
    grind only
  rw [hh]
  exact J.sub_mem (hi A hA D hD) (hi _ ((lieSpace hG).sub_mem hB (hle hD)) C hC)

namespace Variation

variable {A B C D : ModelObj} {r s : ℕ} (V : Variation A.M r) (W : Variation B.M s)
    (hw : W.weight = V.weight) {f : C.X → (A.product B).X} (hf : C.M.RegularInCharts (A.product B).M f)
    {g : D.X → C.X} (hg : D.M.RegularInCharts C.M g) (t : D.X)

theorem product_loop_projections (z : C.X) :
    let Q := (V.productSum W hw).pullback hf
    Q.LoopMap (V.pullback ((A.M.regular_fst B.M).comp hf)) z (projRight s r).l ∧
      Q.LoopMap (W.pullback ((A.M.regular_snd B.M).comp hf)) z (projLeft s r).l := by
  intro Q
  let H := (A.M.regular_fst B.M).comp hf
  let L := (A.M.regular_snd B.M).comp hf
  let P : Variation (A.product B).M (s+r) := V.productSum W hw
  have htr (γ : Path (C.M.point z) (C.M.point z)) :
      (Q.transportChange γ).l = block ((W.pullback L).transportChange γ).l ((V.pullback H).transportChange γ).l := by
    rw [show Q.transportChange γ = P.transportChange (hf.onPath γ) from
      P.pullback_transportChange hf γ,V.pullback_transportChange,W.pullback_transportChange]
    exact V.productSum_transport W hw (hf.onPath γ)
  have hR : Q.LoopMap (V.pullback H) z (projRight s r).l := by
    intro γ
    rw [htr]
    exact (projRight s r).l_eq (project_right _ _)
  have hL : Q.LoopMap (W.pullback L) z (projLeft s r).l := by
    intro γ
    rw [htr]
    exact (projLeft s r).l_eq (project_left _ _)
  exact ⟨hR,hL⟩

/-- A further pullback preserving both projected image closures
cannot have monodromy forming a proper ideal. -/
theorem product_ideal_eq
    (h₁ : closure (range (fun u => (f (g u)).fst)) = closure (range (fun u => (f u).fst)))
    (h₂ : closure (range (fun u => (f (g u)).snd)) = closure (range (fun u => (f u).snd))) :
    let U := (V.productSum W hw).pullback hf
    let J := lieSpace ((U.pullback hg).rational_algebraicMonodromy t)
    let K := lieSpace (U.rational_algebraicMonodromy (g t))
    (∀ S ∈ K, ∀ T ∈ J, S*T-T*S ∈ J) → J = K := by
  intro U J K hi
  let H := (A.M.regular_fst B.M).comp hf
  let L := (A.M.regular_snd B.M).comp hf
  let P : Variation (A.product B).M (s+r) := V.productSum W hw
  obtain ⟨kR,kL⟩ := V.product_loop_projections W hw hf (g t)
  obtain ⟨jR,jL⟩ := V.product_loop_projections W hw (hf.comp hg) t
  have hL : J.map (projLeft s r).l = K.map (projLeft s r).l :=
    jL.map_lie.trans ((W.pullback_monodromy_lie_of_same_image L hg h₂ t).trans kL.map_lie.symm)
  have hR : J.map (projRight s r).l = K.map (projRight s r).l :=
    jR.map_lie.trans ((V.pullback_monodromy_lie_of_same_image H hg h₁ t).trans kR.map_lie.symm)
  have hJK : J ≤ K := U.lie_monodromy_pullback_le hg t
  have hK : K ≤ lieSpace (P.rational_algebraicMonodromy (f (g t))) :=
    P.lie_monodromy_pullback_le (B := A.product B) hf (g t)
  apply DualLie.eq_of_subdirect_ideal _ hJK (U.algebraicMonodromy_perfect C.smooth _ (C.M.fixedPart C.smooth)) hi
  · intro S hS
    obtain ⟨_, _, he⟩ := V.productSum_lie W hw _ (hK hS)
    obtain ⟨T, hT, hj⟩ := hL.ge (Submodule.mem_map_of_mem hS)
    have he' := (V.productSum_lie W hw _ (hK (hJK hT))).2.2
    refine ⟨T, hT, (projRight s r).l S - (projRight s r).l T, ?_⟩
    conv_lhs => rw [he,he']
    rw [block_sub,hj,sub_self]
  · intro S hS
    obtain ⟨_, _, he⟩ := V.productSum_lie W hw _ (hK hS)
    obtain ⟨T, hT, hj⟩ := hR.ge (Submodule.mem_map_of_mem hS)
    have he' := (V.productSum_lie W hw _ (hK (hJK hT))).2.2
    refine ⟨T, hT, (projLeft s r).l S - (projLeft s r).l T, ?_⟩
    conv_lhs => rw [he,he']
    rw [block_sub,hj,sub_self]

end Variation
end
end ZilberPink.Coordinates
