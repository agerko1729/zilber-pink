import ZilberPink.ClosedFamilyDeck

/-! In the reference marking, the Hodge pieces of the variation obtained from a deck action are the original pieces upstairs. -/

namespace ZilberPink.Coordinates.ClosedFamily

open Set Filter Function Matrix PuncturedLine DiskMetric
open scoped Topology Matrix.Norms.Elementwise
noncomputable section

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ}

open PathCover Arithmetic

variable {A : ModelObj} {z : A.X} (D : DeckFiltration A z w a Q)
    {ρ : A.M.Loops z →* Square ℤ r} (hh : D.IntegralAction ρ) (S : DeckSections (A.M.point z))

theorem backChange_point (V : Variation A.M r) :
    V.backChange (PathCover.point (A.M.point z)) = 1 := by
  change (V.arcChange _ (.mk (.refl _)))⁻¹ = _
  rw [V.arcChange_mk,show (Path.refl (A.M.point z)).map (Homeomorph.refl _).continuous = .refl _ from rfl,
    Variation.transportChange_refl,_root_.inv_one]

theorem backChange_label (q : A.Universal z) :
    ((D.variation ρ hh S).backChange q).l * imageMatrix ρ (S.label q.proj q) = 1 := by
  let V := D.variation ρ hh S
  let f := fun b : A.Universal z => (V.backChange b).l * imageMatrix ρ (S.label b.proj b)
  have hc : IsLocallyConstant f := by
    apply (IsLocallyConstant.iff_eventually_eq f).mpr
    intro b
    filter_upwards [V.backChange_near b,S.near_label (TraceBound.base_hasBasis A.smooth) (S.mem b.proj)] with p hp he
    obtain ⟨hp,hb⟩ := hp
    change (V.backChange p).l * imageMatrix ρ (S.label p.proj p) = f b
    rw [hb,RationalChange.mul_l,mul_assoc]
    change (V.backChange b).l * (imageMatrix ρ (S.transition b.proj p.proj p.proj) * imageMatrix ρ (S.label p.proj p)) = _
    rw [imageMatrix,imageMatrix,←Matrix.map_mul,←map_mul,S.trans_label,he]
    rfl
  have h₀ : S.label (A.M.point z) (PathCover.point (A.M.point z)) = 1 := by
    rw [← deck_one (PathCover.point (A.M.point z)),S.pointed_label]
  change f q = 1
  rw [hc.apply_eq_of_preconnectedSpace q (PathCover.point (A.M.point z))]
  change (V.backChange (PathCover.point (A.M.point z))).l * imageMatrix ρ (S.label (A.M.point z) (PathCover.point (A.M.point z))) = _
  rw [h₀,backChange_point]
  simp [imageMatrix]

theorem parts_eq_of_piece {B C : Mat r} (hB : B.det ≠ 0) (hC : C.det ≠ 0)
    (he : ∀ p, piece a B p = piece a C p) : parts a B = parts a C := by
  funext p
  apply WeilHarmonic.matrix_eq_of_piece (a:=a) hB
  intro q v hv
  rw [parts_piece hB hv,parts_piece hC ((he q).subset hv)]

theorem section_parts (q : A.Universal z) :
    parts a ((D.variation ρ hh S).weilFrame q) = parts a (D.H q) := by
  let V := D.variation ρ hh S
  apply parts_eq_of_piece (V.polarized_weilFrame q).basis (D.polarized q).basis
  intro p
  let g := S.label q.proj q
  have he : (imageMatrix ρ g).mulVec '' piece a (D.H q) p = piece a (D.H (S.s q.proj q.proj)) p := by
    have h := (hh g).2 (S.s q.proj q.proj) p
    rwa [show deck g (S.s q.proj q.proj) = q from S.spec q.proj q] at h
  change piece a ((V.backChange q).l * D.H (S.s q.proj q.proj)) p = _
  rw [show piece a (_ * _) p = (V.backChange q).l.mulVec '' piece a (D.H (S.s q.proj q.proj)) p from columnSpace_mul ..,←he,←image_comp]
  have hi : (V.backChange q).l.mulVec ∘ (imageMatrix ρ g).mulVec = id := by
    funext v
    simp only [Function.comp_apply,mulVec_mulVec,show (V.backChange q).l * imageMatrix ρ g = 1 from backChange_label D hh S q,one_mulVec,id_eq]
  rw [hi,image_id]

end
end ZilberPink.Coordinates.ClosedFamily
