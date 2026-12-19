import ZilberPink.DeckVariation
import ZilberPink.InducedMatrix
import ZilberPink.IntegralRepresentation
import ZilberPink.AAIPolarized
import ZilberPink.AAIFrame
import ZilberPink.AAIPermutation

/-!
# Inducing polarized horizontal flags to the full group

Use a common change of lattice before taking the
direct sum over coset representatives.
-/

namespace ZilberPink.Coordinates.DeckFiltration

open Set Filter PathCover Arithmetic DirectImage
open scoped Topology
noncomputable section

variable {A : ModelObj} {z : A.X} {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Square ℚ r}
    (D : DeckFiltration A z w a Q)

def change (e : RationalChange r) : DeckFiltration A z w a (e.pushPairing Q) where
  H x := e.l * D.H x
  polarized x := e.polarized_pushPairing (D.polarized x)
  horizontal f g hf hg he := by
    obtain ⟨B,hB⟩ := D.horizontal f g hf hg he
    exact ⟨_,hB.of_change e.l e.det_left_ne_zero (Eventually.of_forall
      (fun _ _ => (columnSpace_mul _ _ _).symm))⟩

theorem respects_change (e : RationalChange r) {g : A.M.Loops z} {T : Mat r} (h : D.Respects g T) :
    (D.change e).Respects g (e.act T) := by
  constructor
  · intro v u
    have he (v : Vec r) : e.v.mulVec ((e.act T).mulVec v) = T.mulVec (e.v.mulVec v) := by
      rw [Matrix.mulVec_mulVec,Matrix.mulVec_mulVec,RationalChange.act,← mul_assoc,← mul_assoc,e.vl,one_mul]
    rw [e.pairing_pushPairing,he,he,h.1,e.pairing_pushPairing]
  intro x p
  have he (y : A.Universal z) : piece a ((D.change e).H y) p = e.l.mulVec '' piece a (D.H y) p :=
    columnSpace_mul _ _ _
  have hm : (e.act T).mulVec ∘ e.l.mulVec = e.l.mulVec ∘ T.mulVec := by
    funext v
    simp only [Function.comp_apply,Matrix.mulVec_mulVec,RationalChange.act,mul_assoc,e.vl,mul_one]
  rw [he,he,← image_comp,hm,image_comp,h.2]

variable {H : Subgroup (A.M.Loops z)} (F : CosetFrames H)

def induced : DeckFiltration A z w (labels a F.q) (diag (fun _ : Fin F.q => Q)) where
  H x := diag (fun i => D.H (deck (F.rep i) x))
  polarized _ := polarized_diag (fun i => D.polarized _)
  horizontal f g hf hg he := by
    have h (i : Fin F.q) := D.horizontal f (deck (F.rep i) ∘ g) hf
      ((continuous_deck _).continuousAt.comp hg) (fun t => he t)
    choose B hB using h
    exact ⟨_,horizontal_diag hB⟩

theorem induced_integral (ρ : H →* Square ℤ r)
    (h : ∀ g : H, D.Respects g.val ((ρ g).map (Int.castRingHom ℂ))) :
    (D.induced F).IntegralAction (F.induce ρ) := by
  intro g
  have hm : (F.induce ρ g).map (Int.castRingHom ℂ) =
      blocks (F.perm g) (fun i => (ρ (F.entry g i)).map (Int.castRingHom ℂ)) :=
    blocks_map (F.perm g) (fun i => ρ (F.entry g i)) (Int.castRingHom ℂ)
  rw [hm]
  constructor
  · exact isometry_blocks _ _ (fun i => (h (F.entry g i)).1)
  intro x p
  apply piece_blocks
  intro i
  have he : deck (F.rep (F.perm g i)) (deck g x) = deck (F.entry g i).val (deck (F.rep i) x) := by
    rw [← deck_mul,← deck_mul,F.entry_spec]
  change _ '' piece a (D.H (deck (F.rep (F.perm g i)) (deck g x))) p = _
  rw [he]
  exact (h (F.entry g i)).2 _ _

def RationalAction (ρ : H →* Square ℚ r) : Prop :=
  ∀ g : H, D.Respects g.val ((ρ g).map (algebraMap ℚ ℂ))

theorem induced_action {ρ : H →* Square ℚ r} (h : D.RationalAction ρ) (L : IntegralRepresentation ρ) :
    ((D.change L.e).induced F).IntegralAction (F.induce L.σ) := by
  apply induced_integral
  intro g
  rw [L.compares]
  exact D.respects_change L.e (h g)

end
end ZilberPink.Coordinates.DeckFiltration
