import ZilberPink.CoverReturnMass
import ZilberPink.PacketCurveReturns

/-!
# A uniform saving on a one-dimensional inverse sheet

The exponent is fixed before the coefficient
field, the ambient dimension of the cover and
its equations are chosen.
-/

namespace ZilberPink.Precision.Locus.MaximalSystem

open Filter Metric Coordinates Separation
open scoped Topology
noncomputable section

open LineApprox.LocalPacket.Cluster

variable {n : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {x : ℕ → Vec n} {N : MaximalSystem L u x}
    {a : ℕ} {j : Fin (dimension N.s) ↪ Fin n} {R : ℝ}

variable {g κ C : ℝ}

private theorem independent_one {m : ℕ} {t : ℕ → Vec m}
    (ht : IndependentResidue L u g t) (hd : m = 1) (i : Fin m) :
    IndependentResidue L u g (fun a (_ : Fin 1) => t a i) := by
  subst m
  rwa [show (fun a (_ : Fin 1) => t a i) = t by funext a j; rw [Subsingleton.elim i j]]

def FineSheet.CoverSaving (F : N.FineSheet a j (fineRadius u κ a))
    (i : Fin (dimension N.s)) (ε : ℝ) (E : CoeffField) {q : ℕ} (V : ℂ → Set (Vec q)) (S : Finset ℂ) : Prop :=
  S.Nonempty ∧ ∀ z ∈ S, ‖z-x a (j i)‖ < fineRadius u κ a ∧ N.OverFine κ j a (F.lineLift z) ∧
    ∃ d h, ArithmeticCost (F.lineLift z) d h ∧
      ∀ v ∈ V z, ∀ b, FiberBound E z (F.lineLift z) v b →
        Curve.Bounds E z v S V b (h+(u a:ℝ)^ε) ((fineScale u κ a)^(1-ε))

theorem exists_cover_returns (N : MaximalSystem L u x) {j : Fin (dimension N.s) ↪ Fin n}
    (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    (hm : ∀ i, Moderate L u g (fun a => x a i))
    (hj : IndependentResidue L u g (fun a => x a ∘ j)) (hκ : g < κ)
    (hd : dimension N.s = 1) (i : Fin (dimension N.s)) (hx : ∀ᶠ a in (L : Filter ℕ), ‖x a (j i)‖ ≤ C) :
    ∃ ε δ : ℝ, 0 < ε ∧ 0 < δ ∧ ∀ᶠ a in (L : Filter ℕ), ∀ (F : N.FineSheet a j (fineRadius u κ a))
      (E : CoeffField) [NumberField E], Gaussian.field ≤ E → (Module.finrank ℚ E:ℝ) ≤ fineScale u δ a →
        ∀ (q : ℕ) (V : ℂ → Set (Vec q)), Nonempty (Curve.Presentation E V) → ∀ B : ℕ,
          ∃ S : Finset ℂ, B ≤ S.card ∧ F.CoverSaving i ε E V S := by
  have ht := independent_one hj hd i
  obtain ⟨e,δ,he,hδ,h⟩ := Curve.exists_returns hu (fun _ => hm (j i)) ht hκ hx
  obtain ⟨c,hc,hl⟩ := N.exists_relativeLift hu hm hj hκ
  have hc' := ((subpower_const hu.2 1).add hu.2 hc).pow 2
  refine ⟨e/2,δ,half_pos he,hδ,?_⟩
  filter_upwards [h,hl,hu.2.eventually (eventually_ge_atTop 1),
    subpower_fineScale hu.2 (hu.1.trans_lt hκ) hc' (half_pos he)] with a h hl ha hc F E hE hg hdeg q V hP B
  letI := hE
  obtain ⟨P⟩ := hP
  obtain ⟨m,h⟩ := h
  obtain ⟨k,S,hB,hS,ht,h⟩ := h E hg hdeg q V P B
  refine ⟨S,hB.trans hS.count,Finset.card_pos.mp (hS.pos.trans_le hS.count),fun z hz => ?_⟩
  obtain ⟨hr,b,hcost,hb,_⟩ := h z hz
  have hz' := FineSheet.line_mem hd i hr
  refine ⟨hr,⟨F,_,hz',rfl⟩,_,_,F.line_cost hl hz' hcost,fun v hv d hd => ?_⟩
  apply F.cover_bounds hl hS hz hz' hd (fun t h => ht z hz t h v hv) (by positivity)
  push_cast at hc
  have ha' : (1:ℝ) ≤ u a := by exact_mod_cast ha
  apply lift_cost_saving (Real.rpow_pos_of_pos (zero_lt_one.trans_le ha') _) ha' he hc
  simpa only [Nat.cast_mul] using hb

end
end ZilberPink.Precision.Locus.MaximalSystem
