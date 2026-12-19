import ZilberPink.CurveCoverCofinite
import ZilberPink.CurveCoverProjection
import ZilberPink.CoverReturnSheet

/-!
# Irreducible affine covers of an open part of the low locus

It suffices that the inverse branch in use is
covered. No equations for the individual
coordinates of the cover are required.
-/

namespace ZilberPink.Precision.Locus.MaximalSystem

open Filter Metric Coordinates Separation
open scoped Topology
noncomputable section

open LineApprox.LocalPacket.Cluster

variable {n : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {x : ℕ → Vec n} {N : MaximalSystem L u x}
    {a : ℕ} {j : Fin (dimension N.s) ↪ Fin n} {R : ℝ}

variable {q b : ℕ} {E : CoeffField} {V : ℂ → Set (Vec q)} {π : Fin n → Fin q}
    {i : Fin (dimension N.s)} {F : N.FineSheet a j R}

structure FineSheet.AffineCover (F : N.FineSheet a j R) (i : Fin (dimension N.s))
    (E : CoeffField) (V : ℂ → Set (Vec q)) (π : Fin n → Fin q) (b : ℕ) : Prop where
  affine : Curve.AffineOver E V
  target : ∀ z, ∀ v ∈ V z, v ∘ π ∈ PrimeChart.locus (N.prime a) ∧ v (π (j i)) = z
  finite : ∀ z y, {v ∈ V z | v ∘ π = y}.Finite
  degree : ∀ z y, {v ∈ V z | v ∘ π = y}.ncard ≤ b
  covers : ∀ z, ‖z - x a (j i)‖ < R → ∃ v ∈ V z, v ∘ π = F.lineLift z

namespace FineSheet.AffineCover

theorem presentation [NumberField E] (H : F.AffineCover i E V π b)
    (hc : ∀ᶠ z in cofinite, {y ∈ PrimeChart.locus (N.prime a) | y (j i) = z}.Finite) :
    Nonempty (Curve.Presentation E V) := by
  apply H.affine.presentation_of_cofinite
  · apply infinite_of_mem_nhds (x a (j i))
    filter_upwards [ball_mem_nhds _ F.pos] with z hz
    obtain ⟨v,hv,_⟩ := H.covers z (by simpa only [mem_ball,dist_eq_norm] using hz)
    exact ⟨v,hv⟩
  filter_upwards [hc] with z hz
  refine (hz.biUnion (fun y _ => H.finite z y)).subset ?_
  intro v hv
  exact Set.mem_iUnion₂.mpr ⟨v ∘ π,H.target z v hv,hv,rfl⟩

theorem bound (H : F.AffineCover i E V π b) {z : ℂ} {v : Vec q} (hv : v ∈ V z)
    (he : v ∘ π = F.lineLift z) : FiberBound E z (F.lineLift z) v b := by
  rw [← he]
  apply fiberBound_of_finite_fiber (fun v => v ∘ π) _ (H.finite _ _) (H.degree _ _)
  intro σ hσ hz
  exact ⟨hz ▸ H.affine.stable hv σ hσ,rfl⟩

end FineSheet.AffineCover

variable {κ g C : ℝ}

def FineSheet.AffineSaving (F : N.FineSheet a j (fineRadius u κ a)) (i : Fin (dimension N.s))
    (ε : ℝ) (E : CoeffField) (V : ℂ → Set (Vec q)) (π : Fin n → Fin q) (b : ℕ) (S : Finset ℂ) : Prop :=
  S.Nonempty ∧ ∀ z ∈ S, ‖z-x a (j i)‖ < fineRadius u κ a ∧ N.OverFine κ j a (F.lineLift z) ∧
    (∃ v ∈ V z, v ∘ π = F.lineLift z) ∧ ∃ d h, ArithmeticCost (F.lineLift z) d h ∧
      ∀ v ∈ V z, v ∘ π = F.lineLift z → Curve.Bounds E z v S V b (h+(u a:ℝ)^ε) ((fineScale u κ a)^(1-ε))

theorem exists_affine_cover_returns (N : MaximalSystem L u x) {j : Fin (dimension N.s) ↪ Fin n}
    (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    (hm : ∀ i, Moderate L u g (fun a => x a i))
    (hj : IndependentResidue L u g (fun a => x a ∘ j)) (hκ : g < κ)
    (hd : dimension N.s = 1) (i : Fin (dimension N.s)) (hx : ∀ᶠ a in (L : Filter ℕ), ‖x a (j i)‖ ≤ C) :
    ∃ ε δ : ℝ, 0 < ε ∧ 0 < δ ∧ ∀ᶠ a in (L : Filter ℕ), ∀ (F : N.FineSheet a j (fineRadius u κ a))
      (E : CoeffField) [NumberField E], Gaussian.field ≤ E → (Module.finrank ℚ E:ℝ) ≤ fineScale u δ a →
        ∀ (q : ℕ) (V : ℂ → Set (Vec q)) (π : Fin n → Fin q) (b : ℕ), F.AffineCover i E V π b → ∀ B : ℕ,
          ∃ S : Finset ℂ, B ≤ S.card ∧ F.AffineSaving i ε E V π b S := by
  obtain ⟨ε,δ,he,hδ,h⟩ := N.exists_cover_returns hu hm hj hκ hd i hx
  refine ⟨ε,δ,he,hδ,?_⟩
  filter_upwards [h,N.cofinite_line_fibers hu hm hj hκ hd i] with a h hc F E hE hg hdeg q V π b H B
  letI := hE
  obtain ⟨S,hs,hn,h⟩ := h F E hg hdeg q V (H.presentation hc) B
  refine ⟨S,hs,hn,fun z hz => ?_⟩
  obtain ⟨hr,ho,d,t,hcost,hm⟩ := h z hz
  exact ⟨hr,ho,H.covers _ hr,d,t,hcost,fun v hv he => hm v hv b (H.bound hv he)⟩

end
end ZilberPink.Precision.Locus.MaximalSystem
