import ZilberPink.ProjectPacketSheet
import ZilberPink.ProjectPacketAvoid

/-!
# Fine packets on covers of an affine curve in any marking

Finitely many exceptional parameters can be
discarded after the cover is given.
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

structure FineSheet.CoverFiber (F : N.FineSheet a j R) (i : Fin (dimension N.s))
    (V : ℂ → Set (Vec q)) (π : Fin n → Fin q) (b : ℕ) (z : ℂ) : Prop where
  target : ∀ v ∈ V z, v ∘ π ∈ PrimeChart.locus (N.prime a) ∧ v (π (j i)) = z
  finite : ∀ y, {v ∈ V z | v ∘ π = y}.Finite
  degree : ‖z - x a (j i)‖ < R → {v ∈ V z | v ∘ π = F.lineLift z}.ncard ≤ b
  covers : ‖z - x a (j i)‖ < R → ∃ v ∈ V z, v ∘ π = F.lineLift z

theorem FineSheet.AffineCover.coverFiber (h : F.AffineCover i E V π b) (z : ℂ) : F.CoverFiber i V π b z :=
  ⟨h.target z,h.finite z,fun _ => h.degree z _,h.covers z⟩

theorem FineSheet.witness_of_cover [NumberField E] (h : Curve.AffineOver E V)
    (hf : ∀ᶠ z in cofinite, F.CoverFiber i V π b z)
    (hc : ∀ᶠ z in cofinite, {y ∈ PrimeChart.locus (N.prime a) | y (j i) = z}.Finite) :
    Curve.Witness E V := by
  apply h.witness
  · have hi := infinite_of_mem_nhds (x a (j i)) (ball_mem_nhds _ F.pos)
    have hh : {z | ¬ F.CoverFiber i V π b z}.Finite := hf
    refine (hi.diff hh).mono ?_
    rintro z ⟨hz,hz'⟩
    have h := not_not.mp hz'
    obtain ⟨v,hv,_⟩ := h.covers (by simpa only [mem_ball,dist_eq_norm] using hz)
    exact ⟨v,hv⟩
  filter_upwards [hc,hf] with z hz hf
  refine (hz.biUnion (fun y _ => hf.finite y)).subset ?_
  intro v hv
  exact Set.mem_iUnion₂.mpr ⟨v ∘ π,hf.target v hv,hv,rfl⟩

theorem FineSheet.CoverFiber.bound {z : ℂ} (h : F.CoverFiber i V π b z) (ha : Curve.AffineOver E V)
    (hr : ‖z - x a (j i)‖ < R) {v : Vec q} (hv : v ∈ V z) (he : v ∘ π = F.lineLift z) : FiberBound E z (F.lineLift z) v b := by
  rw [← he]
  have hd : {x ∈ V z | x ∘ π = v ∘ π}.ncard ≤ b := by rw [he]; exact h.degree hr
  refine fiberBound_of_finite_fiber (fun v => v ∘ π) ?_ (h.finite _) hd
  intro σ hσ hz
  exact ⟨hz ▸ ha.stable hv σ hσ,rfl⟩

variable {κ g : ℝ}

theorem moderate_affine_cover_returns (N : MaximalSystem L u x) {j : Fin (dimension N.s) ↪ Fin n}
    (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    (hm : ∀ i, Moderate L u g (fun a => x a i))
    (hj : IndependentResidue L u g (fun a => x a ∘ j)) (hκ : g < κ)
    (hd : dimension N.s = 1) (i : Fin (dimension N.s)) :
    ∃ ε δ : ℝ, 0 < ε ∧ 0 < δ ∧ ∀ᶠ a in (L : Filter ℕ), ∀ (F : N.FineSheet a j (fineRadius u κ a))
      (E : CoeffField) [NumberField E], Gaussian.field ≤ E → (Module.finrank ℚ E:ℝ) ≤ fineScale u δ a →
        ∀ (q : ℕ) (V : ℂ → Set (Vec q)) (π : Fin n → Fin q) (b : ℕ), Curve.AffineOver E V →
          (∀ᶠ z in cofinite, F.CoverFiber i V π b z) → ∀ B : ℕ,
            ∃ S : Finset ℂ, B ≤ S.card ∧ F.AffineSaving i ε E V π b S := by
  obtain ⟨ε,δ,he,hδ,h⟩ := N.exists_witness_returns hu hm hj hκ hd i
  refine ⟨ε,δ,he,hδ,?_⟩
  filter_upwards [h,N.cofinite_line_fibers hu hm hj hκ hd i] with a h hc F E hE hg hdeg q V π b hv hf B
  letI := hE
  obtain ⟨D,hD⟩ := ConjugateSet.avoid_finite E hf
  obtain ⟨m,k,S,hk,hs,hn,h⟩ := h F E hg hdeg q V (FineSheet.witness_of_cover hv hf hc) (max B D)
  refine ⟨S,((le_max_left _ _).trans hk).trans hs.count,hn,fun z hz => ?_⟩
  obtain ⟨hr,ho,d,t,hcost,hm⟩ := h z hz
  have hz' := hD hs ((le_max_right _ _).trans hk) z hz
  exact ⟨hr,ho,hz'.covers hr,d,t,hcost,fun v h he => hm v h b (hz'.bound hv hr h he)⟩

end
end ZilberPink.Precision.Locus.MaximalSystem
