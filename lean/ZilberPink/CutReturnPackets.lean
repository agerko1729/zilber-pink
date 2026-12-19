import ZilberPink.CutReturnReached
import ZilberPink.LevelReturnFine

/-!
# Fine returns on an arithmetic curve in a prescribed region

The covering is pulled back to the regular open of the cut.
Sheet accessibility is computed on this pullback.
-/

namespace ZilberPink.Precision.Locus.MaximalSystem

open Coordinates Filter Metric Separation DiskMoments DiskMoments.FieldCover
open scoped Topology
noncomputable section

variable {n q a : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g κ : ℝ} {x : ℕ → Vec n}

open SheetReturns Set MvPolynomial RealSampling
variable {m : ℕ} {V : Set (Vec m)} {E : CoeffField} (N : MaximalSystem L u x) (ι : Fin m → Fin n)
    {P : ℕ → Finset (JetRing (n+n))}

def CutPackets (E : CoeffField) (V : Set (Vec m)) (P : ℕ → Finset (JetRing (n+n))) : Prop :=
  ∃ (f : JetRing n) (y : ℕ → Vec n) (B : MaximalSystem L u y) (r : ℕ → ℕ)
    (f' : JetRing n) (j : Fin (dimension B.s) ↪ Fin n),
    (∀ i, Moderate L u 0 (fun a => y a i)) ∧ Gap L u 0 y ∧ dimension B.s = min (dimension N.s) 1 ∧
    Subpower L r u ∧ (∀ e, f.coeff e ∈ E ∧ f'.coeff e ∈ E) ∧ IndependentResidue L u 0 (fun a => y a ∘ j) ∧
    ∀ κ > (0:ℝ), ∃ ε γ : ℝ, 0 < ε ∧ 0 < γ ∧ ∀ᶠ a in (L : Filter ℕ),
      let Q := insert (normTest f) (P a)
      N.prime a ≤ B.prime a ∧ MapsTo (fun w => w ∘ ι) (N.region a Q) V ∧
        Nonempty (B.FineSheet a j (fineRadius u κ a)) ∧
        (∀ F : B.FineSheet a j (fineRadius u κ a),
          MapsTo F.lift (ball (y a ∘ j) (fineRadius u κ a)) (N.reached a Q (Real.exp (-(r a:ℝ))))) ∧
        ∃ (A : CoeffField) (_ : NumberField A), Gaussian.field ≤ A ∧ E ≤ A ∧
          (Module.finrank ℚ A:ℝ) ≤ fineScale u γ a ∧
          ∀ (J : CoeffField) [NumberField J], (Module.finrank ℚ J:ℝ) ≤ fineScale u γ a →
            ∀ (q b : ℕ) (π : Fin m → Fin q) (C : CoordinateCover π b), C.base = V →
              ArithmeticPiece J C.total → (b:ℝ) ≤ fineScale u γ a → B.LevelPackets ι a j κ ε f' (A ⊔ J) C

theorem cut_returns [NumberField E] (hV : ArithmeticPiece E V)
    (hx : ∀ᶠ a in (L : Filter ℕ), x a ∘ ι ∈ V) (hu : Tendsto u (L : Filter ℕ) atTop)
    (hP : LowHeightList L u P) (hpos : ∀ᶠ a in (L : Filter ℕ), x a ∈ positive (P a)) :
    N.CutPackets ι E V P := by
  obtain ⟨f,hf,hl,hproj⟩ := hV.projection N hu ι hx
  let Q := fun a => insert (normTest f) (P a)
  have hp : ∀ᶠ a in (L : Filter ℕ), x a ∈ positive (Q a) := by
    filter_upwards [hproj,hpos] with a h hp p he
    rcases Finset.mem_insert.mp he with rfl | he
    · rw [normTest_eval]
      exact sq_pos_of_pos (norm_pos_iff.mpr h.1)
    exact hp _ he
  have hmap : ∀ᶠ a in (L : Filter ℕ), MapsTo (fun w => w ∘ ι) (N.region a (Q a)) V := by
    filter_upwards [hproj] with a h v hv
    apply h.2
    apply N.region_subset_open (Q a) f _ hv
    intro w hw
    have ht := hw.1.1 _ (Finset.mem_insert_self ..)
    rwa [normTest_eval,sq_pos_iff,norm_ne_zero_iff] at ht
  obtain ⟨y,B,r,hm,hg,hd,hr,hy,hh⟩ := N.exists_reached_curve hu (low_insert hu (low_normTest hu hl) hP) hp
  have hy' : ∀ᶠ a in (L : Filter ℕ), y a ∘ ι ∈ V := (hy.and hmap).mono fun _ h => h.2 h.1.2.1.target_mem
  obtain ⟨f',j,hf',hj,h⟩ := B.fine_level_packets ι hV hy' ⟨le_rfl,hu⟩ hm hg (.inl (hd.le.trans (min_le_right ..)))
  refine ⟨f,y,B,r,f',j,hm,hg,hd,hr,fun e => ⟨hf e,hf' e⟩,hj,fun κ hk => ?_⟩
  obtain ⟨ε,γ,he,hg,h⟩ := h κ hk
  refine ⟨ε,γ,he,hg,?_⟩
  filter_upwards [hy,hmap,hh κ hk,h] with a hy hm hh h
  exact ⟨hy.1,hm,h.1,hh j,h.2⟩

end
end ZilberPink.Precision.Locus.MaximalSystem
