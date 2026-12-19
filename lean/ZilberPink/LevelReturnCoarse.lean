import ZilberPink.LevelReturnProjection
import ZilberPink.LevelReturnPull
import ZilberPink.OrbitComponentReachable

/-!
# Coarse packets for every arithmetic level over a fixed base
-/

namespace ZilberPink.Precision.Locus.MaximalSystem

open Coordinates Filter Metric Separation DiskMoments DiskMoments.FieldCover
open scoped Topology
noncomputable section

variable {n q a : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g κ : ℝ} {x : ℕ → Vec n}
open SheetReturns Set MvPolynomial RealSampling
variable {m : ℕ} {V : Set (Vec m)} {E : CoeffField} (N : MaximalSystem L u x) (ι : Fin m → Fin n)

def CoarseLevels (a : ℕ) (V : Set (Vec m)) (P : Finset (JetRing (n+n))) (f : JetRing n) (r d : ℕ)
    {y : ℕ → Vec n} {M : MaximalSystem L u y} {j : Fin (dimension M.s) ↪ Fin n} {e D : ℕ}
    (B : M.CoarseBox j a e D) : Prop :=
  let W := (N.chart a).regularOpen f
  let U := ball (y a ∘ j) B.radius
  let S := N.region a (insert (normTest f) P)
  let T := N.reached a (insert (normTest f) P) (Real.exp (-(r:ℝ)))
  x a ∈ W ∧ MapsTo (fun v => v ∘ ι) W V ∧ MapsTo B.sheet.lift U T ∧
    ∃ (K : CoeffField) (_ : NumberField K), Gaussian.field ≤ K ∧ Module.finrank ℚ K ≤ d ∧
      ∀ (J : CoeffField) [NumberField J] (q : ℕ) (π : Fin m → Fin q) (b : ℕ) (C : CoordinateCover π b),
        C.base = V → ArithmeticPiece J C.total → ∃ hv : MapsTo (fun v => v ∘ ι) W C.base,
          let A := C.pullCoords hv
          ∃ hb : MapsTo B.sheet.lift U A.base, ∀ z : A.total, z.val ∘ Fin.castAdd q = x a →
            ∀ (p : BoxHilbert.Poly (K ⊔ J) (dimension M.s)), p ≠ 0 → B.JoinedPackets A hb S T z p

theorem coarse_level_packets [NumberField E] (hV : ArithmeticPiece E V)
    (hx : ∀ᶠ a in (L : Filter ℕ), x a ∘ ι ∈ V) (hu : Tendsto u (L : Filter ℕ) atTop)
    {P : ℕ → Finset (JetRing (n+n))} (hP : LowHeightList L u P) (hpos : ∀ᶠ a in (L : Filter ℕ), x a ∈ positive (P a)) :
    ∃ (f : JetRing n) (y : ℕ → Vec n) (M : MaximalSystem L u y) (r d : ℕ → ℕ),
      N.SeparatedAt 0 y ∧ N.prime =ᶠ[(L : Filter ℕ)] M.prime ∧ Subpower L r u ∧ Subpower L d u ∧
      ∀ s : ℕ → ℕ, Subpower L s u → ∃ (j : Fin (dimension M.s) ↪ Fin n) (D : ℕ → ℕ), Subpower L D u ∧
        ∀ᶠ a in (L : Filter ℕ), ∃ B : M.CoarseBox j a (max (s a) (r a)) (D a),
          N.CoarseLevels ι a V (P a) f (r a) (d a) B := by
  obtain ⟨f,hf,hl,hproj⟩ := hV.projection N hu ι hx
  let P' := fun a => insert (normTest f) (P a)
  have hP' : LowHeightList L u P' := low_insert hu (low_normTest hu hl) hP
  have hp : ∀ᶠ a in (L : Filter ℕ), x a ∈ positive (P' a) := by
    filter_upwards [hproj,hpos] with a h hp p he
    rcases Finset.mem_insert.mp he with rfl | he
    · rw [normTest_eval]
      exact sq_pos_of_pos (norm_pos_iff.mpr h.1)
    exact hp _ he
  obtain ⟨y,M,r,d,hy,hm,hr,hd,h⟩ := N.reachable_component_returns hu hP' hp
  refine ⟨f,y,M,r,fun a => d a * Module.finrank ℚ E,hy,hm,hr,hd.mul (subpower_const hu _),fun s hs => ?_⟩
  obtain ⟨j,D,hD,h⟩ := h s hs
  refine ⟨j,D,hD,?_⟩
  filter_upwards [h,hproj] with a h hproj
  obtain ⟨B,A,hA,hg,hdeg,hmap,h⟩ := h
  letI := hA
  let K := A ⊔ E
  letI : NumberField K := NumberField.of_module_finite ℚ _
  have hn (v) (hv : v ∈ N.region a (P' a)) : eval v f ≠ 0 := by
    have ht := hv.1.1 _ (Finset.mem_insert_self ..)
    rwa [normTest_eval,sq_pos_iff,norm_ne_zero_iff] at ht
  have h₀ := N.region_subset_open (P' a) f hn (hmap (mem_ball_self B.sheet.pos)).1.source_mem
  refine ⟨B,h₀,hproj.2,hmap,K,inferInstance,hg.trans le_sup_left,
    (IntermediateField.finrank_sup_le A E).trans (Nat.mul_le_mul_right _ hdeg),?_⟩
  intro J hJ q π b C hC hc
  letI := hJ
  let F := K ⊔ J
  letI : NumberField F := NumberField.of_module_finite ℚ _
  have hE : E ≤ F := (le_sup_right : E ≤ K).trans le_sup_left
  obtain ⟨hw,h⟩ := h F ((le_sup_left : A ≤ K).trans le_sup_left) f (fun e => hE (hf e)) hn
  have hv : MapsTo (fun v => v ∘ ι) ((N.chart a).regularOpen f) C.base := hC.symm ▸ hproj.2
  exact ⟨hv,h _ _ _ (C.pullCoords hv) rfl (CoordinateCover.arithmetic_pullCoords hw (hc.enlarge le_sup_right) ι)⟩

end
end ZilberPink.Precision.Locus.MaximalSystem
