import ZilberPink.ArithmeticJets.Levels
import ZilberPink.ArithmeticJets.Heights
import ZilberPink.ArithmeticJets.FinitePlaces
import ZilberPink.ArithmeticJets.InfinitePlaces

/-!
# Uniform height slopes for arithmetic transport

Choose the field and offsets before the step lists, register and
truncation lengths. For ordinary centers the slope depends on their
heights, the punctures and the dyadic level.
-/

namespace ZilberPink.CauchyGate
open ArithmeticFrame.JetBound FrameTaylor Precision.LineApprox
noncomputable section

theorem log_levelCost (r m : ℕ) (hm : 0 < m) :
    Real.log (levelCost r m : ℝ) ≤ (r:ℝ)^2 * (2*(m:ℝ)+1) * Real.log 2 := by
  let M := Matrix (Fin r) (Fin r) (ZMod 2)
  have h : Nat.card Mˣ ≤ 2^(r^2) := by
    refine (Nat.card_le_card_of_injective (fun u : Mˣ => u.val) Units.val_injective).trans_eq ?_
    change Nat.card (Fin r → Fin r → ZMod 2) = _
    rw [Nat.card_fun,Nat.card_fun,Nat.card_fin,Nat.card_zmod,← pow_mul,pow_two]
  have hp : 0 < (Nat.card Mˣ : ℝ) := Nat.cast_pos.mpr Nat.card_pos
  have hh : Real.log (Nat.card Mˣ : ℝ) ≤ (r:ℝ)^2 * Real.log 2 := by
    calc
      _ ≤ Real.log ((2:ℝ)^(r^2)) := Real.log_le_log hp (by exact_mod_cast h)
      _ = _ := by rw [Real.log_pow,Nat.cast_pow]
  change Real.log (((Nat.card Mˣ)^3 * 4^(r^2*(m-1)) : ℕ) : ℝ) ≤ _
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,Nat.cast_ofNat,
    Real.log_mul (by positivity) (by positivity),Real.log_pow,Real.log_pow,
    show (4:ℝ) = 2^2 by norm_num,Real.log_pow,Nat.cast_mul,Nat.cast_pow,
    Nat.cast_sub (by omega : 1 ≤ m)]
  push_cast
  nlinarith only [hh]

variable {K L : FieldOfConstants} [NumberField K] [NumberField L]

/-- The coordinate contribution to the normalized slope. -/
def coordinateCost (p t : Finset K) : ℝ := Real.log 8 + ∑ x ∈ factors p t, absoluteHeight x

theorem coordinateCost_map (p t : Finset K) (σ : K →+* L) :
    coordinateCost (p.image σ) (t.image σ) = coordinateCost p t := by
  classical
  have he : factors (p.image σ) (t.image σ) = (factors p t).image σ := by
    ext z
    simp only [factors,Finset.mem_union,Finset.mem_image,Finset.mem_product,Prod.exists]
    constructor
    · rintro (⟨y,hy,h⟩ | ⟨_,_,⟨⟨a,ha,rfl⟩,⟨b,hb,rfl⟩⟩,rfl⟩)
      · exact ⟨y,Or.inl hy,h⟩
      exact ⟨_,Or.inr ⟨a,b,⟨ha,hb⟩,rfl⟩,by rw [map_inv₀,map_sub]⟩
    rintro ⟨_,(hy|⟨a,b,⟨ha,hb⟩,rfl⟩),rfl⟩
    · exact Or.inl ⟨_,hy,rfl⟩
    exact Or.inr ⟨_,_,⟨⟨a,ha,rfl⟩,⟨b,hb,rfl⟩⟩,by rw [map_inv₀,map_sub]⟩
  rw [coordinateCost,he,Finset.sum_image σ.injective.injOn,coordinateCost]
  simp_rw [absoluteHeight_map]

theorem coordinateCost_le (p t : Finset K) {H : ℝ}
    (hp : ∀ x ∈ p, absoluteHeight x ≤ H) (ht : ∀ x ∈ t, absoluteHeight x ≤ H) :
    coordinateCost p t ≤ Real.log 8 + t.card*H + p.card*t.card*(Real.log 2 + 2*H) := by
  unfold coordinateCost
  have he := factors_height_le p t
  have hs : (∑ x ∈ t, absoluteHeight x) ≤ t.card*H := by
    simpa using (Finset.sum_le_sum ht)
  have hu : (∑ x ∈ p, ∑ y ∈ t, (Real.log 2 + absoluteHeight x + absoluteHeight y)) ≤
      p.card*t.card*(Real.log 2+2*H) := by
    calc
      _ ≤ ∑ _ ∈ p, ∑ _ ∈ t, (Real.log 2 + 2*H) := Finset.sum_le_sum fun x hx =>
        Finset.sum_le_sum fun y hy => by linarith only [hp x hx,ht y hy]
      _ = _ := by simp only [Finset.sum_const,nsmul_eq_mul,mul_assoc]
  linarith only [he,hs,hu]
end
end ZilberPink.CauchyGate

namespace ZilberPink.CauchyGate
open FrameTaylor RiemannCover ArithmeticFrame NumberField Real
open scoped Matrix.Norms.L2Operator
noncomputable section
variable {P T : Finset ℂ} {n : ℕ} {M : Model P n} {G : Type} [Group G] [Finite G]
    {D : Deck M G} {h : M.IsArithmetic} {K : FieldOfConstants} [NumberField K]

/-- Simultaneous local bounds for a matrix and its inverse, and
the resulting bound after normalization by the field degree. -/
def PlaceBounds {L : FieldOfConstants} [NumberField L] (S : Finset L)
    (B : FinitePlace L → ℝ) (E C H : ℝ) (Q k d l : ℕ)
    {J : Type} [Fintype J] [DecidableEq J] (V : Matrix J J L) : Prop :=
  (∀ τ : L →+* ℂ,
    let F := log 8 + 3 * (k:ℝ) * (E + (4 * (d:ℝ) + 2 * (l:ℝ)) * log (8 * scale S (InfinitePlace.mk τ)))
    |log ‖V.map τ‖| ≤ F ∧ |log ‖(V⁻¹).map τ‖| ≤ F) ∧
  (∀ i j (v : FinitePlace L),
    let F := B v ^ (6*k) * (scale S v * (v (Q:L))⁻¹)^(6*(d+l)*k)
    v (V i j) ≤ F ∧ v (V⁻¹ i j) ≤ F) ∧
  operatorHeight V ≤ log 8 + k*C + 12 * (k:ℝ) * ((d:ℝ) + l) *
    (H + log (Q:ℝ))

/-- For one frame and a finite set of allowed centers, choose one
number field and placewise bounds before the register, path lists
or truncation lengths. Both matrix directions use the same bounds.
Q is an integer accounting for the radius loss. -/
def TransportBounds (A : Frame D h) (T : Finset ℂ) (p t : Finset K) (Q : ℕ) : Prop :=
  ∃ (L : FieldOfConstants) (_ : NumberField L) (hKL : K ≤ L)
    (b : FinitePlace L → ℝ) (E : ℝ) (C : ℝ),
    (∀ v, 1 ≤ b v) ∧ Function.HasFiniteMulSupport b ∧ 0 ≤ E ∧ 0 ≤ C ∧
    let e := (IntermediateField.inclusion hKL).toRingHom
    let S := factors (p.image e) (t.image e)
    ∀ (I : Type) [Fintype I] [DecidableEq I] (ρ : G →* Equiv.Perm I)
      (s u : List (Step M I)), (∀ a ∈ s, a.centers T) → (∀ a ∈ u, a.centers T) →
      ∀ k, s.length ≤ k → u.length ≤ k → ∀ d l,
      let U := gate (product A ρ d l s) (product A ρ d l u)
      ∃ V : Matrix (Modes I d ⊕ Modes I d) (Modes I d ⊕ Modes I d) L,
        V.map (algebraMap L ℂ) = U ∧ (V⁻¹).map (algebraMap L ℂ) = U⁻¹ ∧ V.det = 1 ∧
        PlaceBounds S b E C (coordinateCost p t) Q k d l V

private theorem algebraic (p : Finset K) (hp : ∀ z ∈ P, ∃ a ∈ p, (a:ℂ) = z) :
    ∀ z ∈ P, IsAlgebraic ℚ z := by
  intro z hz
  obtain ⟨a,_,rfl⟩ := hp z hz
  exact IsAlgebraic.algHom (algebraMap K ℂ).toRatAlgHom (Algebra.IsAlgebraic.isAlgebraic a)

variable [ConnectedSpace M.Ω] (A : Frame D h) (p t : Finset K)
  (hp : ∀ z ∈ P, ∃ x ∈ p, (x:ℂ) = z) (ht : ∀ z ∈ T, ∃ y ∈ t, (y:ℂ) = z)
  (hu : (T : Set ℂ) ⊆ PathCover.punctured P)

include hp ht hu

theorem bounds_of_radius {Q : ℕ} (hQ : 0 < Q) (hr : JetBound.Radius M T Q) :
    TransportBounds A T p t Q := by
  classical
  have hT := algebraic t ht
  obtain ⟨K₀,hK₀,hR⟩ := hr
  obtain ⟨K₁,N,hK₁,hN,_,hA⟩ := A.taylor hT
  obtain ⟨K₂,H,hK₂,hH,hg⟩ := gate_denominator A hT
  haveI := hK₀
  haveI := hK₁
  haveI := hK₂
  let L := (K ⊔ K₀) ⊔ (K₁ ⊔ K₂)
  haveI : NumberField L := NumberField.of_module_finite ℚ _
  have hKL : K ≤ L := le_sup_left.trans le_sup_left
  have h₀ : K₀ ≤ L := le_sup_right.trans le_sup_left
  have h₁ : K₁ ≤ L := le_sup_left.trans le_sup_right
  have h₂ : K₂ ≤ L := le_sup_right.trans le_sup_right
  let e := (IntermediateField.inclusion hKL).toRingHom
  let U := p.image e
  let W := t.image e
  have hp' (z) (hz : z ∈ P) : ∃ y ∈ U, (y:ℂ) = z := by
    obtain ⟨x,hx,he⟩ := hp z hz
    exact ⟨e x,Finset.mem_image_of_mem _ hx,he⟩
  have ht' (z) (hz : z ∈ T) : ∃ y ∈ W, (y:ℂ) = z := by
    obtain ⟨x,hx,he⟩ := ht z hz
    exact ⟨e x,Finset.mem_image_of_mem _ hx,he⟩
  let S := factors U W
  obtain ⟨b,hb,hf,hv⟩ := finite_offset A U W hp' ht' hQ (hR L h₀) hN
    (fun x hx i => (hA x hx i).mono h₁ dvd_rfl)
  haveI := FrameConjugate.finite_embeddings L
  choose σ hσ using FrameConjugate.exists_extension L
  choose E' hE' harch using fun τ => FrameConjugate.separated_arch A U W hp' ht' hu τ (σ τ) (hσ τ)
  obtain ⟨E,hmax⟩ := (Set.finite_range E').bddAbove
  have hE (τ) : E' τ ≤ E := hmax (Set.mem_range_self τ)
  have hE₀ : 0 ≤ E := (hE' (algebraMap L ℂ)).trans (hE _)
  obtain ⟨C,hC,hh⟩ := operator_height_le S hQ (fun _ => E) b (fun _ => hE₀) hb hf
  refine ⟨L,inferInstance,hKL,b,E,C,hb,hf,hE₀,hC,?_⟩
  dsimp only
  intro I _ _ ρ s u hs ht'' k hsk htk d l
  let Z := gate (product A ρ d l s) (product A ρ d l u)
  obtain ⟨hZ,hZ'⟩ := hg I ρ s u hs ht'' k hsk htk d l
  have ha : MatrixClears L H (6*(d+l)*k) Z := fun i j => integers_mono h₂ (hZ i j)
  have ha' : MatrixClears L H (6*(d+l)*k) Z⁻¹ := fun i j => integers_mono h₂ (hZ' i j)
  obtain ⟨V,he,hi,hd,_⟩ := FrameConjugate.lift_inverse hH (show Z.det = 1 from det_gate ..) ha ha'
  have hw (τ : L →+* ℂ) :
      let F := log 8 + 3 * (k:ℝ) * (E + (4 * (d:ℝ) + 2 * (l:ℝ)) * log (8 * scale S (InfinitePlace.mk τ)))
      |log ‖V.map τ‖| ≤ F ∧ |log ‖(V⁻¹).map τ‖| ≤ F := by
    rw [FrameConjugate.lift_map he (hσ τ),FrameConjugate.lift_map hi (hσ τ)]
    obtain ⟨h₁,h₂⟩ := harch τ I ρ s u hs ht'' k hsk htk d l
    let f := (4 * (d:ℝ) + 2 * (l:ℝ)) * log (8 * scale S (InfinitePlace.mk τ))
    have hh : log 8 + 3 * (k:ℝ) * (E' τ + f) ≤ log 8 + 3 * (k:ℝ) * (E + f) := by
      gcongr
      exact hE τ
    exact ⟨h₁.trans hh,h₂.trans hh⟩
  have hq (i j) (v : FinitePlace L) :=
    gate_place_slope A v (hb v) (hv v).1 (hv v).2.1 (hv v).2.2 ρ s u hs ht'' k hsk htk d l V he hi i j
  refine ⟨V,he,hi,hd,hw,hq,?_⟩
  rw [← coordinateCost_map p t e]
  exact hh k d l V (fun w => by simpa only [InfinitePlace.mk_embedding] using hw w.embedding) hq

/-- For arbitrary finite deck groups, the radius cost at finite
places is paid for by the cube of the group order. -/
theorem order_bounds : TransportBounds A T p t ((Nat.card G)^3) :=
  bounds_of_radius A p t hp ht hu (pow_pos Nat.card_pos _) (JetBound.radius_card D h (algebraic t ht))

/-- In rank r the normalized logarithmic slope in the two truncation
lengths grows at most linearly in the level exponent and the heights
of the punctures and centers. See log_levelCost and coordinateCost_le. -/
theorem dyadic_bounds {r m : ℕ} (hm : 0 < m)
    (a : G →* Matrix (Fin r) (Fin r) (ZMod (2^m))) (ha : Function.Injective a) :
    TransportBounds A T p t (JetBound.levelCost r m) :=
  bounds_of_radius A p t hp ht hu (JetBound.levelCost_pos ..)
    (JetBound.dyadic_radius D h (algebraic p hp) (algebraic t ht) hm a ha)

omit [ConnectedSpace M.Ω] in
/-- Start with an arbitrary monodromy representation modulo 2^m.
The arithmetic realization and the bounds use its image. -/
theorem exists_bounded_frame {z : PathCover.punctured P} {r m : ℕ} (hm : 0 < m)
    (ρ : Loops z →* (Matrix (Fin r) (Fin r) (ZMod (2^m)))ˣ) :
    ∃ (l : ℕ) (N : Model P l) (hN : N.IsArithmetic) (F : Deck N ρ.range)
      (x : N.layer z) (U : Frame F hN),
      PathConnectedSpace N.Ω ∧ N.HasConjugates ∧
      (∀ a, (N.permutes z a x).val = F.act (ρ.rangeRestrict a)⁻¹ x.val) ∧
      (∀ y, augmentation _ (U.value y) = 1 ∧ augmentation _ (U.inverse y) = 1) ∧
      TransportBounds U T p t (JetBound.levelCost r m) := by
  obtain ⟨l,N,hN,F,x,U,hc,hg,hx,hf⟩ :=
    exists_normal_frame (algebraic p hp) ρ.rangeRestrict ρ.rangeRestrict_surjective
  haveI := hc
  let a := (Units.coeHom (Matrix (Fin r) (Fin r) (ZMod (2^m)))).comp ρ.range.subtype
  exact ⟨l,N,hN,F,x,U,hc,hg,hx,hf,dyadic_bounds U p t hp ht hu hm a
    (fun _ _ he => Subtype.ext (Units.ext he))⟩

end
end ZilberPink.CauchyGate
