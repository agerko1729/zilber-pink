import ZilberPink.Spectrum.Square.Estimates
import ZilberPink.Spectrum.Local.Lattice

/-!
# Height exclusion from the square estimates

This proves the implication in §§A3, A5 and A6 of OpenAI,
*Adelic comparison for tensors and Hodge filtrations*. It
takes a form of the estimates in §A4 as a premise.
Square.Amplification supplies it on a minimal modular plane.
-/

namespace ZilberPink.Spectrum.Square
open Tensor NumberField Filter Scaled
noncomputable section
universe u
variable {ι κ : Type} {K : Type u} [Fintype ι] [DecidableEq ι] [Nontrivial ι]
  [Fintype κ] [DecidableEq κ] [Nontrivial κ]
  [Field K] [NumberField K] [Scaling K] [IsTotallyComplex K]

omit [Nontrivial ι] [NumberField K] [Scaling K] [IsTotallyComplex K] in
theorem live (p : Points ι K) {X : Tensor ι K} (hX : 1 ≤ X) (j : ℕ) : X^j ≠ 0 := by
  obtain ⟨f,hf,_⟩ := p.property
  have hx : 0 < f X := zero_lt_one.trans_le (by simpa using hf _ _ hX)
  intro he
  have hz := congrArg f he
  rw [map_pow,map_zero] at hz
  exact (pow_pos hx _).ne' hz

variable (f : Tensor κ K →+* ℝ) {V w : ℝ} (A : Finset (FinitePlace K))

/-- A balanced tile cannot satisfy the square estimates.
In particular, the transfer only needs positivity of the width
of the retained configuration, not of the individual exponents. -/
theorem excludes (hA : ∀ v : FinitePlace K, v (2:K) < 1 → v ∈ A) (hw : 1 ≤ w)
    {T : Raw κ K} {α : ℚ} (hT : BalancedTile f V w (Finset.univ.disjSum A) T α)
    (ha : ∀ e z, Amplifies f V w A T e z) : False := by
  classical
  let Ω := InfinitePlace K ⊕ ↥A
  have hv (v : Ω) : Lift.toPlace v ∈ Finset.univ.disjSum A := by
    cases v <;> simp [Lift.toPlace]
  choose e z hs hz hmix hnorm using fun v : Ω => hT.split (Lift.toPlace v) (hv v)
  obtain ⟨ι,_,_,_,W,h,M,p,U,hW,hh,hM,hp,hU,hpU,hG⟩ := ha e z
  obtain ⟨s⟩ := Tensor.bounded.boundaryTest p hU hpU hW hh hM
  obtain ⟨C,hC,hCi⟩ := Tensor.integral_rep s.C
  obtain ⟨X,hX,_⟩ := Tensor.integral_rep s.D
  obtain ⟨Y,hY,hYi⟩ := Tensor.integral_rep s.Y
  have hx : ofRaw X ≠ 0 := by simpa [hX] using live p s.D_one 1
  obtain ⟨D,hXD,hD₁⟩ := Raw.unit_rep X ((nonzero_iff X).mp hx)
  have hD : ofRaw D = s.D := (hX.trans (Tensor.eq_iff.mpr hXD)).symm
  apply s.reference.not_ge
  apply hp
  rw [← hD,hY,blocked_mk]
  refine Raw.unbatch hD₁ hYi fun u hu c => ?_
  let B : ℝ := Fintype.card D.Index
  obtain ⟨b,hb⟩ := Finite.exists_le (fun v : Ω => Real.log ((Scaled.placesNorm (Lift.toPlace v)).norm C))
  obtain ⟨k,hk⟩ := exists_nat_gt b
  obtain ⟨J,⟨τ,β,_,_,_,_,X',r,g,i,hS⟩,hL,hJ⟩ :=
    ((hG (1/((s.m:ℝ)+1)) (by positivity)).and_eventually
      ((Lift.grid_small A c B).and (eventually_gt_atTop k))).exists
  have hj : 0 < J := lt_of_le_of_lt (Nat.zero_le _) hJ
  let S : TileFamily ι τ κ β K := ⟨X',T,r,g,i⟩
  let t := Fintype.card (Fin s.m × β)
  let a : (Fin s.m × β) ≃ Fin t := Fintype.equivFin _
  have ht : (J:ℝ)^2/2 ≤ t := by
    refine hS.many.trans (Nat.cast_le.mpr ?_)
    simpa [t] using Nat.le_mul_of_pos_left (Fintype.card β) s.m_pos
  let R := S.array a C J
  let Q (v : Ω) := Lift.selected (S.base C J s.m) (S.locations a) T (e v) (z v) α
  have hdim : (Fintype.card (D.power J).Index:ℝ) ≤ Real.exp (B*J) := by
    rw [Raw.card_power_index, Nat.cast_pow, mul_comm, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp B)) _
  have hR := S.extract_array C J s hW hS.nonzero a D hC.symm hD hS.lower
  have hout (v : FinitePlace K) (hv' : v ∉ A) := array_integral S C a J v hS.integral hCi
    (hT.outside (.inr v) (by simpa using hv'))
  have hbase (v : Ω) := base_norm S C s.m J (Lift.toPlace v) (hS.norm_le v)
    ((hb v).trans (hk.le.trans (Nat.cast_le.mpr hJ.le)))
  have hlow := hL (S.base C J s.m) (S.locations a) T e z α ht hA hout hs hbase hnorm
  have hY' : ofRaw (Y.power J) ≠ 0 := by rw [Tensor.power,← hY]; exact live p s.Y_one J
  have hstrict (v : Ω) : Lift.StrictGrid S.retained (D.power J) (Y.power J)
      (S.base C J s.m) (S.locations a) T (e v) (z v) α := S.strict_grid s C D Y a (e v) (z v) hC.symm hY.symm
    hW hj hw hS.size_le hS.card_le (hS.upper v) hT.pos hT.lt_one (hz v) (hmix v)
  refine ⟨J,hj,fun b' => Lift.transfer r (D.power J) (Y.power J) R A Q
    (integral_power Y hYi J) hR (c*J) hdim hlow ?_ hu b'⟩
  intro L _ _ _
  exact Lift.grid_high L r (D.power J) (Y.power J) (S.base C J s.m) (S.locations a) T e z α hY' hstrict

/-- Height exclusion has no hypothesis of a subexponential lift
or a bounded number of algebraic coefficients. It takes as input
a square estimate for each nonzero tile and its alternatives. -/
theorem height (hf : MonotoneMap (· ≤ ·) f) (hV : 0 < V) (hw : 1 ≤ w)
    (X : Regular κ K) (s : Finset (Places K)) (hs : atInfinity K ⊆ s)
    (hA : ∀ v : FinitePlace K, v (2:K) < 1 → Sum.inr v ∈ s)
    (hout : ∀ v ∉ s, (Scaled.placesNorm v).norm X.val ≤ 1)
    (hG : ∀ T, ofRaw T ≠ 0 → ∀ e z, Amplifies f V w s.toRight T e z) :
    Local.HeightExclusion f Scaled.placesNorm Scaled.weight X s 0 := by
  classical
  by_contra h
  obtain ⟨T,α,hT⟩ := exists_balanced_tile f hf V hV w hw X s hs hout h
  have he : Finset.univ.disjSum s.toRight = s := by
    ext v
    cases v with
    | inl v => simp [hs (show Sum.inl v ∈ atInfinity K by simp [atInfinity])]
    | inr v => simp
  exact excludes f s.toRight (fun v hv => by simpa using hA v hv) hw (he.symm ▸ hT) (hG T hT.nonzero)

end
end ZilberPink.Spectrum.Square

/-!
## Plane placements and the adelic product inequality

Use injective integer placements in the square hypothesis. The
same height estimate then holds at all positive-width placements,
including those in which some of the sites coincide.
-/

namespace ZilberPink.Spectrum.Square
open Tensor NumberField Local MeasureTheory
noncomputable section
variable {κ : Type} {K : Type*} [Fintype κ] [DecidableEq κ] [Nontrivial κ]
  [Field K] [NumberField K] [Scaling K] [IsTotallyComplex K]
  {W : Config ℂ → ℝ} (G : ModularFamily K W)
  (hw : ∀ C, 0 ≤ W C) (hd : ∀ x y, W (Config.pair x y) = dist x y)
  (hdil : ∀ (t : ℝ), 0 ≤ t → ∀ C x, G.prices (C.move (t • ·)) x = t * G.prices C x)

/-- The allowance w depends on the positions, before choosing a
tile, its decompositions or the finite places. -/
def LatticeEstimates (o : κ) : Prop :=
  ∀ g : κ → ℂ, g o = 0 → Function.Injective g →
    (∀ i, ∃ x y : ℤ, (g i).re = x ∧ (g i).im = y) → 0 < W (Config.of g) →
    ∃ w : ℝ, 1 ≤ w ∧ ∀ (A : Finset (FinitePlace K)) (T : Raw κ K), ofRaw T ≠ 0 →
      ∀ e z, Amplifies (G.eval (Config.of g)) (W (Config.of g)) w A T e z

variable (o : κ) (hG : LatticeEstimates G o) (f : κ → ℂ) (hp : 0 < W (Config.of f))

include hw hd hdil hG hp

theorem plane_height (X : Regular κ K) (s : Finset (Places K))
    (hs : Finset.univ.disjSum (above K Nat.prime_two) ⊆ s)
    (hout : ∀ v ∉ s, (Scaled.placesNorm v).norm X.val ≤ 1) :
    HeightExclusion (G.eval (Config.of f)) Scaled.placesNorm Scaled.weight X s 0 := by
  refine G.height_of_injective_lattice hw hd hdil o _ _ X s 0 ?_ f hp
  intro g hg hi hl hpos
  obtain ⟨w,h₁,h₂⟩ := hG g hg hi hl hpos
  apply height (G.eval (Config.of g)) (fun _ _ h => G.mono _ _ _ (blocked_of_le h))
    hpos h₁ X s _ _ hout (h₂ s.toRight)
  · intro v hv
    cases v with
    | inl v => exact hs (by simp)
    | inr v => simp [atInfinity] at hv
  intro v hv
  apply hs
  have hv' : v ∈ above K Nat.prime_two := by
    rw [above,Set.Finite.mem_toFinset]
    exact hv.ne
  simpa using hv'

/-- A single probability law works for every tensor at these
positions and every admissible finite place set. Here q is the
exponent of the local norm. -/
theorem plane_distribution (q : ℝ) (hq : 0 < q) (hq' : q < 1) :
    let P := G.eval (Config.of f)
    let Ω := Samples (costsAt P Scaled.placesNorm q)
    letI := borel Ω
    ∃ μ : ProbabilityMeasure Ω, ∀ (X : Regular κ K) (s : Finset (Places K)),
      Finset.univ.disjSum (above K Nat.prime_two) ⊆ s → (∀ v ∉ s, (Scaled.placesNorm v).norm X.val ≤ 1) →
      0 ≤ ∫ ψ, ∑ v ∈ s, Scaled.weight v * (Real.log ((ψ v).value X) - geometric P q X)
        ∂(μ : Measure Ω) := by
  let P := G.eval (Config.of f)
  let Ω := Samples (costsAt P Scaled.placesNorm q)
  borelize Ω
  obtain ⟨μ,hμ⟩ := product_distribution P Scaled.placesNorm Scaled.weight
    (fun _ _ h => G.mono _ _ _ (blocked_of_le h)) hq hq' (fun v => (Scaled.weight_pos v).le)
    (Finset.univ.disjSum (above K Nat.prime_two)) (fun _ => 0) (by simp)
    (plane_height G hw hd hdil o hG f hp)
  exact ⟨μ,fun X s hs hout => by simpa only [zero_mul] using hμ X s hs hout⟩

end
end ZilberPink.Spectrum.Square
