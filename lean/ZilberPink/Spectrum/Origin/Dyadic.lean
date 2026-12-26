import ZilberPink.CauchyGateConvergence
import ZilberPink.Spectrum.Origin.Intervals
import ZilberPink.Spectrum.Presentations.ArithmeticBounds
import ZilberPink.Spectrum.Reference.Heated

/-!
# Mode counts and exponential errors

For fixed replica count and positive cutoff, the dyadic mode
choice gives a positive error exponent in the units of the
sampled presentation. See Appendix A of the manuscript and
§H3 of OpenAI, *Adelic comparison for tensors and Hodge filtrations*.
-/

namespace ZilberPink.Spectrum.Origin
open Filter Thermal
noncomputable section

/-- The error exponent is positive for a positive lower bound δ. -/
theorem mode_error {τ δ : ℝ} {d : ℕ} (ht : 0 < τ) (h : δ ≤ τ * (d : ℝ)) :
    (1/2 : ℝ)^d ≤ Real.exp (-(δ * Real.log 2) / τ) := by
  rw [show (1/2 : ℝ) = Real.exp (-Real.log 2) by
    rw [Real.exp_neg,Real.exp_log (by norm_num),one_div], ← Real.exp_nat_mul,Real.exp_le_exp]
  apply (le_div_iff₀ ht).mpr
  simpa only [mul_neg,neg_mul,mul_assoc,mul_comm,mul_left_comm] using
    neg_le_neg (mul_le_mul_of_nonneg_right h (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)))

/-- Before the dyadic interval reaches one mode, use a single mode. -/
def modeExponent (n η r B : ℝ) : ℕ :=
  if h : 0 < temperature n B ∧ temperature n B ≤ η * Real.sqrt r then
    (dyadic_mode h.1 h.2).choose else 0

def modeCount (n η r B : ℝ) : ℕ := 2 ^ modeExponent n η r B

theorem modeCount_pos (n η r B : ℝ) : 0 < modeCount n η r B :=
  pow_pos (by norm_num) _

theorem mode_bounds {n η r : ℝ} (hn : 0 < n) (he : 0 < η) (hr : 0 < r) :
    ∀ᶠ B : ℝ in atTop,
      temperature n B * modeCount n η r B < 2 * η * Real.sqrt r ∧
      Real.sqrt n * (η * Real.sqrt r) ≤ temperature 1 B * modeCount n η r B := by
  filter_upwards [eventually_gt_atTop 0,
    (temperature_limit hn).eventually (gt_mem_nhds (mul_pos he (Real.sqrt_pos.mpr hr)))] with B hB hcut
  have h : 0 < temperature n B ∧ temperature n B ≤ η * Real.sqrt r :=
    ⟨temperature_pos hn hB,hcut.le⟩
  obtain ⟨hl,hu⟩ := (dyadic_mode h.1 h.2).choose_spec
  simp only [modeCount,modeExponent,dif_pos h,Nat.cast_pow,Nat.cast_ofNat]
  refine ⟨by simpa only [mul_assoc] using hu,?_⟩
  have hs := (div_eq_iff (Real.sqrt_pos.mpr hn).ne').mp (Adelic.replica_temperature hn B)
  rw [hs,mul_comm (temperature n B),mul_assoc]
  exact mul_le_mul_of_nonneg_left hl (Real.sqrt_nonneg n)

end
end ZilberPink.Spectrum.Origin

/-!
## The ideal permutation at a sampled place

The marked, numbered ideal has entries zero and one. Thus the
operator norm of the error is unchanged when one changes the
representative of the same infinite place.
-/

namespace ZilberPink.CauchyGate.WireProgram.Cloud
open Matrix NumberField Spectrum.Adelic
open scoped Matrix.Norms.L2Operator
noncomputable section

variable {I J : Type} [Fintype I] [DecidableEq I] [DecidableEq J]
    (d : ℕ) (e : Block I d ≃ J) (g h u : Equiv.Perm I)

local notation "P" => numbered d e g h (ideal d u)

theorem numbered_ideal_perm : ∃ f : Equiv.Perm J, P = f.permMatrix ℂ := by
  let a := e.symm.trans (bothRows d g)
  let b := e.symm.trans (bothRows d h)
  let s := (doubled d u)⁻¹
  refine ⟨(a.trans s).trans b.symm, ?_⟩
  rw [ideal_eq_perm]
  change (s.permMatrix ℂ).submatrix a b = _
  ext i j
  simp [Equiv.Perm.permMatrix, Equiv.symm_apply_eq]

variable {K : Type*} [Field K]

private theorem map_perm (f : Equiv.Perm J) (j : K →+* ℂ) :
    (f.permMatrix K).map j = f.permMatrix ℂ := by
  ext a b
  simp [Equiv.Perm.permMatrix, apply_ite]

theorem numbered_ideal_map (σ : ℂ →+* ℂ) : (P).map σ = P := by
  obtain ⟨f,hf⟩ := numbered_ideal_perm d e g h u
  rw [hf, map_perm]

variable [Fintype J]

theorem numbered_ideal_bounds : (P).det ≠ 0 ∧ ‖P‖ ≤ 1 ∧ ‖(P)⁻¹‖ ≤ 1 := by
  obtain ⟨f,hf⟩ := numbered_ideal_perm d e g h u
  rw [hf]
  have he : f.permMatrix ℂ * (f⁻¹).permMatrix ℂ = 1 := by
    rw [← permMatrix_mul, inv_mul_cancel, permMatrix_one]
  rw [inv_eq_right_inv he]
  exact ⟨det_ne_zero_of_right_inverse he, permMatrix_l2_opNorm_le f, permMatrix_l2_opNorm_le f⁻¹⟩

variable {d e g h u}

theorem numbered_approx {j : K →+* ℂ} {w : InfinitePlace K} (hw : InfinitePlace.mk j = w)
    {W : Matrix J J K} {t C : ℝ} (ha : Approx t C P (W.map j)) :
    Approx t C P (W.map w.embedding) := by
  obtain ⟨f,hf⟩ := numbered_ideal_perm d e g h u
  have he := norm_embedding j w hw (W - f.permMatrix K)
  simp only [Matrix.map_sub _ (map_sub _), map_perm, ← hf] at he
  exact ⟨ha.nonneg, ha.le_one, ha.one_le, ha.norm_le, he.le.trans ha.error⟩

end
end ZilberPink.CauchyGate.WireProgram.Cloud

/-!
## A common right factor for two column marks

Changing the column mark permutes the input in exactly the same
way for the arithmetic gate at any embedding and for every ideal.
-/

namespace ZilberPink.CauchyGate.WireProgram.Cloud
open Matrix
noncomputable section
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    {d : ℕ} {e : Block I d ≃ J} {g h₁ h₂ : Equiv.Perm I}
    {K : Type*} [Field K] {σ : K →+* ℂ} {W₁ W₂ : Matrix J J K}
    {V : Matrix (Block I d) (Block I d) ℂ}

theorem numbered_columns (hW₁ : W₁.map σ = numbered d e g h₁ V)
    (hW₂ : W₂.map σ = numbered d e g h₂ V) :
    ∃ ρ : Equiv.Perm J, (ρ.permMatrix ℂ).det ≠ 0 ∧
      (∀ j : K →+* ℂ, W₁.map j * ρ.permMatrix ℂ = W₂.map j) ∧
      ∀ u : Equiv.Perm I, numbered d e g h₁ (ideal d u) * ρ.permMatrix ℂ =
        numbered d e g h₂ (ideal d u) := by
  let a := e.symm.trans (bothRows d h₁)
  let b := e.symm.trans (bothRows d h₂)
  let ρ : Equiv.Perm J := a.trans b.symm
  have he (M : Matrix (Block I d) (Block I d) ℂ) :
      numbered d e g h₁ M * ρ.permMatrix ℂ = numbered d e g h₂ M := by
    rw [Equiv.Perm.permMatrix, PEquiv.mul_toMatrix_toPEquiv]
    ext i j
    change M _ (a (a.symm (b j))) = M _ (b j)
    simp only [a.apply_symm_apply, id_eq]
  refine ⟨ρ, ?_, ?_, fun u => he (ideal d u)⟩
  · exact det_ne_zero_of_right_inverse (B := (ρ⁻¹).permMatrix ℂ)
      (by rw [← permMatrix_mul, inv_mul_cancel, permMatrix_one])
  intro j
  have h := he V
  rw [← hW₁, ← hW₂, Equiv.Perm.permMatrix, PEquiv.mul_toMatrix_toPEquiv] at h
  rw [Equiv.Perm.permMatrix, PEquiv.mul_toMatrix_toPEquiv]
  ext r c
  exact congrArg j (σ.injective (congrArg (fun M => M r c) h))

end
end ZilberPink.CauchyGate.WireProgram.Cloud

/-!
## Tangent directions for sampled dyadic circuits

Work at a fixed replica count and positive cutoff, as in §2
of the manuscript. An admissible reading of the gate suffices,
even if it is the conjugate of the sampled representative.
-/

namespace ZilberPink.Spectrum.Presentation
open Filter CauchyGate CauchyGate.WireProgram NumberField Adelic Origin Thermal
open scoped Matrix.Norms.L2Operator Topology
noncomputable section
variable {α : Type*} {L : Ultrafilter α} {γ : Type} [Fintype γ]

namespace Reference
variable {P : Panel L γ} (D : Reference P) (a : γ) (U : ∀ i, Matrix (P.V i) (P.V i) ℂ)
    (hu : ∀ i, (U i).det ≠ 0)
local notation "T" => D.lattice
local notation "O" => D.origin
local notation "F" => D.gate a
local notation "G" => D.scales.changeOutputs P.V P.pos P.scale_dim U hu

/-- One forward estimate suffices when the ideal inverses are
contractions and the mode length grows at the specified rate. -/
theorem dyadic {δ C : ℝ} (hδ : 0 < δ) (m : α → ℕ)
    (hk : ∀ᶠ i in (L : Filter α), δ ≤ (P.read i).τ * (m i : ℝ))
    (he : ∀ᶠ i in (L : Filter α), ‖(U i)⁻¹‖ ≤ 1 ∧
      Approx ((1/2:ℝ)^(m i)) C (U i) ((P.read i).W a)) :
    D.stable a ∧ (G).map O = O ∧
      ∃ (H : (T).Tails O ((F).map O)) (K : (T).Tails O ((G).map O)),
        ∀ x, (T).tangentDist O ((F).rebased H x) ((G).rebased K x) = 0 := by
  letI (i : α) : Nonempty (P.V i) := ⟨⟨0,(P.read i).dim⟩⟩
  refine D.scales.robust P.V P.pos P.scale_dim D.wire D.neutral (fun i => (P.read i).W a)
    (fun i => (P.read i).hW a) U hu (c:=δ*Real.log 2) ?_
  refine ⟨mul_pos hδ (Real.log_pos (by norm_num)),he.mono (fun i h => ⟨h.2.norm_le,h.1⟩),C-1,?_⟩
  filter_upwards [hk,he] with i hi hj
  exact hj.2.error.trans (mul_le_mul_of_nonneg_left (mode_error (P.read i).positive hi)
    (sub_nonneg.mpr hj.2.one_le))

end Reference

namespace Layout
variable {K : Type} [Field K] [NumberField K] [Scaling K] [IsTotallyComplex K]
    {t : Scale} {B : α → ℕ} {n R : ℝ}
    (S : α → Layout K γ) (p : ∀ i, MatrixRun K t (B i))
    (hB : Tendsto B (L : Filter α) atTop) (hs : Small L B S)
    (hn : 0 < n) (hr : 0 < R) (z : ∀ i, (p i).experiment.Ω)
    (I : α → Type) [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
local notation "P" => panel S p hB hs hn hr z
variable (D : Reference (panel S p hB hs hn hr z))

/-- The forward conclusion of `Cloud.program_bounds` at a legal
embedding for each place. The approximation constant must be bounded at fixed
outer level and replica count. Marks are applied after doubling. -/
theorem dyadic_gate (a : γ) {η C : ℝ} (hη : 0 < η)
    (e : ∀ i, Cloud.Block (I i) (modeCount n η t.r (B i)) ≃ Fin (S i).d)
    (g h v : ∀ i, Equiv.Perm (I i)) :
    let m := fun i => modeCount n η t.r (B i)
    let U := fun i => Cloud.numbered (m i) (e i) (g i) (h i) (ideal (m i) (v i))
    let hU : ∀ i, (U i).det ≠ 0 := fun i => (Cloud.numbered_ideal_bounds (m i) (e i) (g i) (h i) (v i)).1
    let F := D.gate a
    let G := D.scales.changeOutputs (P).V (P).pos (P).scale_dim U hU
    let O := D.origin
    (∀ᶠ i in (L : Filter α), ∃ σ : K →+* ℂ, InfinitePlace.mk σ = (z i).1 ∧
        Approx ((1/2:ℝ)^(m i)) C (U i) (((S i).W a).map σ)) →
      F.map O = O ∧ G.map O = O ∧
        ∃ (H : D.lattice.Tails O (F.map O)) (J : D.lattice.Tails O (G.map O)),
          ∀ x, D.lattice.tangentDist O (F.rebased H x) (G.rebased J x) = 0 := by
  intro m U hU F G O he
  have hb := (tendsto_natCast_atTop_atTop.comp hB).eventually (mode_bounds hn hη t.r_pos)
  have hd := mul_pos (Real.sqrt_pos.mpr hn) (mul_pos hη (Real.sqrt_pos.mpr t.r_pos))
  apply D.dyadic a U hU (C:=C) hd m (hb.mono fun _ h' => h'.2)
  filter_upwards [he] with i hi
  obtain ⟨σ,hσ,hv⟩ := hi
  exact ⟨(Cloud.numbered_ideal_bounds (m i) (e i) (g i) (h i) (v i)).2.2,Cloud.numbered_approx hσ hv⟩

end Layout
end
end ZilberPink.Spectrum.Presentation

/-!
## An ideal lower bound for sampled midpoint distances

In each segment the same approximate gate must act on both
operands. The right endpoint can have an additional exact
factor. No convexity assertion about the logarithm of a
midpoint is used. See the reference lower bound in §2 of
the manuscript and OpenAI, *Adelic comparison*, §H3b.
-/

namespace ZilberPink.Spectrum.Presentation
open Filter
noncomputable section
variable {α : Type*} {L : Ultrafilter α} {γ : Type} [Fintype γ] {P : Panel L γ}

namespace Reference
variable (D : Reference P) (a b t : γ)

/-- Apply the common left factor after the right input mark. -/
theorem factor (W : ∀ i, Matrix (P.V i) (P.V i) ℂ) (hw : ∀ i, (W i).det ≠ 0)
    (he : ∀ i, (P.read i).W a * W i = (P.read i).W b) :
    (D.gate a).map ((D.scales.changeOutputs P.V P.pos P.scale_dim W hw).map (D.product t)) =
      D.endpoint b := by
  rw [D.endpoint_eq t b]
  have hh := Family.changeMap_mul (fun i => (P.read i).W a) W (fun i => (P.read i).hW a) hw
    (fun i => by rw [he]; exact (P.read i).hW b) (D.product t)
  simp only [he] at hh
  exact hh

end Reference

namespace ProductData
variable {a b : Bool → γ} (A : ProductData P a b)
local notation "D" => A.ref
local notation "T" => A.ref.lattice
local notation "O" => A.ref.origin
local notation "S" => A.ref.product (a false)
local notation "F" => fun j => A.ref.gate (a j)

theorem tangent_bound (G : Bool → (T).CallMap T) (v : Bool → (D).space)
    (hv : ∀ j, ((F) j).map (v j) = (D).endpoint (b j))
    (hc : ∀ j, ∃ (H : (T).Tails O (((F) j).map O)) (K : (T).Tails O ((G j).map O)),
      ∀ x, (T).tangentDist O (((F) j).rebased H x) ((G j).rebased K x) = 0) :
    ∃ (p : ∀ j, (T).Tails O ((G j).map S)) (q : ∀ j, (T).Tails O ((G j).map (v j))),
      let center := fun j => ((T).midpoints O).half (p j).point (q j).point
      (T).tangentDist O (center false) (center true) ≤ A.data.distance := by
  choose H K h using hc
  let J (j) : (T).Tails O (((F) j).map (v j)) := by
    rw [hv]
    exact A.data.right j
  let B j := ((F) j).pull (H j) (J j)
  let p j := (K j).trans ((G j).tails A.source)
  let q j := (K j).trans ((G j).tails (B j))
  have he j : (T).tangentDist O (A.data.segment j).center
      (((T).midpoints O).half (p j).point (q j).point) = 0 := by
    let x := ((T).midpoints O).half A.source.point (B j).point
    have hu : (A.data.segment j).center = ((F) j).rebased (H j) x := by
      unfold x
      rw [← Shifted.CallMap.rebased_half,Shifted.CallMap.rebased_point,Shifted.CallMap.rebased_point]
      apply congrArg₂ ((T).midpoints O).half
      · exact Shifted.Tails.point_congr _ _ ((D).endpoint_eq (a false) (a j))
      · exact Shifted.Tails.point_congr _ _ (hv j).symm
    rw [hu,show ((T).midpoints O).half (p j).point (q j).point = (G j).rebased (K j) x by
      unfold x
      rw [← Shifted.CallMap.rebased_half,Shifted.CallMap.rebased_point,Shifted.CallMap.rebased_point]]
    exact h j x
  exact ⟨p,q,(T).tangent_le_actual O (he false) (he true)⟩

end ProductData
end
end ZilberPink.Spectrum.Presentation

/-!
## Two column markings of a dyadic program

Within each segment the underlying matrix and final row marking
are common. The two column markings place its inputs. Only
the forward error estimate against the marked ideal, of order
2^(-d) at one representative of the sampled place, is needed
per segment. See §2 of the manuscript and
§§H3 and H9 of OpenAI, *Adelic comparison*.
-/

namespace ZilberPink.Spectrum.Presentation
open Filter CauchyGate CauchyGate.WireProgram NumberField Adelic Origin Thermal
open scoped Matrix.Norms.L2Operator Topology
noncomputable section
variable {α : Type*} {L : Ultrafilter α} {γ : Type} [Fintype γ]

namespace Layout
variable {K : Type} [Field K] [NumberField K] [Scaling K] [IsTotallyComplex K]
    {t : Scale} {B : α → ℕ} {n R : ℝ}
    (S : α → Layout K γ) (p : ∀ i, MatrixRun K t (B i))
    (hB : Tendsto B (L : Filter α) atTop) (hs : Small L B S)
    (hn : 0 < n) (hr : 0 < R) (z : ∀ i, (p i).experiment.Ω)
    (I : α → Type) [∀ i, Fintype (I i)] [∀ i, DecidableEq (I i)]
local notation "P" => panel S p hB hs hn hr z

variable {η : ℝ} (a b : Bool → γ)
local notation "d" => fun i => modeCount n η t.r (B i)
local notation "J" => fun i => Cloud.Block (I i) ((d) i)

/-- The two gates in each segment may differ by a column mark.
The exact equations can be verified at any one embedding.
The conclusion is in the padded completion with a common reference. -/
theorem marked_lower (hη : 0 < η) (A : ProductData P a b) (e : ∀ i, (J) i ≃ Fin (S i).d)
    (g h h' v : Bool → ∀ i, Equiv.Perm (I i))
    (he : ∀ j i, ∃ (σ : K →+* ℂ) (W : Matrix ((J) i) ((J) i) ℂ),
      ((S i).W (a j)).map σ = Cloud.numbered ((d) i) (e i) (g j i) (h j i) W ∧
      ((S i).W (b j)).map σ = Cloud.numbered ((d) i) (e i) (g j i) (h' j i) W) :
    let U : (Bool → ∀ i, Equiv.Perm (I i)) → Bool → ∀ i, Matrix ((P).V i) ((P).V i) ℂ := fun k j i =>
      Cloud.numbered ((d) i) (e i) (g j i) (k j i) (ideal ((d) i) (v j i))
    let hU : ∀ k j i, (U k j i).det ≠ 0 := fun k j i =>
      (Cloud.numbered_ideal_bounds ((d) i) (e i) (g j i) (k j i) (v j i)).1
    let G := fun k j => A.ref.scales.changeOutputs (P).V (P).pos (P).scale_dim (U k j) (hU k j)
    let T := A.ref.lattice
    let O := A.ref.origin
    let X := A.ref.product (a false)
    (∀ j, ∃ C, ∀ᶠ i in (L : Filter α), ∃ σ : K →+* ℂ, InfinitePlace.mk σ = (z i).1 ∧
      Approx ((1/2:ℝ)^((d) i)) C (U h j i) (((S i).W (a j)).map σ)) →
    ∃ (Q : ∀ j, T.Tails O ((G h j).map X)) (Q' : ∀ j, T.Tails O ((G h' j).map X)),
      let center := fun j => (T.midpoints O).half (Q j).point (Q' j).point
      T.tangentDist O (center false) (center true) ≤ A.data.distance := by
  intro U hU G T O X hc
  have hρ j i : ∃ W : Matrix ((P).V i) ((P).V i) ℂ, W.det ≠ 0 ∧
      ((P).read i).W (a j) * W = ((P).read i).W (b j) ∧ U h j i * W = U h' j i := by
    obtain ⟨σ,Y,h₁,h₂⟩ := he j i
    obtain ⟨ρ,hp,hh,hk⟩ := Cloud.numbered_columns h₁ h₂
    exact ⟨ρ.permMatrix ℂ,hp,hh (z i).1.embedding,hk (v j i)⟩
  choose W hw h₁ h₂ using hρ
  let Y j := (A.ref.scales.changeOutputs (P).V (P).pos (P).scale_dim (W j) (hw j)).map X
  have hb j : (A.ref.gate (a j)).map (Y j) = A.ref.endpoint (b j) :=
    A.ref.factor (a j) (b j) (a false) (W j) (hw j) (h₁ j)
  have hr' j : (G h j).map (Y j) = (G h' j).map X := by
    have hw' i : (U h j i * W j i).det ≠ 0 := by rw [h₂]; exact hU h' j i
    have hp := Family.changeMap_mul (U h j) (W j) (hU h j) (hw j) hw' X
    simp only [h₂] at hp
    exact hp
  have ht j : ∃ (H : T.Tails O ((A.ref.gate (a j)).map O)) (J' : T.Tails O ((G h j).map O)),
      ∀ x, T.tangentDist O ((A.ref.gate (a j)).rebased H x) ((G h j).rebased J' x) = 0 := by
    obtain ⟨C,hC⟩ := hc j
    exact (dyadic_gate S p hB hs hn hr z I A.ref (a j) hη e (g j) (h j) (v j) hC).2.2
  obtain ⟨Q,Q',hQ⟩ := A.tangent_bound (G h) Y hb ht
  let Q'' (j) : T.Tails O ((G h' j).map X) := by rw [←hr']; exact Q' j
  have hh j : (Q' j).point = (Q'' j).point := Shifted.Tails.point_congr _ _ (hr' j)
  exact ⟨Q,Q'',by simpa only [hh] using hQ⟩

end Layout
end
end ZilberPink.Spectrum.Presentation
