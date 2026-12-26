import ZilberPink.Spectrum.Adelic.Completion
import ZilberPink.Spectrum.Adelic.Translations

/-!
# Closed rules for the complex extension of a price

To pass a rule to complex coefficients in §A9 of OpenAI,
*Adelic comparison for tensors and Hodge filtrations*, it
suffices to have a closed condition in each fixed format.
For direct sums the two input formats can differ.
-/

namespace ZilberPink.Spectrum.Adelic
open Local NumberField
noncomputable section
variable {K : Type*} [Field K] [NumberField K] [IsTotallyComplex K] (v : InfinitePlace K)

theorem dense_entries (I : Type*) : DenseRange (fun u : I → K => v.embedding ∘ u) :=
  DenseRange.piMap fun _ => dense_embedding v.embedding

variable {ι : Type}

theorem of_dense (A : Raw ι ℂ) {P : Raw ι ℂ → Prop}
    (hc : IsClosed {u | P (A.replace u)}) (hp : ∀ T : Raw ι K, P (T.mapField v.embedding)) :
    P A :=
  (dense_entries v A.Index).induction_on (p:=fun u => P (A.replace u)) A.val hc fun u => hp ⟨A.site,u⟩

variable [Fintype ι] [DecidableEq ι]

omit [IsTotallyComplex K] [DecidableEq ι] in
theorem map_diagonal (d : ℕ) :
    (Raw.diagonal d : Raw ι K).mapField v.embedding = Raw.diagonal d := by
  unfold Raw.mapField Raw.diagonal
  congr 1
  funext x
  simp only [map_sum,apply_ite,map_one,map_zero]

omit [IsTotallyComplex K] in
private theorem map_plus (A B : Raw ι K) :
    (A.plus B).mapField v.embedding = (A.mapField v.embedding).plus (B.mapField v.embedding) := by
  unfold Raw.mapField Raw.plus
  congr 1
  funext x
  simp only [map_add,map_sum,apply_ite,map_zero]

variable (Ψ : Raw ι ℂ → ℝ) (hc : ∀ A : Raw ι ℂ, Continuous (fun u : A.Index → ℂ => Ψ (A.replace u)))
include hc

private theorem continuous_plus (A B : Raw ι ℂ) :
    Continuous (fun u : (A.Index → ℂ) × (B.Index → ℂ) => Ψ ((A.replace u.1).plus (B.replace u.2))) := by
  classical
  let L : (A.Index → ℂ) × (B.Index → ℂ) → (A.plus B).Index → ℂ :=
    fun u => ((A.replace u.1).plus (B.replace u.2)).val
  suffices Continuous L from (hc (A.plus B)).comp this
  apply continuous_pi
  intro x
  change Continuous (fun u : (A.Index → ℂ) × (B.Index → ℂ) =>
    (∑ y : A.Index, if (fun i => Sum.inl (y i)) = x then u.1 y else 0) +
    (∑ y : B.Index, if (fun i => Sum.inr (y i)) = x then u.2 y else 0))
  apply Continuous.add <;> apply continuous_finsetSum <;> intro i _
  all_goals split_ifs <;> fun_prop

/-- An equality on tagged sums over the number field extends
in both coefficient arrays simultaneously. -/
theorem extend_direct {w : ℝ} (hw : 0 ≤ w) (φ : Raw ι K → ℝ)
    (hm : ∀ A, Ψ (A.mapField v.embedding) = φ A)
    (hd : ∀ A B, φ (A.plus B)^w = φ A^w + φ B^w) (A B : Raw ι ℂ) :
    Ψ (A.plus B)^w = Ψ A^w + Ψ B^w := by
  let P (u : (A.Index → ℂ) × (B.Index → ℂ)) :=
    Ψ ((A.replace u.1).plus (B.replace u.2))^w = Ψ (A.replace u.1)^w + Ψ (B.replace u.2)^w
  have h := Real.continuous_rpow_const hw
  have hp : IsClosed {u | P u} := isClosed_eq (h.comp (continuous_plus Ψ hc A B))
    (((h.comp (hc A)).comp continuous_fst).add ((h.comp (hc B)).comp continuous_snd))
  refine ((dense_entries v A.Index).prodMap (dense_entries v B.Index)).induction_on (p:=P) (A.val,B.val) hp ?_
  rintro ⟨x,y⟩
  let S : Raw ι K := ⟨A.site,x⟩
  let T : Raw ι K := ⟨B.site,y⟩
  change Ψ ((S.mapField v.embedding).plus (T.mapField v.embedding))^w =
    Ψ (S.mapField v.embedding)^w + Ψ (T.mapField v.embedding)^w
  rw [← map_plus,hm,hm,hm]
  exact hd S T

end
end ZilberPink.Spectrum.Adelic

/-!
## Placing complex tensors in the plane

Translation, grouping and the cost of moving a leg pass to
the complex extension by continuity. Shared labels retain
their exact values, so the direct sum rule has the scale of
the selected positions plus half the norm exponent.
-/

namespace ZilberPink.Spectrum.Adelic.Evaluation
open NumberField
noncomputable section
variable {K : Type*} [Field K] [NumberField K] [Scaling K] [IsTotallyComplex K]
    {W : Config ℂ → ℝ} {F : ModularFamily K W} {τ : ℝ}
    (z : Evaluation F τ) (ht : 0 < τ) (hw : ∀ D, 0 ≤ W D) (C : Config ℂ) (v : InfinitePlace K)

theorem complex_shift (hd : ∀ a b, W (Config.pair a b) = dist a b) (a : ℂ) (T : Raw C.leg ℂ) :
    (shift F hw hd τ a z).complexPrice ht hw C v T = z.complexPrice ht hw (C.move (· + a)) v T := by
  let U := shift F hw hd τ a z
  let D := C.move (· + a)
  refine of_dense v T (P:=fun X => U.complexPrice ht hw C v X = z.complexPrice ht hw D v X)
    (isClosed_eq (U.complex_continuous ht hw C v T) (z.complex_continuous ht hw D v T)) ?_
  intro X
  rw [U.complex_map,z.complex_map]
  rfl

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem complex_continuous_merge (f : ι → C.leg) (T : Raw ι ℂ) :
    Continuous (fun u : T.Index → ℂ => z.complexPrice ht hw C v (Raw.merge f (T.replace u))) :=
  (z.complex_continuous ht hw C v (Raw.merge f T)).comp
    (continuous_pi fun x => continuous_apply (Raw.mergeIndex f T x))

theorem complex_place {D : Config ℂ} (f : D.leg → C.leg) (hf : D.point = C.point ∘ f)
    (T : Raw D.leg ℂ) :
    z.complexPrice ht hw D v T = z.complexPrice ht hw C v (Raw.merge f T) := by
  refine of_dense v T (P:=fun X => z.complexPrice ht hw D v X = z.complexPrice ht hw C v (Raw.merge f X))
    (isClosed_eq (z.complex_continuous ht hw D v T) (z.complex_continuous_merge ht hw C v f T)) ?_
  intro X
  change z.complexPrice ht hw D v _ = z.complexPrice ht hw C v ((Raw.merge f X).mapField v.embedding)
  rw [z.complex_map,z.complex_map]
  exact z.place ht f hf (.inl v) X

theorem complex_move [Nontrivial ι] (hd : ∀ a b, W (Config.pair a b) = dist a b)
    (x y : ι → ℂ) (T : Raw ι ℂ) :
    z.complexPrice ht hw (Config.of y) v T ≤ z.complexPrice ht hw (Config.of x) v T *
      Real.exp (∑ i, dist (y i) (x i) * Real.log (Fintype.card (T.site i))) := by
  let P (X : Raw ι ℂ) := z.complexPrice ht hw (Config.of y) v X ≤ z.complexPrice ht hw (Config.of x) v X *
    Real.exp (∑ i, dist (y i) (x i) * Real.log (Fintype.card (X.site i)))
  let b := Real.exp (∑ i, dist (y i) (x i) * Real.log (Fintype.card (T.site i)))
  refine of_dense v T (P:=P) (isClosed_le (z.complex_continuous ht hw (Config.of y) v T)
    ((z.complex_continuous ht hw (Config.of x) v T).mul_const b)) ?_
  intro X
  unfold P
  rw [z.complex_map,z.complex_map]
  exact move F hw hd ht z x y X (.inl v)

theorem complex_label (S : Finset C.leg) [Nonempty ↥S] (d : ℕ) (hd : 0 < d) :
    z.complexPrice ht hw C v (Scaffold.label ℂ d S) = (d:ℝ)^labelWidth W τ C (.inl v) S := by
  have h : (Scaffold.label K d S).mapField v.embedding = Scaffold.label ℂ d S :=
    congrArg (Raw.merge (Subtype.val : ↥S → C.leg)) (map_diagonal v d)
  rw [← h,z.complex_map]
  exact z.label ht C (.inl v) S d hd

theorem complex_direct (S : Finset C.leg) [Nonempty ↥S] (A B : Raw ↥S ℂ) :
    let w := labelWidth W τ C (.inl v) S
    let Ψ := fun T : Raw ↥S ℂ => z.complexPrice ht hw C v (Raw.merge Subtype.val T)
    Ψ (A.plus B)^w⁻¹ = Ψ A^w⁻¹ + Ψ B^w⁻¹ := by
  let w := labelWidth W τ C (.inl v) S
  have hp : 0 < w := add_pos_of_nonneg_of_pos (hw _) (half_pos ht)
  let Ψ (T : Raw ↥S ℂ) := z.complexPrice ht hw C v (Raw.merge Subtype.val T)
  refine extend_direct v Ψ (z.complex_continuous_merge ht hw C v Subtype.val) (inv_nonneg.mpr hp.le)
    (fun T => z.price C (.inl v) (Raw.merge Subtype.val T))
    (fun T => z.complex_map ht hw C v (Raw.merge Subtype.val T)) ?_ A B
  intro X Y
  unfold w at hp
  simpa only [if_neg hp.ne'] using z.direct ht C (.inl v) S hw X Y

theorem complex_direct_full (A B : Raw C.leg ℂ) :
    let w := W C + τ/2
    let Ψ := z.complexPrice ht hw C v
    Ψ (A.plus B)^w⁻¹ = Ψ A^w⁻¹ + Ψ B^w⁻¹ := by
  have hp : 0 < W C + Parity.overhead (.inl v) (τ/2) := add_pos_of_nonneg_of_pos (hw C) (half_pos ht)
  refine extend_direct v _ (z.complex_continuous ht hw C v) (inv_nonneg.mpr hp.le)
    (z.price C (.inl v)) (z.complex_map ht hw C v) ?_ A B
  intro X Y
  simpa only [if_neg hp.ne'] using z.direct_full ht C (.inl v) hw X Y

end
end ZilberPink.Spectrum.Adelic.Evaluation
