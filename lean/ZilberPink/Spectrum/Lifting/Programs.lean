import ZilberPink.Spectrum.Boundary.Grid
import ZilberPink.Spectrum.Lifting.Entries
import ZilberPink.Spectrum.FieldExtension

/-!
# Blocked sums with coefficients over an extension field

The maps themselves have integral entries over the ground field.
The two real bounds are for the number of summands and the size
of each scalar, separately.
-/

namespace ZilberPink.Spectrum.Lift
open scoped NumberField
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {K L : Type*} [Field K] [Field L] [Algebra K L]
    (D Y : Raw ι K) {n : ℕ} (s : List (List (Fin n))) (d : ℕ) (F : Finset (𝓞 K))

def Sim (r b : ℝ) (z : (D.power n).Index → L) : Prop :=
  ∃ (t : ℕ) (a : Fin t → L) (H : Fin t → Raw.Maps D Y n),
    (t:ℝ) ≤ r ∧ (∀ j (v : L →+* ℂ), ‖v (a j)‖ ≤ b) ∧
    (∀ j, Raw.Factors s d F (H j)) ∧
    ∀ x, z x = ∑ j, a j * algebraMap K L (Raw.response (H j) x)

variable {D Y s d F} {r b : ℝ} {z : (D.power n).Index → L}

theorem Sim.zero (hr : 0 ≤ r) : Sim D Y s d F r b (fun _ => (0:L)) :=
  ⟨0, Fin.elim0, Fin.elim0, by simpa using hr, fun j => j.elim0, fun j => j.elim0, by simp⟩

theorem Sim.mono (h : Sim D Y s d F r b z) {d' F' r' b'}
    (hd : d ≤ d') (hf : F ⊆ F') (hr : r ≤ r') (hb : b ≤ b') : Sim D Y s d' F' r' b' z := by
  obtain ⟨t, a, H, h₁, h₂, h₃, he⟩ := h
  refine ⟨t, a, H, h₁.trans hr, fun i v => (h₂ i v).trans hb, fun i => ?_, he⟩
  obtain ⟨P, hp, hl, M, hm, hM⟩ := h₃ i
  exact ⟨P, hp, fun j => (hl j).trans hd, M, fun j k x y => hf (hm j k x y), hM⟩

theorem Sim.scale (h : Sim D Y s d F r b z) {c : L} {B : ℝ}
    (hc : ∀ v : L →+* ℂ, ‖v c‖ ≤ B) : Sim D Y s d F r (B*b) (fun x => c*z x) := by
  obtain ⟨t, a, H, h₁, h₂, h₃, he⟩ := h
  refine ⟨t, fun i => c*a i, H, h₁, fun i v => ?_, h₃, ?_⟩
  · rw [map_mul, norm_mul]
    exact mul_le_mul (hc v) (h₂ i v) (norm_nonneg _) ((norm_nonneg _).trans (hc v))
  intro x
  simp only [he, Finset.mul_sum, mul_assoc]

theorem Sim.sum {α : Type*} [Fintype α] (z : α → (D.power n).Index → L)
    (hs : ∀ i, Sim D Y s d F r b (z i)) :
    Sim D Y s d F (Fintype.card α * r) b (fun x => ∑ i, z i x) := by
  classical
  choose t a H h₁ h₂ h₃ he using hs
  let I := Σ i, Fin (t i)
  let e := (Fintype.equivFin I).symm
  refine ⟨Fintype.card I, fun j => a (e j).1 (e j).2, fun j => H (e j).1 (e j).2, ?_,
    fun j => h₂ _ _, fun j => h₃ _ _, fun x => ?_⟩
  · simpa [I] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => h₁ i)
  rw [e.sum_comp (fun l : I => a l.1 l.2 * algebraMap K L (Raw.response (H l.1 l.2) x))]
  simp only [I, Fintype.sum_sigma, he]

end
end ZilberPink.Spectrum.Lift

/-!
## Boundary outputs of integral maps over the extension
-/

namespace ZilberPink.Spectrum.Lift
open scoped NumberField
noncomputable section
variable {ι τ : Type} {K L : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]
    [Field K] [Field L] [Algebra K L] (φ : ι → τ) (D : Raw ι K) (R : Raw τ K)
    {n : ℕ} (P : Blocks n)

/-- Coordinates of the same entry with the hidden sites included. -/
def pad (x : (D.power n).Index) : ((Raw.merge φ D).power n).Index :=
  fun _ j k => x k.val j

omit [Fintype τ] in
theorem pad_val (x : (D.power n).Index) :
    ((Raw.merge φ D).power n).val (pad φ D x) = (D.power n).val x := rfl

omit [Field K] in
theorem pad_card : Fintype.card (Raw.merge φ D).Index = Fintype.card D.Index :=
  Fintype.card_congr (Raw.mergeIndex φ D)

theorem pad_class (u : ((Raw.merge φ D).power n).Index → K) :
    Tensor.place φ (Tensor.ofRaw {D.power n with val := u ∘ pad φ D}) =
      Tensor.ofRaw {(Raw.merge φ D).power n with val := u} := by
  apply Tensor.eq_iff.mpr
  let e (i : τ) : ((j : {j // φ j = i}) → Fin n → D.site j.val) ≃
      (Fin n → (j : {j // φ j = i}) → D.site j.val) :=
    ⟨fun f k j => f j k, fun f j k => f k j, fun _ => rfl, fun _ => rfl⟩
  refine Raw.same_of_val e fun x => congrArg u ?_
  funext i j k
  obtain ⟨a, rfl⟩ := k
  rfl

def on (T : Entry (Raw.merge φ D) R P → 𝓞 L) (v : (R.power n).Index → K)
    (x : (D.power n).Index) : L :=
  action (Raw.merge φ D) R P (fun j => (T j:L)) (fun y => algebraMap K L (v y)) (pad φ D x)

/-- An individual ordinary contraction supplies a closure in the
retained output format even if the individual maps are singular. -/
def applyBlock (l : ℕ) (M : Raw.Maps (Raw.merge φ D) R l) (v : (R.power l).Index → K)
    (x : (D.power l).Index) : K :=
  ( {R.power l with val := v} : Raw τ K ).eval (fun i y => (M i (pad φ D x i) y:K))

theorem restrict_block (l : ℕ) (M : Raw.Maps (Raw.merge φ D) R l) (v : (R.power l).Index → K) :
    Tensor.place φ (Tensor.ofRaw {D.power l with val := applyBlock φ D R l M v}) ≤
      Tensor.ofRaw {R.power l with val := v} := by
  let z (x : ((Raw.merge φ D).power l).Index) :=
    ( {R.power l with val := v} : Raw τ K ).eval (fun i y => (M i (x i) y:K))
  rw [show applyBlock φ D R l M v = z ∘ pad φ D from rfl, pad_class]
  exact Tensor.restricts.mpr ⟨fun i x y => M i x y, fun _ => rfl⟩

end
end ZilberPink.Spectrum.Lift

/-!
## Uniformity needed of the selected inputs

The factor 4^q reserves space for the signed expansion on q chunks.
One set of simulation parameters works at every place and for every
coarsening with the prescribed bounds, including different
coarsenings in different summands.
-/

namespace ZilberPink.Spectrum.Lift
open scoped NumberField
noncomputable section
variable {ι τ : Type} {K : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]
    [Field K]

def High (L : Type*) [Field L] [Algebra K L] (φ : ι → τ) (D Y : Raw ι K) (R : Raw τ K)
    {Ω : Type*} (V : Ω → ∀ n, (R.power n).Index → K) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ k₀ : ℕ, ∃ k ≥ k₀, ∀ F : Finset (𝓞 L),
    ∃ (b : ℝ) (d N : ℕ) (G : Finset (𝓞 K)), ∀ n ≥ N, ∀ s : List (List (Fin n)),
      ∀ P : Blocks n, P.coarsens s → (∀ j, k ≤ P.length j ∧ P.length j ≤ 3*k) →
      ∀ i (T : Entry (Raw.merge φ D) R P → 𝓞 L), (∀ j, T j ∈ F) →
      Sim D Y s d G (Real.exp (ε*n) / 4^P.q) (Real.exp (b*n)) (on φ D R P T (V i n))

end
end ZilberPink.Spectrum.Lift
