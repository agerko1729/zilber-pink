import ZilberPink.PermutedSpinNeutral
import ZilberPink.PermutedSpinAlgebra

/-!
# Local simultaneous normalization of the block discrepancies

The part of the discrepancy outside the blocks is locally
constant. Within each block, the trace determines the
remaining scalar after projective normalization.
-/

namespace ZilberPink.Fuchsian.SpinSquare.Permuted

open Matrix Coordinates Set Function Filter
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

open AffineLine PlaneVariation Infinitesimal DiskFlow
variable {r : ℕ} {P : Finset ℂ} {W : Variation (model P) r} {ι : Type} [Fintype ι]
variable {i : Space P} {δ : ArithmeticDerivation} {x : ℂ} {A B F D D' : ℂ → Mat r}

theorem shift_solution (E : Mat r) (hd : (F x).det ≠ 0) (hf : ∀ᶠ t in 𝓝 x, LinearAt A F t)
    (h₁ : ∀ᶠ t in 𝓝 x, SolvesAt A (arithVel δ A) B t) :
    ∃ B', (discrepancy δ F B' =ᶠ[𝓝 x] fun t => discrepancy δ F B t - E) ∧
      ∀ᶠ t in 𝓝 x, SolvesAt A (arithVel δ A) B' t := by
  let B' := fun t => B t + connect F F E t
  have hh := fundamental_near hd hf
  refine ⟨B',?_,?_⟩
  · filter_upwards [hh] with t ht
    have hu := isUnit_iff_ne_zero.mpr ht.1
    simp only [discrepancy,B',connect,add_mul,mul_sub,mul_add,mul_assoc,
      (F t).nonsing_inv_mul hu,(F t).nonsing_inv_mul_cancel_left _ hu,mul_one]
    abel
  filter_upwards [hh,h₁] with t ht hk
  refine (hk.add (ht.connects ht E)).congr_deriv ?_
  simp only [B',mul_add,add_mul]
  abel

namespace Blocks
variable (K : Blocks W ι)

def Pinned (i : Space P) (D : ℂ → Mat r) (x : ℂ) : Prop :=
  ∀ j, (∀ᶠ t in 𝓝 x, (K.part j).Traceless (D t)) ∧
    ∃ v, (K.part j).Live W i v x ∧ Neutral (K.part j).Q v (fun t => (K.part j).proj.l (D t)) x

theorem exists_pinned (hw : W.weight = 0) (hl : ∀ j, ∃ v, (K.part j).Live W i v x)
    (hF : ∀ᶠ t in 𝓝 x, AtSite W i F t ∧ Sample δ F B t)
    (hD : ∀ j, ∀ᶠ t in 𝓝 x, (K.part j).Traceless (discrepancy δ F B t - discrepancy δ F B x)) :
    ∃ E : Mat r, K.Pinned i (fun t => discrepancy δ F B t - E) x := by
  let D := discrepancy δ F B
  choose v hv using hl
  choose T hT using fun j => (hv j).exists_neutral hw hF
  let N := fun j => T j - (K.part j).proj.l (D x)
  let c := fun j => (N j).trace / 3
  let M := fun j => N j - c j • (1:Mat 3)
  have hz (j) : (M j).trace = 0 := by
    simp only [M,c,trace_sub,trace_smul,trace_one,Fintype.card_fin,smul_eq_mul]
    ring
  let E := D x + K.pack M
  refine ⟨E,fun j => ⟨?_,v j,hv j,(neutral_scalar (hT j) (c j)).congr (.of_forall fun t => ?_)⟩⟩
  · filter_upwards [hD j] with t ht
    change (K.part j).Traceless (D t - (D x + K.pack M))
    rw [←sub_sub]
    exact ht.sub (K.traceless_pack M j (hz j))
  change (K.part j).proj.l (D t) - T j + c j • (1:Mat 3) = (K.part j).proj.l (D t - E)
  rw [map_sub,show E = D x + K.pack M from rfl,map_add,K.project_pack]
  unfold M N
  abel

variable {K}

theorem Pinned.near (h : K.Pinned i D x) : ∀ᶠ t in 𝓝 x, K.Pinned i D t := by
  refine eventually_all.mpr fun j => ?_
  obtain ⟨hd,v,hv,hn⟩ := h j
  filter_upwards [hd.eventually_nhds,hv.near,hn.near] with t ht hu hm
  exact ⟨ht,v,hu,hm⟩

theorem Pinned.congr (h : K.Pinned i D x) (he : D =ᶠ[𝓝 x] D') : K.Pinned i D' x := by
  intro j
  obtain ⟨hd,v,hv,hn⟩ := h j
  refine ⟨?_,v,hv,hn.congr (he.mono fun t ht => congrArg (K.part j).proj.l ht)⟩
  filter_upwards [hd,he] with t ht h'
  rwa [←h']

end Blocks

end
end ZilberPink.Fuchsian.SpinSquare.Permuted
