import ZilberPink.FineGap
import ZilberPink.ABIRecenter

/-!
# Uniform selection on all sections over the fine polydisk
-/

namespace ZilberPink.Precision.Locus

open Filter Metric Coordinates Separation MvPolynomial
open scoped Topology
noncomputable section

variable {n : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {x : ℕ → Vec n}
    (N : MaximalSystem L u x)

namespace MaximalSystem

def OverFine (κ : ℝ) (j : Fin (dimension N.s) ↪ Fin n) (a : ℕ) (w : Vec n) : Prop :=
  ∃ (F : N.FineSheet a j (fineRadius u κ a)) (t : Vec (dimension N.s)),
    t ∈ ball (x a ∘ j) (fineRadius u κ a) ∧ w = F.lift t

variable {N} {κ : ℝ} {j : Fin (dimension N.s) ↪ Fin n} {y : ℕ → Vec n}

theorem eventually_on_fine {P : ℕ → Vec n → Prop}
    (h : ∀ y : ℕ → Vec n, N.FineReturn κ j y → ∀ᶠ a in (L : Filter ℕ), P a (y a)) :
    ∀ᶠ a in (L : Filter ℕ), ∀ w, N.OverFine κ j a w → P a w := by
  classical
  by_contra hn
  have ht := Ultrafilter.eventually_not.mpr hn
  push Not at ht
  let S := fun a w => N.OverFine κ j a w ∧ ¬ P a w
  let y a := if h : ∃ w, S a w then h.choose else x a
  have he : ∀ᶠ a in (L : Filter ℕ), S a (y a) := by
    filter_upwards [ht] with a ha
    have ha' : ∃ w, S a w := ha
    simpa only [y,dif_pos ha'] using ha'.choose_spec
  obtain ⟨_,h,h'⟩ := (he.and (h y (he.mono fun _ h => h.1))).exists
  exact h.2 h'

theorem FineReturn.recenter (h : N.FineReturn κ j y) (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    (hm : ∀ i, Moderate L u g (fun a => x a i)) (hg : Gap L u g x) (hκ : g < κ) :
    ∀ᶠ a in (L : Filter ℕ), (∀ i ∈ N.s, eval (y a) (N.p a i) = 0) ∧
      ∃ C : Chart N.s (N.p a) (y a), C.prime = N.prime a := by
  obtain ⟨M⟩ := exists_maximalSystem hu.2 y
  have he := h.prime hu hm hg hκ M
  filter_upwards [he,N.recenter_prime M hu hm hg ((negligibleNorm_vec hu).mp (h.negligible hu hκ)) he] with a h hh
  rwa [h]

end MaximalSystem
end
end ZilberPink.Precision.Locus
