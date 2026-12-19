import ZilberPink.FinePrime
import ZilberPink.AASIndependent
import ZilberPink.AAEDominance

/-!
# Gap and prime on all fine returns
-/

namespace ZilberPink.Precision.Locus

open Filter Metric Coordinates Separation MvPolynomial
open scoped Topology
noncomputable section

variable {n : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {x : ℕ → Vec n}
    (N : MaximalSystem L u x)

namespace MaximalSystem

def FineReturn (κ : ℝ) (j : Fin (dimension N.s) ↪ Fin n) (y : ℕ → Vec n) : Prop :=
  ∀ᶠ a in (L : Filter ℕ), ∃ (F : N.FineSheet a j (fineRadius u κ a)) (t : Vec (dimension N.s)),
    t ∈ ball (x a ∘ j) (fineRadius u κ a) ∧ y a = F.lift t

variable {N} {κ : ℝ} {j : Fin (dimension N.s) ↪ Fin n} {y : ℕ → Vec n}
    (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop)
    (hm : ∀ i, Moderate L u g (fun a => x a i)) (hg : Gap L u g x) (hκ : g < κ)

include hg in
theorem independent_of_sheet (hu : Tendsto u (L : Filter ℕ) atTop) {R : ℕ → ℝ}
    (h : ∀ᶠ a in (L : Filter ℕ), Nonempty (N.FineSheet a j (R a))) :
    IndependentResidue L u g (fun a => x a ∘ j) := by
  intro p hp hn
  have he : ∀ᶠ a in (L : Filter ℕ), rename j (p a) ∈ (N.prime a).asIdeal := by
    apply (N.low_iff hu (hp.rename j)).mpr
    simpa only [eval_rename] using (hg.select j) p hp hn
  filter_upwards [h,he] with a ha ht
  obtain ⟨F⟩ := ha
  change p a ∈ (PrimeSpectrum.comap (rename j).toRingHom (N.prime a)).asIdeal at ht
  rw [F.contraction] at ht
  exact ht

include hu hm hg in
theorem independent_fine_sheets (N : MaximalSystem L u x) :
    ∃ j : Fin (dimension N.s) ↪ Fin n, IndependentResidue L u g (fun a => x a ∘ j) ∧
      ∀ κ : ℝ, g < κ → ∀ᶠ a in (L : Filter ℕ), Nonempty (N.FineSheet a j (fineRadius u κ a)) := by
  obtain ⟨j,hj⟩ := N.exists_fine_sheets hu hm hg
  exact ⟨j,independent_of_sheet hg hu.2 (hj (g+1) (by linarith)),hj⟩

namespace FineReturn

variable (h : N.FineReturn κ j y)
include h hu hκ

theorem displacement (C : ℝ) : ∀ᶠ a in (L : Filter ℕ), dist (y a) (x a) ≤ Real.exp (-C * fineScale u κ a) := by
  filter_upwards [h,fineRadius_le hu.2 (hu.1.trans_lt hκ) C (2*dimension N.s)] with a ha hb
  obtain ⟨F,t,ht,he⟩ := ha
  rw [he]
  exact (F.displacement ht).trans hb

theorem negligible : NegligibleNorm L u g (fun a => x a - y a) := by
  refine ⟨κ,hκ,?_⟩
  filter_upwards [h.displacement hu hκ 1] with a ha
  rw [dist_comm,dist_eq_norm] at ha
  simpa only [Complex.norm_real,norm_norm,neg_one_mul,fineScale] using ha

include hm hg

theorem gap : Gap L u g y := by
  apply N.gap_of_negligible_delta hu hm hg (h.negligible hu hκ)
  filter_upwards [h] with a ha
  obtain ⟨F,t,ht,he⟩ := ha
  rw [he]
  exact (N.delta_iff F.center_equations _).mpr (F.equations _ ht)

theorem prime (M : MaximalSystem L u y) : N.prime =ᶠ[(L : Filter ℕ)] M.prime :=
  N.eq_of_residue M hu hm hg (h.gap hu hm hg hκ) ((negligibleNorm_vec hu).mp (h.negligible hu hκ))

end FineReturn
end MaximalSystem
end
end ZilberPink.Precision.Locus
