import ZilberPink.DiskMomentsDegree
import ZilberPink.DiskMomentsReturns
import ZilberPink.FineDigits

/-!
# Lifting simultaneous returns to a full arithmetic locus
-/

namespace ZilberPink.Precision.Locus.MaximalSystem

open Coordinates Filter Metric Separation DiskMoments
open scoped Topology
noncomputable section

variable {n q a : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g κ : ℝ} {x : ℕ → Vec n}
    {N : MaximalSystem L u x} {j : Fin (dimension N.s) ↪ Fin n} {R : ℝ} {ι : Type}

def FineSheet.liftedHits (F : N.FineSheet a j R) (π : Fin n → Fin q) (T : ι → Set (Vec q)) (i : ι) :
    Set (Vec q) := {v ∈ T i | v ∘ π = F.lift (v ∘ π ∘ j)}

def FineSheet.DiskSaving (F : N.FineSheet a j R) (E : CoeffField) (T : ι → Set (Vec q)) (π : Fin n → Fin q)
    (U : Set (Vec (dimension N.s))) (b : ℕ) (A B : ℝ) (i₀ : ι) : Prop :=
  ∃ (P : Point E q) (d h : ℕ), P.val ∈ F.liftedHits π T i₀ ∧ P.val ∘ π ∘ j ∈ U ∧
    ArithmeticCost (P.val ∘ π) d h ∧
    ∀ (J : CoeffField) [NumberField J] (hj : P.field ≤ J) (i : ι),
      let μ := P.mass hj {v ∈ F.liftedHits π T i | v ∘ π ∘ j ∈ U}
      0 < μ ∧ h+A ≤ b*B*μ

theorem FineSheet.diskSaving_of_saving (F : N.FineSheet a j R) {E : CoeffField} (hE : Gaussian.field ≤ E)
    {T : ι → Set (Vec q)} {π : Fin n → Fin q} {U : Set (Vec (dimension N.s))} (hU : U ⊆ ball (x a ∘ j) R)
    {b c : ℕ} {A B : ℝ} {i₀ : ι} (hl : N.RelativeLift a j R c)
    {C : ℝ} (hc : (c:ℝ) ≤ C) (hs : Saving E (F.liftedHits π T) (π ∘ j) U b A C B i₀) : F.DiskSaving E T π U b A B i₀ := by
  obtain ⟨P,H,hP,hp,hH,h⟩ := hs
  have hf : P.val ∘ π ∈ PrimeChart.locus (N.prime a) := by rw [hP.2]; exact F.mem_locus (hU hp)
  obtain ⟨J,hJ,hj,hy,_,hh⟩ := hl P.field (P.val ∘ π) hf (hU hp) (fun i => (P.coord (π (j i))).property)
  letI := hJ
  refine ⟨P,Module.finrank ℚ J,c*(1+H),hP,hp,?_,?_⟩
  · refine ⟨J,hJ,hE.trans (P.level.trans hj),hy,le_rfl,?_⟩
    intro K hK hle v hv
    letI := hK
    apply hh K hle v hv H
    intro i
    have he : v (j i) = P.extend (hj.trans hle) (π (j i)) := Subtype.ext (congrFun hv (j i))
    rw [he]
    exact hH K (hj.trans hle) i
  intro K hK hle i
  letI := hK
  obtain ⟨h₁,h₂⟩ := h K hle i
  refine ⟨h₁,le_trans ?_ h₂⟩
  push_cast
  gcongr

theorem disk_returns_of_realization (N : MaximalSystem L u x) {j : Fin (dimension N.s) ↪ Fin n}
    (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop) (hm : ∀ i, Moderate L u g (fun a => x a i))
    (hj : IndependentResidue L u g (fun a => x a ∘ j)) (hκ : g < κ) :
    ∃ ε δ : ℝ, 0 < ε ∧ 0 < δ ∧ ∃ D : ℕ → ℕ, Subpower L D u ∧ ∀ᶠ a in (L : Filter ℕ),
      0 < D a ∧ N.FineDegree a j (fineRadius u κ a) (D a) ∧
      ∀ (F : N.FineSheet a j (fineRadius u κ a)) (p : DiskObstruction.ZPoly (dimension N.s)), p ≠ 0 →
        let U := ball (x a ∘ j) (fineRadius u κ a) ∩ principal p
        ∀ (q : ℕ) (E : CoeffField) [NumberField E], Gaussian.field ≤ E → (Module.finrank ℚ E:ℝ) ≤ fineScale u δ a →
          ∀ (ι : Type) (T : ι → Set (Vec q)) (π : Fin n → Fin q) (b e : ℕ),
            0 < e → e ≤ b*D a*Module.finrank ℚ E → Realizes E (F.liftedHits π T) (π ∘ j) U e →
            ∀ i₀, F.DiskSaving E T π U b (fineScale u ε a) ((fineScale u κ a)^(1-ε)) i₀ := by
  obtain ⟨ε,δ,he,hd,h⟩ := returns_of_realization hu (fun i => hm (j i)) hj hκ le_rfl
  obtain ⟨D,hD,hdeg⟩ := N.exists_fineDegree hu hm hj hκ
  obtain ⟨c,hc,hl⟩ := N.exists_relativeLift hu hm hj hκ
  have hδ : 0 < δ/2 := by linarith
  refine ⟨ε,δ/2,he,hδ,D,hD,?_⟩
  filter_upwards [h,hdeg,hl,subpower_fineScale hu.2 hδ hD zero_lt_one,subpower_fineScale hu.2 hd hc zero_lt_one,
    hu.2.eventually (eventually_ge_atTop 1)] with a h hdeg hl hD hc ha
  have h₀ : (1:ℝ) ≤ u a := Nat.one_le_cast.mpr ha
  have h₁ : (D a:ℝ) ≤ fineScale u (δ/2) a := by simpa using hD
  have h₂ : (c a:ℝ) ≤ fineScale u δ a := by simpa using hc
  refine ⟨hdeg.1,hdeg.2,?_⟩
  intro F p hp
  dsimp only
  intro q E fE hE hE' ι T π b e he he' hm i₀
  letI := fE
  have hr : (e:ℝ) ≤ b * (u a:ℝ)^δ := by
    calc
      _ ≤ b * (D a:ℝ) * (Module.finrank ℚ E:ℝ) := by exact_mod_cast he'
      _ ≤ b * fineScale u (δ/2) a * fineScale u (δ/2) a := by
        have : 0 ≤ fineScale u (δ/2) a := (Nat.cast_nonneg _).trans h₁
        gcongr
      _ = _ := by unfold fineScale; rw [mul_assoc,← Real.rpow_add (by linarith),add_halves]
  exact F.diskSaving_of_saving hE Set.inter_subset_left hl h₂
    (h (fineScale u κ a) le_rfl le_rfl p hp q E ι (F.liftedHits π T) (π ∘ j) b e ((u a:ℝ)^δ)
      he hr (Real.one_le_rpow h₀ hd.le) le_rfl hm i₀)

end
end ZilberPink.Precision.Locus.MaximalSystem
