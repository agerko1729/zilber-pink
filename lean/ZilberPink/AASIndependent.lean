import ZilberPink.AAOTest
import ZilberPink.ZLProject

/-!
# Independent coordinates modulo negligible values

Choose a largest set of coordinates on which no nonzero low
polynomial sequence is negligible. Each remaining coordinate
then satisfies a low equation up to negligible error.
-/

namespace ZilberPink.Precision

open Filter Coordinates MvPolynomial

variable {n d : ℕ} {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {x : ℕ → Vec n}

def IndependentResidue (L : Ultrafilter ℕ) (u : ℕ → ℕ) (g : ℝ) (x : ℕ → Vec n) : Prop :=
  ∀ p : ℕ → MvPolynomial (Fin n) ℂ, LowHeight L u p →
    Negligible L u g (fun a => eval (x a) (p a)) → ∀ᶠ a in (L : Filter ℕ), p a = 0

theorem IndependentResidue.select (hi : IndependentResidue L u g x) (j : Fin d ↪ Fin n) :
    IndependentResidue L u g (fun a => x a ∘ j) := by
  intro p hp hn
  have he := hi _ (hp.rename j) (by simpa only [eval_rename] using hn)
  exact he.mono fun a ha => (rename_eq_zero_iff_of_injective _ j.injective).mp ha

theorem independentResidue_empty (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop) (x : ℕ → Vec 0) :
    IndependentResidue L u g x := by
  intro p hp he
  obtain ⟨c,hc,h⟩ := hp.coefficients hu
  have hv (a) : eval (x a) (p a) = (p a).coeff 0 := by
    conv_lhs => rw [(p a).eq_C_of_isEmpty,eval_C]
  have hm : Moderate L u g (fun a => (eval (x a) (p a))⁻¹) := by
    apply hc.of_norm_le
    filter_upwards [h] with a ha
    rw [hv]
    exact (ha 0).2
  by_contra hn
  apply (not_negligible_iff_inv hu).mpr ⟨?_,hm⟩ he
  filter_upwards [Ultrafilter.eventually_not.mpr hn] with a ha hz
  exact ha (by rw [(p a).eq_C_of_isEmpty,← hv,hz,map_zero])

theorem exists_independent_residue (hu : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop) (x : ℕ → Vec n) :
    ∃ (d : ℕ) (j : Fin d ↪ Fin n), IndependentResidue L u g (fun a => x a ∘ j) ∧
      ∀ i ∉ Set.range j, ∃ f : ℕ → MvPolynomial (Fin (d+1)) ℂ, LowHeight L u f ∧
        (∀ᶠ a in (L : Filter ℕ), f a ≠ 0) ∧
        Negligible L u g (fun a => eval (Fin.cons (x a i) (x a ∘ j)) (f a)) := by
  classical
  let H := fun d => ∃ j : Fin d ↪ Fin n, IndependentResidue L u g (fun a => x a ∘ j)
  let d := Nat.findGreatest H n
  have h₀ : H 0 := ⟨⟨Fin.elim0,fun a => a.elim0⟩,independentResidue_empty hu _⟩
  obtain ⟨j,hj⟩ : H d := Nat.findGreatest_spec (Nat.zero_le n) h₀
  refine ⟨d,j,hj,fun i hi => ?_⟩
  let e : Fin (d+1) ↪ Fin n := ⟨Fin.cons i j,Fin.cons_injective_iff.mpr ⟨hi,j.injective⟩⟩
  have he : d+1 ≤ n := by simpa using Fintype.card_le_of_injective _ e.injective
  have hn : ¬ IndependentResidue L u g (fun a => x a ∘ e) :=
    fun hg => (Nat.lt_succ_self d).not_ge (Nat.le_findGreatest he (show H (d+1) from ⟨e,hg⟩))
  unfold IndependentResidue at hn
  simp only [not_forall] at hn
  obtain ⟨p,hp,hv,hp'⟩ := hn
  refine ⟨p,hp,Ultrafilter.eventually_not.mpr hp',hv.congr (.of_forall fun a => ?_)⟩
  dsimp only
  rw [show x a ∘ e = Fin.cons (x a i) (x a ∘ j) from Fin.comp_cons ..]

end ZilberPink.Precision
