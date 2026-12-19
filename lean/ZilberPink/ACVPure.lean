import ZilberPink.ACVCluster
import ZilberPink.ACVConverge
import ZilberPink.ACVFormLimit

/-!
# The limiting splitting is polarized by the graded form
-/

namespace ZilberPink.Coordinates.WeightEstimate.Chains

open Matrix NormedSpace Filter PuncturedLine DiskMetric FiniteMonodromy
open scoped Topology Matrix.Norms.Elementwise

variable {r : ℕ} {w : ℤ} {a : Fin r → ℤ} {Q : Matrix (Fin r) (Fin r) ℚ} {H : ℂ → Mat r}
  {N : Mat r} (D : Chains N) (hr : ∀ σ : ℂ ≃+* ℂ, σ.mapMatrix N = N)

theorem polarized_limit {P : ℕ → Matrix (Fin r) (Fin r) ℚ} {F G : ℕ → Mat r} {B : Mat r}
    {l : Filter ℕ} [l.NeBot] {C : ℝ} (hc : 0 < C) (hd : B.det ≠ 0)
    (hP : Tendsto (fun n => (P n).map (algebraMap ℚ ℂ)) l (𝓝 (Q.map (algebraMap ℚ ℂ))))
    (hG : Tendsto G l (𝓝 B)) (he : ∀ᶠ n in l, ∀ p, piece a (G n) p = piece a (F n) p)
    (hb : ∀ᶠ n in l, Polarized w a (P n) (F n) ∧ ∀ u, D.normSq 1 u ≤ C * sq w a (P n) (F n) u) :
    Polarized w a Q B := by
  have hs (p : ℤ) (u : Vec r) (hu : u ∈ piece a B p) :
      ∃ U : ℕ → Vec r, Tendsto U l (𝓝 u) ∧ ∀ᶠ n in l, U n ∈ piece a (F n) p := by
    obtain ⟨v,hv,rfl⟩ := hu
    exact ⟨fun n => (G n).mulVec v,tendsto_action hG tendsto_const_nhds,
      he.mono fun n hn => (hn p) ▸ (show (G n).mulVec v ∈ piece a (G n) p from ⟨v,hv,rfl⟩)⟩
  have hr (p : ℤ) (u : Vec r) (hu : u ∈ piece a B p) : star u ∈ piece a B (w-p) := by
    obtain ⟨U,hU,hu⟩ := hs p u hu
    refine columns_limit hd hG hU.star ?_
    filter_upwards [he,hb,hu] with n he hb hu
    change star (U n) ∈ piece a (G n) (w-p)
    rw [he]
    exact hb.1.realForm _ _ hu
  have ho (p q : ℤ) (u v : Vec r) (hu : u ∈ piece a B p) (hv : v ∈ piece a B q) (h : p+q ≠ w) :
      pairing Q u v = 0 := by
    obtain ⟨U,hU,hu⟩ := hs p u hu
    obtain ⟨V,hV,hv⟩ := hs q v hv
    refine isClosed_singleton.mem_of_tendsto (tendsto_pairing hP hU hV) ?_
    filter_upwards [hu,hv,hb] with n hu hv hb
    exact hb.1.orthogonal _ _ _ _ hu hv h
  have hp (p : ℤ) (u : Vec r) (hu : u ∈ piece a B p) (hn : u ≠ 0) : 0 < energy w p Q u := by
    obtain ⟨U,hU,hu⟩ := hs p u hu
    have hE : Tendsto (fun n => energy w p (P n) (U n)) l (𝓝 (energy w p Q u)) :=
      (Complex.continuous_re.tendsto _).comp ((tendsto_pairing hP hU hU.star).const_mul _)
    have hv : D.normSq 1 u ≤ C * energy w p Q u := by
      refine le_of_tendsto_of_tendsto ((D.continuous_normSq.tendsto _).comp hU) (hE.const_mul _) ?_
      filter_upwards [hu,hb] with n hu hb
      rw [← sq_piece hb.1 hu]
      exact hb.2 _
    exact pos_of_mul_pos_right ((D.normSq_pos hn).trans_le hv) hc.le
  refine ⟨hd,det_ne_of_positive hd hr ho hp,?_,hr,ho,hp⟩
  intro i j
  have ht (i j) := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hP i) j
  apply (algebraMap ℚ ℂ).injective
  rw [map_mul]
  refine tendsto_nhds_unique (ht i j) (((ht j i).const_mul _).congr' ?_)
  filter_upwards [hb] with n hn
  change (algebraMap ℚ ℂ) _ * (algebraMap ℚ ℂ) _ = (algebraMap ℚ ℂ) _
  rw [← map_mul,← hn.1.parity]

theorem exists_pure_limit (h : Shift w a Q H (exp N)) (hn : IsNilpotent N)
    (L : Ultrafilter ℕ) (hL : (L:Filter ℕ) ≤ atTop) :
    ∃ (B : Mat r) (G : ℕ → Mat r), Polarized w a (D.gradedForm hr Q) B ∧
      Tendsto G (L:Filter ℕ) (𝓝 B) ∧ ∀ᶠ n in (L:Filter ℕ), ∀ p,
        step a (G n) p = step a (D.rescaled hr H n) p := by
  obtain ⟨C,hC,hb⟩ := D.rescaled_bounds hr h hn
  have hb' := hb.filter_mono hL
  obtain ⟨B,G,hd,hG,he⟩ := D.exists_cluster hC hb'
  have hs := he.and hb'
  refine ⟨B,G,D.polarized_limit (F := D.rescaled hr H) hC hd ((D.form_matrix_limit hr h hn).mono_left hL) hG ?_ ?_,hG,?_⟩
  · exact hs.mono fun _ hn => pieces_eq_of_parts hn.1.1 hn.2.1.basis hn.1.2
  · exact hb'.mono fun _ hn => ⟨hn.1,fun v => (hn.2 v).1⟩
  exact hs.mono fun _ hn => steps_eq_of_parts hn.1.1 hn.2.1.basis hn.1.2

end ZilberPink.Coordinates.WeightEstimate.Chains
