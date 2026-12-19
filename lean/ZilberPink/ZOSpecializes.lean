import ZilberPink.ZLExact
import ZilberPink.TupleSpecialization
import ZilberPink.HomogeneousEquations

/-!
# Low representatives of an ordinary tuple

Every fixed algebraic relation at the ordinary center holds
on the implicit germ at the representative. No gap at the
ordinary tuple is needed.
-/

namespace ZilberPink.Precision

open Coordinates Filter MvPolynomial
open scoped Topology

variable {m : ℕ}

/-- The threshold may in particular be zero. -/
structure NearRepresentative (L : Ultrafilter ℕ) (u : ℕ → ℕ) (g : ℝ) (p : Vec m) (z : ℕ → Vec m) : Prop where
  scale : 0 ≤ g ∧ Tendsto u (L : Filter ℕ) atTop
  close : ∀ i, Negligible L u g (fun a => p i - z a i)
  gap : Gap L u g z

namespace NearRepresentative

variable {L : Ultrafilter ℕ} {u : ℕ → ℕ} {g : ℝ} {p : Vec m} {z : ℕ → Vec m}
    (h : NearRepresentative L u g p z)
include h

theorem tendsto : Tendsto z (L : Filter ℕ) (𝓝 p) := by
  apply tendsto_pi_nhds.mpr
  intro i
  simpa only [sub_sub_cancel,sub_zero] using
    (tendsto_const_nhds (x := p i)).sub ((h.close i).tendsto_zero h.scale)

theorem local_specializes (N : Locus.MaximalSystem L u z) :
    ∀ᶠ a in (L : Filter ℕ), ∀ᶠ w in 𝓝 (z a),
      Locus.values (N.p a) w - Locus.values (N.p a) (z a) ∈ Locus.free N.s →
        Specialization.Specializes p w := by
  let I := RingHom.ker (Specialization.value p)
  obtain ⟨E,hE⟩ := IsNoetherian.noetherian I
  have ht (q) (hq : q ∈ E) : ∀ᶠ a in (L : Filter ℕ), ∀ᶠ w in 𝓝 (z a),
      (∀ i ∈ N.s, eval w (N.p a i) = 0) → Specialization.value w q = 0 := by
    let Q := MvPolynomial.map (algebraMap (algebraicClosure ℚ ℂ) ℂ) q
    have hQ := lowHeight_const h.scale.2 (Chow.algebraic_map q)
    have he : eval p Q = 0 := by
      rw [show eval p Q = Specialization.value p q from eval_map _ _ _]
      exact (show q ∈ I from hE ▸ Submodule.subset_span hq)
    have hv := (hQ.eval h.scale (z := fun _ => p) (fun i => moderate_const h.scale (p i)) h.close).2
    have hn : Negligible L u g (fun a => eval (z a) Q) := by
      apply hv.neg.congr
      exact .of_forall fun a => by change -(eval p Q - eval (z a) Q) = _; rw [he,zero_sub,neg_neg]
    have hh := N.local_zero h.scale.2 (fun _ => Q) hQ (h.gap _ hQ hn)
    simpa only [Specialization.value,coe_eval₂Hom,Q,eval_map] using hh
  filter_upwards [(eventually_all_finset E).mpr ht,N.system.zero] with a ha hz
  filter_upwards [(eventually_all_finset E).mpr ha] with w hw hh
  have hx : ∀ i ∈ N.s, eval w (N.p a i) = 0 := fun i hi => (sub_eq_zero.mp (hh i hi)).trans (hz i hi)
  have he : I ≤ RingHom.ker (Specialization.value w) := by
    rw [← hE,Submodule.span_le]
    exact fun q hq => hw q hq hx
  exact he

theorem specializes : ∀ᶠ a in (L : Filter ℕ), Specialization.Specializes p (z a) := by
  obtain ⟨N⟩ := Locus.exists_maximalSystem h.scale.2 z
  exact (h.local_specializes N).mono fun _ ha => ha.self_of_nhds (by simp)

end NearRepresentative
end ZilberPink.Precision
