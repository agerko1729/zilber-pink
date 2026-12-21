import ZilberPink.BKUSupportTransport
import ZilberPink.BKUSupportRigid

/-!
# Local frames after changing the mark on a punctured line
-/

namespace ZilberPink.Fuchsian.Realization

open Filter Set Coordinates AffineLine PlaneVariation Infinitesimal
open scoped Topology Matrix.Norms.Frobenius
noncomputable section

variable {P : Finset ℂ} {r : ℕ} {A : ℂ → Mat r} {V : Variation (model P) r}
    (R : Realization V A) (x : Space P)

/-- The two frames differ on the entire germ by the actual transport
matrix of a short path. -/
theorem eventually_transport_frame :
    ∀ᶠ t in 𝓝 (coord x), ∃ (y : Space P) (γ : Path ((model P).point x) ((model P).point y)),
      coord y = t ∧ R.C x =ᶠ[𝓝 t] fun u => R.C y u * (V.transportChange γ).l := by
  obtain ⟨U,hU,hp,hpath⟩ := (model P).exists_local_paths_in_open (smooth P) isOpen_univ univ_nonempty
    (V.openPatch x x (V.covers x))
  have hh := (line_curve P).near (coord_notMem x) (by rw [line_coord]; exact hU.and (R.overlap x))
  filter_upwards [hh,eventually_eventually_nhds.mpr (R.equation_near x),
    P.finite_toSet.isClosed.isOpen_compl.eventually_mem (coord_notMem x)] with t ht he hn
  let y := line P t
  obtain ⟨γ,hγ⟩ := hpath x ⟨hU.self,mem_univ _⟩ y ⟨ht.1,mem_univ _⟩
  have ha : V.transportChange γ = V.transition (V.covers y) (hp ht.1) * V.transition (V.covers x) (V.covers x) :=
    V.transportChange_in γ (fun t => (hγ t).1) (V.covers x) (hp ht.1)
  rw [V.transition_self,mul_one] at ha
  have hyt : coord y = t := coord_line hn
  refine ⟨y,γ,hyt,linear_eq_germ (R.analytic_connection hn) (he.mono fun _ h => h.2) ?_ ?_⟩
  · have hu := R.equation_near y
    rw [hyt] at hu
    exact hu.mono fun _ h => (h.2.mul_const _).congr_deriv (mul_assoc ..)
  have h : R.C y (coord y) * (V.transportChange γ).l = R.C x (coord y) := by
    rw [ha]
    exact ht.2 (hp ht.1)
  rw [hyt] at h
  exact h.symm

theorem conjugation_recenter {y : Space P} (e : RationalChange r) (S : Mat r)
    (h : R.C x =ᶠ[𝓝 (coord y)] fun u => R.C y u * e.l) :
    R.conjugation x S =ᶠ[𝓝 (coord y)] R.conjugation y (e.act S) := by
  filter_upwards [h] with t ht
  change R.C x t * S * (R.C x t)⁻¹ = R.C y t * (e.l * S * e.v) * (R.C y t)⁻¹
  simp only [ht,Matrix.mul_inv_rev,Matrix.inv_eq_right_inv e.lv,mul_assoc]

/-- Stay in the original marking while testing at any sufficiently
nearby center. The candidate symmetry can depend on this center. -/
theorem eventually_le_one_of_supported_symmetry {z : Space P}
    (hf : FlatForm.Adapted R (fun _ => 1)) (hs : V.FullMonodromyLie (smooth P) z)
    (E : Mat r) (he : E*E = E) (hc : ∀ T ∈ V.genericGroup x, Commute E T) :
    ∀ᶠ u in 𝓝 (coord x), ∀ S : Mat r,
      (∀ᶠ t in 𝓝 u, ∃ c : ℂ,
        R.conjugation x E t * (R.conjugation x S t - c • A t) * R.conjugation x E t ∈ parabolicSpace V.label 1) →
      R.conjugation x (E*S*E) u ∉ parabolicSpace V.label 1 → CurveSymmetry.supportRank V x E ≤ 1 := by
  filter_upwards [R.eventually_transport_frame x] with u hu S ht hn
  obtain ⟨y,γ,rfl,hy⟩ := hu
  let e := V.transportChange γ
  have hi : e.act E * e.act E = e.act E := by rw [← e.act_mul,he]
  have hE := R.conjugation_recenter x e E hy
  have hS := R.conjugation_recenter x e S hy
  have hES := (R.conjugation_recenter x e (E*S*E) hy).self_of_nhds
  rw [e.act_mul,e.act_mul] at hES
  rw [← CurveSymmetry.supportRank_transport V γ hc]
  apply R.le_one_of_supported_symmetry hf hs y (e.act E) hi (CurveSymmetry.commute_transport V γ hc) (e.act S)
  · filter_upwards [ht,hE,hS] with t h h₁ h₂
    rwa [h₁,h₂] at h
  rwa [← hES]

end
end ZilberPink.Fuchsian.Realization
