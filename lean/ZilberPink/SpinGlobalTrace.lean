import ZilberPink.SpinGlobalDefs

/-!
# Gluing modulo scalar matrices

The derivative of the trace of a correction is prescribed.
A primitive for that scalar equation fixes the scalar
ambiguity in every local representative.
-/

namespace ZilberPink.Fuchsian.Infinitesimal

open Filter Coordinates Matrix
open scoped Topology Matrix.Norms.Frobenius
noncomputable section
variable {r : ℕ} {P : Finset ℂ} {A B F : ℂ → Mat r} {t : ℂ}

theorem SolvesAt.trace (h : SolvesAt A B F t) :
    HasDerivAt (fun z => (F z).trace) (B t).trace t := by
  let L := (traceLinearMap (Fin r) ℂ ℂ).toContinuousLinearMap
  have hh := L.hasFDerivAt.comp_hasDerivAt t h
  change HasDerivAt (fun z => (F z).trace) (A t * F t - F t * A t + B t).trace t at hh
  rwa [trace_add,trace_sub,trace_mul_comm (A t),sub_self,zero_add] at hh

def setTrace (x : ℂ) (M : Mat r) : Mat r :=
  M + ((x - M.trace) / r) • 1

theorem setTrace_eq {M N : Mat r} (x : ℂ) {c : ℂ} (h : M - N = c • (1 : Mat r)) :
    setTrace x M = setTrace x N := by
  by_cases hr : r = 0
  · subst r
    exact Subsingleton.elim _ _
  have hn : (r : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hr
  rw [sub_eq_iff_eq_add'.mp h,setTrace,setTrace,trace_add,trace_smul,trace_one,Fintype.card_fin,smul_eq_mul]
  rw [add_assoc,← add_smul]
  congr 2
  field_simp
  ring

theorem SolvesAt.setTrace (h : SolvesAt A B F t) {b : ℂ → ℂ} (hb : HasDerivAt b (B t).trace t) :
    SolvesAt A B (fun z => Infinitesimal.setTrace (b z) (F z)) t := by
  have hh := ((hb.sub h.trace).div_const (r:ℂ)).smul_const (1 : Mat r)
  unfold SolvesAt at h ⊢
  refine (h.add hh).congr_deriv ?_
  simp only [sub_self,zero_div,zero_smul,add_zero,Infinitesimal.setTrace,mul_add,add_mul,
    mul_smul_comm,smul_mul_assoc,mul_one,one_mul]
  abel

theorem LocalCorrections.punctured (h : LocalCorrections P A B) {b : ℂ → ℂ}
    (hb : ∀ t ∉ P, HasDerivAt b (B t).trace t) :
    ∃ F, ∀ t ∉ P, ∀ᶠ u in 𝓝[≠] t, SolvesAt A B F u := by
  classical
  obtain ⟨K,ho,he,hu⟩ := h
  let S (t : ℂ) := ∃ G, K G t ∧ ∀ᶠ u in 𝓝 t, SolvesAt A B G u
  let F (t : ℂ) := if ht : S t then setTrace (b t) (ht.choose t) else 0
  have hr (t : ℂ) (ht : t ∉ P) (G : ℂ → Mat r) (hK : K G t) (hs : ∀ᶠ u in 𝓝 t, SolvesAt A B G u) :
      F t = setTrace (b t) (G t) := by
    have hl : S t := ⟨G,hK,hs⟩
    obtain ⟨c,hc⟩ := hu t ht hl.choose G hl.choose_spec.1 hK hl.choose_spec.2 hs
    simp only [F,dif_pos hl]
    exact setTrace_eq _ hc
  refine ⟨F,fun t ht => ?_⟩
  filter_upwards [he t ht,eventually_off P t] with u he' hu'
  obtain ⟨G,hk,hg⟩ := he'
  have hh : F =ᶠ[𝓝 u] fun v => setTrace (b v) (G v) := by
    filter_upwards [ho G u hu' hk,hg.eventually_nhds,P.finite_toSet.isClosed.isOpen_compl.mem_nhds hu']
      with v hk' hg' hv
    exact hr v hv G hk' hg'
  have hG := (SolvesAt.setTrace hg.self_of_nhds (hb u hu'))
  unfold SolvesAt at hG ⊢
  rw [hh.self_of_nhds]
  exact hG.congr_of_eventuallyEq hh

end
end ZilberPink.Fuchsian.Infinitesimal
